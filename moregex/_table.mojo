"""Compile-time bytecode, runtime-sized workspace, ordered Pike execution.

All immutable data is frozen into static ASCII byte arrays. Seven-bit packing
keeps StringSpan's UTF-8 invariant, including for arbitrary predicate bitsets.
The interpreter is shared across patterns; it never compiles runtime regexes.
"""
from std.builtin.rebind import rebind
from std.collections.string.string_span import get_static_string
from std.bit import count_trailing_zeros, byte_swap
from std.sys import Endian
from std.memory import pack_bits, Pointer
from ._simd import CLASS_SIMD_WIDTH
from std.utils import StaticTuple
from ._ast import RegexNode, OrNode, RepeatNode
from ._syntax import Regex
from ._nfa_program import (
    _NFAInstruction,
    _compile_node,
    _emit_instruction,
    _NFA_MATCH,
    _NFA_BYTE,
    _NFA_CLASS,
    _NFA_BRACKET,
    _NFA_ASSERT,
    _NFA_SPLIT,
    _NFA_CAPTURE_START,
    _NFA_CAPTURE_END,
    _NFA_UNICODE_CLASS,
    _NFA_UTF8_TAIL,
    _runtime_assertion_matches,
)
from ._common import _runtime_class_accepts
from ._unicode_predicates import _unicode_accepts, _scalar_at
from ._prefix import _prefix_byte_masks
from ._literal_filter_plan import _LiteralFilterPlan, _append_literal_branches
from ._result import _MatchSpan

comptime _RECORD_BYTES = 53


def _freeze[data: String]() -> StaticString:
    # Copy comptime-owned bytes into a real static string before exposing the
    # lifetime. The rebind is confined to this compile-time data_to_str call.
    return get_static_string[
        rebind[StaticString](data[byte = 0 : data.byte_length()])
    ]()


def _pack_int(value: Int) -> String:
    var result = String(unsafe_uninit_length=5)
    var packed = _packed_table_word(value)
    var source = Span(
        unsafe_ptr=Pointer(to=packed).unsafe_bitcast[UInt8](), length=5
    )
    result.unsafe_as_bytes_mut().copy_from(source)
    return result


@inline(.always)
def _read_int(data: StaticString, offset: Int) -> Int:
    var value = 0
    comptime for i in range(5):
        value |= Int(data.as_bytes()[offset + i]) << (7 * i)
    return value - 1


def _packed_table_word(value: Int) -> UInt64:
    var unsigned = UInt64(value + 1)
    var packed = (
        (unsigned & 0x7F)
        | ((unsigned & 0x3F80) << 1)
        | ((unsigned & 0x1FC000) << 2)
        | ((unsigned & 0xFE00000) << 3)
        | ((unsigned & 0x7F0000000) << 4)
    )
    comptime if Endian.native() == .big:
        packed = byte_swap(packed)
    return packed


def _packed_predicate_word(value: UInt64) -> UInt64:
    # Spread 56 input bits into eight seven-bit ASCII bytes.
    var packed = (
        (value & 0x7F)
        | ((value & 0x3F80) << 1)
        | ((value & 0x1FC000) << 2)
        | ((value & 0xFE00000) << 3)
        | ((value & 0x7F0000000) << 4)
        | ((value & 0x3F800000000) << 5)
        | ((value & 0x1FC0000000000) << 6)
        | ((value & 0xFE000000000000) << 7)
    )
    comptime if Endian.native() == .big:
        packed = byte_swap(packed)
    return packed


def _pack_code(program: List[_NFAInstruction]) -> String:
    var result = String(unsafe_uninit_length=len(program) * _RECORD_BYTES)
    var raw = result.unsafe_ptr_mut()
    for index in range(len(program)):
        var instruction = program[index]
        var base = index * _RECORD_BYTES
        raw[unsafe_offset=base] = UInt8(instruction.kind)
        # The next field overwrites the three padding bytes of each store;
        # predicate data provides eight-byte room after the final integer.
        raw.unsafe_offset(base + 1).unsafe_bitcast[UInt64]().unsafe_store[
            alignment=1
        ](_packed_table_word(instruction.out1))
        raw.unsafe_offset(base + 6).unsafe_bitcast[UInt64]().unsafe_store[
            alignment=1
        ](_packed_table_word(instruction.out2))
        raw.unsafe_offset(base + 11).unsafe_bitcast[UInt64]().unsafe_store[
            alignment=1
        ](_packed_table_word(instruction.arg))
        if (
            instruction.mask0
            | instruction.mask1
            | instruction.mask2
            | instruction.mask3
        ) == 0:
            raw.unsafe_offset(base + 16).unsafe_bitcast[UInt64]().unsafe_store[
                width=4, alignment=1
            ](SIMD[DType.uint64, 4](0))
            raw.unsafe_offset(base + 48).unsafe_bitcast[UInt32]().unsafe_store[
                alignment=1
            ](UInt32(0))
            raw[unsafe_offset=base + 52] = UInt8(0)
            continue
        raw.unsafe_offset(base + 16).unsafe_bitcast[UInt64]().unsafe_store[
            alignment=1
        ](_packed_predicate_word(instruction.mask0))
        raw.unsafe_offset(base + 24).unsafe_bitcast[UInt64]().unsafe_store[
            alignment=1
        ](
            _packed_predicate_word(
                (instruction.mask0 >> 56) | (instruction.mask1 << 8)
            )
        )
        raw.unsafe_offset(base + 32).unsafe_bitcast[UInt64]().unsafe_store[
            alignment=1
        ](
            _packed_predicate_word(
                (instruction.mask1 >> 48) | (instruction.mask2 << 16)
            )
        )
        raw.unsafe_offset(base + 40).unsafe_bitcast[UInt64]().unsafe_store[
            alignment=1
        ](
            _packed_predicate_word(
                (instruction.mask2 >> 40) | (instruction.mask3 << 24)
            )
        )
        # The final 32 bits occupy five bytes; copy exactly to the record end.
        var tail_word = _packed_table_word(Int(instruction.mask3 >> 32) - 1)
        var source = Span(
            unsafe_ptr=Pointer(to=tail_word).unsafe_bitcast[UInt8](), length=5
        )
        var destination = Span(
            unsafe_ptr=raw.unsafe_offset(base + 48), length=5
        )
        destination.copy_from(source)
    return result


def _root_options(nodes: List[RegexNode], root: Int, mut result: List[Int]):
    ref node = nodes[root]
    if node.isa[OrNode]():
        ref choices = node[OrNode]
        for i in range(choices.count):
            _root_options(nodes, choices.options[i], result)
    elif node.isa[RepeatNode]():
        ref repeat = node[RepeatNode]
        if repeat.minimum == 1 and repeat.maximum == 1:
            _root_options(nodes, repeat.child, result)
        else:
            result.append(root)
    else:
        result.append(root)


def _pack_filters(prefixes: List[List[StaticTuple[UInt64, 4]]]) -> String:
    var words = (len(prefixes) + 55) // 56
    if words == 0:
        return String()
    # Missing prefix planes accept every byte and end of input. Accumulate
    # those flags once per packed word before copying each initialized row.
    var defaults = List[UInt64](length=3 * words, fill=0)
    for branch in range(len(prefixes)):
        var flag = UInt64(1) << UInt64(branch % 56)
        for plane in range(min(3, len(prefixes[branch])), 3):
            defaults[plane * words + branch // 56] |= flag
    for index in range(len(defaults)):
        defaults[index] = _packed_predicate_word(defaults[index])
    var data = String(unsafe_uninit_length=3 * 257 * words * 8)
    var raw = data.unsafe_ptr_mut()
    for plane in range(3):
        var source = Span(
            unsafe_ptr=defaults.unsafe_ptr()
            .unsafe_offset(plane * words)
            .unsafe_bitcast[UInt8](),
            length=words * 8,
        )
        for value in range(257):
            var destination = Span(
                unsafe_ptr=raw.unsafe_offset((plane * 257 + value) * words * 8),
                length=words * 8,
            )
            destination.copy_from(source)
    # Add only the explicit predicates; wildcard planes are already complete.
    for branch in range(len(prefixes)):
        var local = branch % 56
        var offset = (branch // 56) * 8 + local // 7
        var flag = UInt8(1 << (local % 7))
        for plane in range(min(3, len(prefixes[branch]))):
            var base = plane * 257 * words * 8 + offset
            for word in range(4):
                var pending = prefixes[branch][plane][word]
                while pending != 0:
                    var value = word * 64 + Int(count_trailing_zeros(pending))
                    pending &= pending - 1
                    raw[unsafe_offset=base + value * words * 8] |= flag
    return data


@fieldwise_init
struct _TableBuild(Copyable):
    var code: String
    var starts: String
    var filters: String
    var state_count: Int
    var branch_count: Int
    var context: Int
    var literal_filter: _LiteralFilterPlan


def _table_context(program: List[_NFAInstruction]) -> Int:
    var flags = 0
    for instruction in program:
        if instruction.kind == _NFA_ASSERT:
            flags |= 1 << (8 if instruction.arg < 0 else instruction.arg)
        elif instruction.kind == _NFA_UNICODE_CLASS:
            flags |= 1 << 9
            if instruction.arg >= 18:
                flags |= 1 << 10
    return flags


def _append_table_pattern(
    nodes: List[RegexNode],
    root: Int,
    pattern_id: Int,
    mut program: List[_NFAInstruction],
    mut starts: String,
    mut prefixes: List[List[StaticTuple[UInt64, 4]]],
):
    var choices = List[Int]()
    _root_options(nodes, root, choices)
    for branch in choices:
        var accept = _emit_instruction(program, _NFA_MATCH, -1, -1, pattern_id)
        var entry = _compile_node(nodes, branch, program, accept)
        starts += _pack_int(entry)
        var raw = _prefix_byte_masks(nodes, branch, 3)
        prefixes.append(raw^)


def _build_table(nodes: List[RegexNode], root: Int) -> _TableBuild:
    var program = List[_NFAInstruction]()
    var starts = String()
    var prefixes = List[List[StaticTuple[UInt64, 4]]]()
    _append_table_pattern(nodes, root, 0, program, starts, prefixes)
    var literal_filter = _LiteralFilterPlan()
    if len(prefixes) >= 16:
        _append_literal_branches(nodes, root, literal_filter)
    return _TableBuild(
        _pack_code(program),
        starts,
        _pack_filters(prefixes),
        len(program),
        len(prefixes),
        _table_context(program),
        literal_filter^,
    )


@fieldwise_init
struct _TableProgram(ImplicitlyCopyable):
    var code: StaticString
    var starts: StaticString
    var filters: StaticString
    var state_count: Int
    var branch_count: Int
    var context: Int


def _table_program[regex: Regex, captures: Bool = False]() -> _TableProgram:
    comptime built = _build_table(
        regex.nodes, regex.capture_root if captures else regex.root
    )
    return _table_from[built]()


def _table_from[built: _TableBuild]() -> _TableProgram:
    return _TableProgram(
        _freeze[built.code](),
        _freeze[built.starts](),
        _freeze[built.filters](),
        built.state_count,
        built.branch_count,
        built.context,
    )


struct _TableWorkspace(Movable):
    var current: List[Int]
    var following: List[Int]
    var starts: List[Int]
    var next_starts: List[Int]
    var payload: List[Int]
    var next_payload: List[Int]
    var stack: List[Int]
    var stack_payload: List[Int]
    var seen: List[Int]
    var candidate: List[Int]
    var slots: Int
    var generation: Int

    def __init__(out self, size: Int, slots: Int):
        self.current = List[Int](length=size, fill=0)
        self.following = List[Int](length=size, fill=0)
        self.starts = List[Int](length=size, fill=0)
        self.next_starts = List[Int](length=size, fill=0)
        self.payload = List[Int](length=size * slots, fill=0)
        self.next_payload = List[Int](length=size * slots, fill=0)
        self.stack = List[Int](length=2 * size + 1, fill=0)
        self.stack_payload = List[Int](length=(2 * size + 1) * slots, fill=0)
        self.seen = List[Int](length=size, fill=0)
        self.candidate = List[Int](length=slots, fill=0)
        self.slots = slots
        self.generation = 0


@fieldwise_init
struct _TableResult(Copyable):
    var span: _MatchSpan
    var pattern: Int
    var payload: List[Int]


@inline(.always)
def _table_accepts(
    program: _TableProgram, pc: Int, value: Int, text: StringSpan, position: Int
) -> Bool:
    var offset = pc * _RECORD_BYTES
    var kind = Int(program.code.as_bytes()[offset])
    if kind == _NFA_UNICODE_CLASS:
        var scalar = _scalar_at(text, position)
        var width = 0 if scalar < 0 else (
            1 if scalar
            < 128 else (2 if scalar < 0x800 else (3 if scalar < 0x10000 else 4))
        )
        return width == _read_int(
            program.code, offset + 6
        ) and _unicode_accepts(_read_int(program.code, offset + 11), scalar)
    if kind == _NFA_UTF8_TAIL:
        return value & 0xC0 == 0x80
    if kind == _NFA_BYTE:
        return _read_int(program.code, offset + 11) == value
    if kind == _NFA_CLASS:
        return _runtime_class_accepts(
            _read_int(program.code, offset + 11), value
        )
    if kind != _NFA_BRACKET:
        return False
    return (
        Int(program.code.as_bytes()[offset + 16 + value // 7])
        & (1 << (value % 7))
        != 0
    )


@inline(.never)
def _table_closure[
    mode: Int
](
    program: _TableProgram,
    text: StringSpan,
    position: Int,
    initial: Int,
    thread_start: Int,
    source_index: Int,
    mut work: _TableWorkspace,
    mut count: Int,
):
    var stack_count = 1
    work.stack[0] = initial
    comptime if mode != 0:
        for slot in range(work.slots):
            work.stack_payload[slot] = work.payload[
                source_index * work.slots + slot
            ] if source_index >= 0 else (-1 if mode == 2 else 0)
    while stack_count > 0:
        stack_count -= 1
        var pc = work.stack[stack_count]
        if work.seen[pc] == work.generation:
            continue
        work.seen[pc] = work.generation
        var offset = pc * _RECORD_BYTES
        var kind = Int(program.code.as_bytes()[offset])
        if kind == _NFA_SPLIT:
            work.stack[stack_count] = _read_int(program.code, offset + 6)
            work.stack[stack_count + 1] = _read_int(program.code, offset + 1)
            comptime if mode != 0:
                for slot in range(work.slots):
                    work.stack_payload[
                        (stack_count + 1) * work.slots + slot
                    ] = work.stack_payload[stack_count * work.slots + slot]
            stack_count += 2
        elif kind == _NFA_UTF8_TAIL and (
            position == text.byte_length()
            or Int(text.as_bytes()[position]) & 0xC0 != 0x80
        ):
            work.stack[stack_count] = _read_int(program.code, offset + 1)
            stack_count += 1
        elif kind == _NFA_ASSERT:
            if _runtime_assertion_matches(
                _read_int(program.code, offset + 11), text, position
            ):
                work.stack[stack_count] = _read_int(program.code, offset + 1)
                stack_count += 1
        elif kind == _NFA_CAPTURE_START or kind == _NFA_CAPTURE_END:
            comptime if mode != 0:
                var group = _read_int(program.code, offset + 11) - 1
                comptime if mode == 1:
                    var slot = stack_count * work.slots + group // 64
                    work.stack_payload[slot] = Int(
                        UInt64(work.stack_payload[slot])
                        | (UInt64(1) << UInt64(group % 64))
                    )
                else:
                    work.stack_payload[
                        stack_count * work.slots
                        + 2 * group
                        + Int(kind == _NFA_CAPTURE_END)
                    ] = position
            work.stack[stack_count] = _read_int(program.code, offset + 1)
            stack_count += 1
        else:
            work.following[count] = pc
            work.next_starts[count] = thread_start
            comptime if mode != 0:
                for slot in range(work.slots):
                    work.next_payload[
                        count * work.slots + slot
                    ] = work.stack_payload[stack_count * work.slots + slot]
            count += 1


@inline(.always)
def _filter_word(
    program: _TableProgram, value: Int, plane: Int, word: Int, words: Int
) -> UInt64:
    var offset = ((plane * 257 + value) * words + word) * 8
    return (
        (program.filters.unsafe_ptr().unsafe_offset(offset))
        .unsafe_bitcast[UInt64]()
        .unsafe_load[alignment=1]()
    )


@inline(.never)
def _table_find[
    mode: Int, filtered: Bool = False
](
    program: _TableProgram,
    text: StringSpan,
    search_start: Int,
    mut work: _TableWorkspace,
    anchored: Bool = False,
    strict_end: Bool = False,
    candidates: List[UInt64] = List[UInt64](),
    present: List[UInt64] = List[UInt64](),
    fallback: List[UInt64] = List[UInt64](),
    has_fallback: Bool = False,
    fallback_low: Int = 0,
    fallback_high: Int = 255,
) -> Optional[_TableResult]:
    if search_start > text.byte_length():
        return None
    work.generation += 1
    var position = search_start
    var count = 0
    var candidate_start = -1
    var candidate_end = -1
    var candidate_pattern = -1
    var words = (program.branch_count + 55) // 56
    while True:
        comptime if filtered:
            if count == 0 and candidate_start < 0:
                var next_position = _next_filtered_candidate(
                    text,
                    candidates,
                    position,
                    has_fallback,
                    fallback_low,
                    fallback_high,
                )
                if next_position < 0:
                    return None
                if next_position != position:
                    work.generation += 1
                position = next_position
        # Existing threads precede newly seeded starts. Filters are necessary
        # predicates only; the ordered bytecode always verifies every match.
        if candidate_start < 0 and (not anchored or position == search_start):
            var values = Array[Int, 3](fill=256)
            for i in range(3):
                if position + i < text.byte_length():
                    values[i] = Int(text.as_bytes()[position + i])
            for word in range(words):
                var allowed = ~UInt64(0)
                comptime if filtered:
                    allowed = present[word]
                    if (
                        candidates[position // 64]
                        & (UInt64(1) << UInt64(position % 64))
                        == 0
                    ):
                        allowed &= fallback[word]
                    if allowed == 0:
                        continue
                var pending = (
                    _filter_word(program, values[0], 0, word, words)
                    & _filter_word(program, values[1], 1, word, words)
                    & _filter_word(program, values[2], 2, word, words)
                )
                comptime if filtered:
                    pending &= allowed
                while pending != 0:
                    var bit = Int(count_trailing_zeros(pending))
                    pending &= pending - 1
                    var branch = word * 56 + (bit // 8) * 7 + bit % 8
                    _table_closure[mode](
                        program,
                        text,
                        position,
                        _read_int(program.starts, branch * 5),
                        position,
                        -1,
                        work,
                        count,
                    )
        # The closure writes following; it becomes the ordered current list.
        var saved_current = work.current^
        work.current = work.following^
        work.following = saved_current^
        var saved_starts = work.starts^
        work.starts = work.next_starts^
        work.next_starts = saved_starts^
        var saved_payload = work.payload^
        work.payload = work.next_payload^
        work.next_payload = saved_payload^
        for i in range(count):
            var pc = work.current[i]
            var offset = pc * _RECORD_BYTES
            if Int(program.code.as_bytes()[offset]) == _NFA_MATCH:
                if strict_end and position != text.byte_length():
                    continue
                candidate_start = work.starts[i]
                candidate_end = position
                candidate_pattern = _read_int(program.code, offset + 11)
                comptime if mode != 0:
                    for slot in range(work.slots):
                        work.candidate[slot] = work.payload[
                            i * work.slots + slot
                        ]
                count = i
                break
        if candidate_start >= 0 and (
            count == 0 or position == text.byte_length()
        ):
            return _TableResult(
                _MatchSpan(candidate_start, candidate_end),
                candidate_pattern,
                work.candidate.copy(),
            )
        if position == text.byte_length() or (anchored and count == 0):
            return None
        work.generation += 1
        var next_count = 0
        var value = Int(text.as_bytes()[position])
        for i in range(count):
            var pc = work.current[i]
            if _table_accepts(program, pc, value, text, position):
                _table_closure[mode](
                    program,
                    text,
                    position + 1,
                    pc if Int(program.code.as_bytes()[pc * _RECORD_BYTES])
                    == _NFA_UTF8_TAIL else _read_int(
                        program.code, pc * _RECORD_BYTES + 1
                    ),
                    work.starts[i],
                    i,
                    work,
                    next_count,
                )
        count = next_count
        position += 1


@inline(.never)
def _table_count[
    mode: Int, filtered: Bool = False
](
    program: _TableProgram,
    text: StringSpan,
    captures: Int = 0,
    candidates: List[UInt64] = List[UInt64](),
    present: List[UInt64] = List[UInt64](),
    fallback: List[UInt64] = List[UInt64](),
    has_fallback: Bool = False,
) -> Int:
    var work = _TableWorkspace(
        program.state_count, (captures + 63) // 64 if mode == 2 else 0
    )
    var offset = 0
    var total = 0
    var last_end = -1
    var fallback_low = 255
    var fallback_high = 0
    comptime if filtered:
        if has_fallback:
            var words = (program.branch_count + 55) // 56
            for value in range(256):
                var accepts = False
                for word in range(words):
                    accepts = (
                        accepts
                        or (
                            _filter_word(program, value, 0, word, words)
                            & fallback[word]
                        )
                        != 0
                    )
                if accepts:
                    fallback_low = min(fallback_low, value)
                    fallback_high = max(fallback_high, value)
    while offset <= text.byte_length():
        work.generation += 1
        var result = _table_find[1 if mode == 2 else 0, filtered](
            program,
            text,
            offset,
            work,
            False,
            False,
            candidates,
            present,
            fallback,
            has_fallback,
            fallback_low,
            fallback_high,
        )
        if not result:
            break
        var found = result.unsafe_value().copy()
        var length = found.span.end - found.span.start
        if length == 0 and found.span.end == last_end:
            offset = found.span.end + 1
            continue
        if mode == 1:
            total += length
        else:
            total += 1
            comptime if mode == 2:
                for bits in found.payload:
                    var pending = UInt64(bits)
                    while pending != 0:
                        total += 1
                        pending &= pending - 1
        last_end = found.span.end
        offset = found.span.end if length > 0 else found.span.end + 1
    return total


@inline(.always)
def _next_literal_candidate(
    bits: List[UInt64], position: Int, length: Int
) -> Int:
    if position > length:
        return -1
    var word = position // 64
    var pending = bits[word] & (~UInt64(0) << UInt64(position % 64))
    while pending == 0:
        word += 1
        if word == len(bits):
            return -1
        pending = bits[word]
    var found = word * 64 + Int(count_trailing_zeros(pending))
    return found if found <= length else -1


@inline(.always)
def _next_filtered_candidate(
    text: StringSpan,
    bits: List[UInt64],
    start: Int,
    has_fallback: Bool,
    low: Int,
    high: Int,
) -> Int:
    if not has_fallback:
        return _next_literal_candidate(bits, start, text.byte_length())
    var position = start
    # Advance both candidate sources together. Looking arbitrarily far ahead
    # in the bitmap for every early fallback hit would repeatedly rescan gaps.
    while position <= text.byte_length():
        var word = position // 64
        var pending = bits[word] & (~UInt64(0) << UInt64(position % 64))
        var anchor = (
            word * 64 + Int(count_trailing_zeros(pending)) if pending
            != 0 else -1
        )
        var limit = min(text.byte_length(), (word + 1) * 64)
        if anchor >= 0:
            limit = min(limit, anchor)
        while position + CLASS_SIMD_WIDTH <= limit:
            var values = text.unsafe_ptr().unsafe_load[
                width=CLASS_SIMD_WIDTH, alignment=1
            ](position)
            var matching = pack_bits(
                values.ge(UInt8(low)) & values.le(UInt8(high))
            )
            if matching != 0:
                return position + Int(count_trailing_zeros(matching))
            position += CLASS_SIMD_WIDTH
        while position < limit:
            var value = Int(text.as_bytes()[position])
            if low <= value <= high:
                return position
            position += 1
        if anchor >= 0 and anchor <= text.byte_length():
            return anchor
        if limit == text.byte_length():
            return -1
    return -1
