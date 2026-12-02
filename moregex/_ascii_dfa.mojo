"""Bounded, ordered count DFA for ASCII lines, with exact caller fallback.

Shared native code prepares the DFA once per operation. Ordered subsets preserve branch priority;
the pending match end preserves greedy/lazy behavior without capture registers.
Non-ASCII bytes and nullable patterns stay with the general executor.
"""
from ._syntax import Regex
from ._width import _semantic_minimum_width
from ._program_size import _program_states
from ._nfa_program import (
    _NFAInstruction,
    _compile_program,
    _materialize_program,
    _NFA_MATCH,
    _NFA_SPLIT,
    _NFA_ASSERT,
    _NFA_CAPTURE_START,
    _NFA_CAPTURE_END,
    _NFA_UNICODE_CLASS,
    _runtime_instruction_accepts,
)
from ._unicode_predicates import _unicode_accepts
from ._table import _freeze
from std.builtin.globals import global_constant
from std.memory import Pointer
from std.bit import byte_swap
from std.sys import Endian


@fieldwise_init
struct _AsciiProgramView(TrivialRegisterPassable):
    var data: ImmPointer[_NFAInstruction, ImmStaticOrigin]
    var size: Int
    var start: Int

    @inline(.always)
    def __getitem__(self, index: Int) -> _NFAInstruction:
        return self.data[unsafe_offset=index]


def _ascii_word(value: Int) -> Bool:
    return (
        65 <= value <= 90
        or 97 <= value <= 122
        or 48 <= value <= 57
        or value == 95
    )


def _ascii_accepts(instruction: _NFAInstruction, value: Int) -> Bool:
    if value >= 128:
        return False
    if instruction.kind == _NFA_UNICODE_CLASS:
        return instruction.out2 == 1 and _unicode_accepts(
            instruction.arg, value
        )
    return _runtime_instruction_accepts(instruction, value)


def _ascii_assert(kind: Int, previous: Int, value: Int) -> Bool:
    # Lines never contain LF: end-of-input and end-of-line coincide.
    if kind == 0 or kind == 4:
        return previous == 0
    if kind == -1 or kind == 1 or kind == 5:
        return value == 128
    var boundary = (previous == 2) != _ascii_word(value)
    return not boundary if kind == 3 or kind == 7 else boundary


def _ascii_closure(
    program: _AsciiProgramView,
    pc: Int,
    previous: Int,
    value: Int,
    mut seen: List[Bool],
    mut output: List[Int],
):
    var stack = List[Int]()
    stack.append(pc)
    while len(stack) > 0:
        var next = stack.pop()
        if seen[next]:
            continue
        seen[next] = True
        var instruction = program[next]
        match instruction.kind:
            case 5:
                stack.append(instruction.out2)
                stack.append(instruction.out1)
            case 4:
                if _ascii_assert(instruction.arg, previous, value):
                    stack.append(instruction.out1)
            case 6 | 7:
                stack.append(instruction.out1)
            case _:
                output.append(next)


@fieldwise_init
struct _AsciiDfa(Copyable):
    var classes: String
    var table: String
    var width: Int


def _ascii_dfa[regex: Regex]() -> Optional[_AsciiDfa]:
    comptime if (
        _semantic_minimum_width(regex.nodes, regex.root) == 0
        or _program_states(regex.nodes, regex.root) > 512
    ):
        return None
    comptime compiled = _compile_program(regex.nodes, regex.root)
    comptime size = len(compiled[0])
    comptime start_pc = compiled[1]
    comptime if size > 512:
        return None
    comptime instructions = _materialize_program[size](compiled[0])
    ref data = global_constant[instructions]()
    return _build_ascii_dfa(
        _AsciiProgramView(
            Pointer(to=data).unsafe_bitcast[_NFAInstruction](), size, start_pc
        )
    )


@inline(.never)
def _build_ascii_dfa(program: _AsciiProgramView) -> Optional[_AsciiDfa]:
    # Equivalent input symbols share a column, including assertion context.
    var representatives = List[Int]()
    var signatures = List[String]()
    var classes = String()
    for value in range(129):
        # Compute each instruction's acceptance once per symbol, rather than
        # recomputing both sides for every possible representative.
        var signature = String(unsafe_uninit_length=program.size)
        var bits = signature.unsafe_ptr_mut()
        for pc in range(program.size):
            var instruction = program[pc]
            var consuming = not (
                instruction.kind == _NFA_MATCH
                or instruction.kind == _NFA_SPLIT
                or instruction.kind == _NFA_ASSERT
            )
            bits[unsafe_offset=pc] = UInt8(
                consuming and _ascii_accepts(instruction, value)
            )
        var found = -1
        for column in range(len(representatives)):
            var other = representatives[column]
            if (
                (value == 128) == (other == 128)
                and _ascii_word(value) == _ascii_word(other)
                and signatures[column] == signature
            ):
                found = column
                break
        if found < 0:
            if len(representatives) == 127:
                return None
            found = len(representatives)
            representatives.append(value)
            signatures.append(signature^)
        classes += chr(found)
    var states = List[List[Int]]()
    var previous = List[Int]()
    # Empty states for start-of-line, previous non-word, previous word.
    for category in range(3):
        states.append(List[Int]())
        previous.append(category)
    var table = String()
    var cursor = 0
    while cursor < len(states):
        for seed in range(2):
            for value in representatives:
                var seen = List[Bool](length=program.size, fill=False)
                var closure = List[Int]()
                for pc in states[cursor]:
                    _ascii_closure(
                        program, pc, previous[cursor], value, seen, closure
                    )
                if seed:
                    _ascii_closure(
                        program,
                        program.start,
                        previous[cursor],
                        value,
                        seen,
                        closure,
                    )
                var next = List[Int]()
                var matched = False
                for pc in closure:
                    var instruction = program[pc]
                    if instruction.kind == _NFA_MATCH:
                        matched = True
                        break
                    if _ascii_accepts(instruction, value):
                        var duplicate = False
                        for target in next:
                            duplicate = duplicate or target == instruction.out1
                        if not duplicate:
                            next.append(instruction.out1)
                var category = 2 if _ascii_word(value) else 1
                var target_state = -1
                for i in range(len(states)):
                    if previous[i] != category or len(states[i]) != len(next):
                        continue
                    var equal = True
                    for j in range(len(next)):
                        equal = equal and states[i][j] == next[j]
                    if equal:
                        target_state = i
                        break
                if target_state < 0:
                    if len(states) == 256:
                        return None
                    target_state = len(states)
                    states.append(next^)
                    previous.append(category)
                var code = target_state * 2 + Int(matched)
                table += chr(code & 127) + chr(code >> 7)
        cursor += 1
    # Direct byte columns avoid a dependent character-class lookup in the hot
    # loop. Power-of-two rows turn state addressing into shifts.
    var expanded = "\x00" * (len(states) * 1024)
    var output = expanded.unsafe_ptr_mut()
    var source = table.unsafe_ptr()
    for row in range(len(states) * 2):
        for value in range(129):
            var column = Int(classes.as_bytes()[value])
            var offset = (row * len(representatives) + column) * 2
            var packed = (
                source.unsafe_offset(offset)
                .unsafe_bitcast[UInt16]()
                .unsafe_load[alignment=1]()
            )
            output.unsafe_offset((row * 256 + value) * 2).unsafe_bitcast[
                UInt16
            ]().unsafe_store[alignment=1](packed)
    return _AsciiDfa(classes, expanded, 256)


@inline(.always)
def _ascii_dfa_transition(table: StringSpan, offset: Int) -> Int:
    # Keep the seven-bit packed table in static byte storage. Materializing a
    # large Array[UInt16, ...] constant makes the compiler retain an enormous
    # aggregate for each pattern. Decode one unaligned word at the point of use.
    var packed = (
        table.unsafe_ptr()
        .unsafe_offset(offset * 2)
        .unsafe_bitcast[UInt16]()
        .unsafe_load[alignment=1]()
    )
    comptime if Endian.native() == .big:
        packed = byte_swap(packed)
    return Int((packed & 0x7F) | ((packed >> 1) & 0x3F80))


@inline(.never)
def _ascii_dfa_count(plan: _AsciiDfa, text: StringSpan) -> Optional[Int]:
    var table = plan.table[byte = 0 : plan.table.byte_length()]
    var position = 0
    var state = 0
    var pending = -1
    var total = 0
    while True:
        while position < text.byte_length():
            var value = Int(text.unsafe_ptr()[unsafe_offset=position])
            if value >= 128 or value == 10:
                return None
            var offset = (state + Int(pending < 0)) * 256 + value
            var code = _ascii_dfa_transition(table, offset)
            if code & 1:
                pending = position
            state = code & -2
            if state < 6 and pending >= 0:
                total += 1
                position = pending
                pending = -1
                state = 4 if _ascii_word(
                    Int(text.unsafe_ptr()[unsafe_offset=position - 1])
                ) else 2
                continue
            position += 1
        # Keep EOF handling out of the byte loop. Nullable patterns are excluded
        # by preparation, so every committed match advances the input.
        var code = _ascii_dfa_transition(
            table, (state + Int(pending < 0)) * 256 + 128
        )
        if code & 1:
            pending = position
        if pending < 0:
            break
        total += 1
        position = pending
        pending = -1
        if position == text.byte_length():
            break
        state = 4 if _ascii_word(
            Int(text.unsafe_ptr()[unsafe_offset=position - 1])
        ) else 2
    return total
