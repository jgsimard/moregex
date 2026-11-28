"""Conservative bounded bytecode prefixes and an anchored shared verifier."""
from ._ast import OrNode, LiteralNode, BracketClassNode
from ._dfa import (
    _DfaCache,
    _dfa_anchored_end,
    _DFA_STATES,
    _DFA_TRANSITIONS,
    _DFA_INTS,
)
from ._syntax import Regex
from ._trie import _literal_tree
from ._width import _semantic_minimum_width, _semantic_maximum_width
from ._table import (
    _TableProgram,
    _TableBuild,
    _append_table_pattern,
    _pack_code,
    _pack_filters,
    _table_context,
    _table_from,
    _table_find,
    _NFAInstruction,
)
from ._nfa_program import (
    _NFA_MATCH,
    _NFA_SPLIT,
    _NFA_ASSERT,
    _NFA_CAPTURE_START,
    _NFA_CAPTURE_END,
    _NFA_BYTE,
    _NFA_BRACKET,
    _NFA_CLASS,
    _NFA_UNICODE_CLASS,
    _NFA_UTF8_TAIL,
)
from ._literal_filter_plan import _LiteralFilterPlan
from ._common import _runtime_class_accepts
from ._unicode_predicates import _unicode_accepts
from ._simd import CLASS_SIMD_WIDTH
from std.utils import StaticTuple
from std.memory import pack_bits
from std.bit import count_trailing_zeros


@fieldwise_init
struct _FinitePrefixPlan(Copyable):
    var built: _TableBuild
    var tables: Array[SIMD[DType.uint8, 16], 16]
    var depth: Int


def _start_pc(starts: String, offset: Int) -> Int:
    var value = 0
    for i in range(5):
        value |= Int(starts.as_bytes()[offset + i]) << (7 * i)
    return value - 1


def _finite_prefix_plan(regex: Regex) -> Optional[_FinitePrefixPlan]:
    ref root = regex.nodes[regex.root]
    if (
        not root.isa[OrNode]()
        or root[OrNode].count > 8
        or _literal_tree(regex.nodes, regex.root)
    ):
        return None
    var minimum = _semantic_minimum_width(regex.nodes, regex.root)
    var maximum = _semantic_maximum_width(regex.nodes, regex.root)
    if minimum < 4 or maximum < 0 or maximum > 128:
        return None
    var non_ascii = False
    for node in regex.nodes:
        if node.isa[LiteralNode]():
            for byte in node[LiteralNode].value.as_bytes():
                non_ascii = non_ascii or Int(byte) >= 128
        elif node.isa[BracketClassNode]():
            ref bracket = node[BracketClassNode]
            for i in range(bracket.count):
                non_ascii = non_ascii or bracket.highs[i] >= 128
    if not non_ascii:
        return None
    # An interpreted traversal of the bytecode avoids specializing an AST
    # verifier for every folded spelling. Bounds keep preparation predictable.
    var program = List[_NFAInstruction]()
    var starts = String()
    var prefixes = List[List[StaticTuple[UInt64, 4]]]()
    _append_table_pattern(regex.nodes, regex.root, 0, program, starts, prefixes)
    if len(prefixes) > 8:
        return None
    var depth = min(8, minimum)
    var tables = Array[SIMD[DType.uint8, 16], 16](fill=SIMD[DType.uint8, 16](0))
    var seen = List[Int](length=len(program), fill=0)
    var generation = 0
    # Each SIMD bit represents a complete branch. Walk all byte paths so
    # folds with different UTF-8 lengths can shift later prefix positions.
    for branch in range(len(prefixes)):
        var current = List[Int]()
        current.append(_start_pc(starts, branch * 5))
        for position in range(depth):
            generation += 1
            var stack = List[Int]()
            for pc in current:
                stack.append(pc)
            current.clear()
            var masks: Array[UInt64, 4] = [0, 0, 0, 0]
            while len(stack) > 0:
                var pc = stack.pop()
                if seen[pc] == generation:
                    continue
                seen[pc] = generation
                ref instruction = program[pc]
                var kind = instruction.kind
                if kind == _NFA_MATCH:
                    return None
                if kind == _NFA_SPLIT:
                    stack.append(instruction.out1)
                    stack.append(instruction.out2)
                    continue
                # Ignoring assertions here only admits extra candidates;
                # verification still sees the original, unsliced text.
                if (
                    kind == _NFA_ASSERT
                    or kind == _NFA_CAPTURE_START
                    or kind == _NFA_CAPTURE_END
                ):
                    stack.append(instruction.out1)
                    continue
                # Tails can continue or end at the next scalar. Both paths
                # are conservative until the verifier checks the input.
                if kind == _NFA_UTF8_TAIL:
                    stack.append(instruction.out1)
                    current.append(pc)
                    masks[2] = ~UInt64(0)
                    continue
                current.append(instruction.out1)
                if kind == _NFA_BYTE:
                    masks[instruction.arg // 64] |= UInt64(1) << UInt64(
                        instruction.arg % 64
                    )
                elif kind == _NFA_BRACKET:
                    masks[0] |= instruction.mask0
                    masks[1] |= instruction.mask1
                    masks[2] |= instruction.mask2
                    masks[3] |= instruction.mask3
                elif kind == _NFA_CLASS or kind == _NFA_UNICODE_CLASS:
                    for value in range(256):
                        var accepted = _runtime_class_accepts(
                            instruction.arg, value
                        )
                        if kind == _NFA_UNICODE_CLASS:
                            accepted = (
                                _unicode_accepts(
                                    instruction.arg, value
                                ) if value
                                < 128 else 0xC2
                                <= value
                                <= 0xF4
                            )
                        if accepted:
                            masks[value // 64] |= UInt64(1) << UInt64(
                                value % 64
                            )
                else:
                    return None
            var flag = UInt8(1 << branch)
            for value in range(256):
                if masks[value // 64] & (UInt64(1) << UInt64(value % 64)):
                    tables[position * 2][value & 15] |= flag
                    tables[position * 2 + 1][value >> 4] |= flag
    var built = _TableBuild(
        _pack_code(program),
        starts,
        _pack_filters(prefixes),
        len(program),
        len(prefixes),
        _table_context(program),
        _LiteralFilterPlan(),
    )
    return _FinitePrefixPlan(built^, tables^, depth)


@inline(.always)
def _finite_prefix_mask[
    plan: _FinitePrefixPlan, width: Int
](text: StringSpan, offset: Int) -> SIMD[DType.bool, width]:
    var accepted = SIMD[DType.uint8, width](255)
    comptime for position in range(plan.depth):
        var values = text.unsafe_ptr().unsafe_load[width=width, alignment=1](
            offset + position
        )
        comptime low = plan.tables[position * 2]
        comptime high = plan.tables[position * 2 + 1]
        accepted &= low._dynamic_shuffle(
            values & UInt8(15)
        ) & high._dynamic_shuffle(values >> 4)
    return accepted.ne(UInt8(0))


@inline(.always)
def _verify_finite_start(
    program: _TableProgram,
    text: StringSpan,
    start: Int,
    mut cache: _DfaCache,
    mut enabled: Bool,
) -> Int:
    if enabled:
        var end = _dfa_anchored_end(program, text, start, cache)
        if end:
            return end.unsafe_value()
        # Stop using an exhausted cache. Verify this candidate from its
        # original start, then use the same fallback for later candidates.
        enabled = False
    var result = _table_find[0](program, text, start, cache.work, True)
    return result.unsafe_value().span.end if result else -1


@inline(.always)
def _count_finite_prefix[
    plan: _FinitePrefixPlan,
    spans: Bool,
    max_states: Int = _DFA_STATES,
    max_transitions: Int = _DFA_TRANSITIONS,
    max_ints: Int = _DFA_INTS,
](text: StringSpan) -> Int:
    if text.byte_length() < plan.depth:
        return 0
    var program = _table_from[plan.built]()
    var cache = _DfaCache(
        program.state_count, max_states, max_transitions, max_ints
    )
    var enabled = True
    var total = 0
    var next_start = 0
    var offset = 0
    while offset + CLASS_SIMD_WIDTH + plan.depth - 1 <= text.byte_length():
        var pending = pack_bits(
            _finite_prefix_mask[plan, CLASS_SIMD_WIDTH](text, offset)
        )
        while pending != 0:
            var lane = Int(count_trailing_zeros(pending))
            pending &= pending - 1
            var start = offset + lane
            if start < next_start:
                continue
            var end = _verify_finite_start(program, text, start, cache, enabled)
            if end >= 0:
                total += end - start if spans else 1
                next_start = end
        offset += CLASS_SIMD_WIDTH
    while offset + plan.depth <= text.byte_length():
        if offset >= next_start and all(
            _finite_prefix_mask[plan, 1](text, offset)
        ):
            var end = _verify_finite_start(
                program, text, offset, cache, enabled
            )
            if end >= 0:
                total += end - offset if spans else 1
                next_start = end
        offset += 1
    return total
