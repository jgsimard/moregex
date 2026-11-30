"""Bounded, ordered count DFA for ASCII lines, with exact caller fallback.

Preparation occurs at compile time. Ordered subsets preserve branch priority;
the pending match end preserves greedy/lazy behavior without capture registers.
Non-ASCII bytes and nullable patterns stay with the general executor.
"""
from ._syntax import Regex
from ._width import _semantic_minimum_width
from ._program_size import _program_states
from ._nfa_program import (
    _NFAInstruction,
    _compile_program,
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
from std.bit import byte_swap
from std.sys import Endian
from std.builtin.globals import global_constant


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
    program: List[_NFAInstruction],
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


def _ascii_dfa(regex: Regex) -> Optional[_AsciiDfa]:
    if (
        _semantic_minimum_width(regex.nodes, regex.root) == 0
        or _program_states(regex.nodes, regex.root) > 512
    ):
        return None
    var compiled = _compile_program(regex.nodes, regex.root)
    ref program = compiled[0]
    if len(program) > 512:
        return None
    # Equivalent input symbols share a column, including assertion context.
    var representatives = List[Int]()
    var classes = String()
    for value in range(129):
        var found = -1
        for column in range(len(representatives)):
            var other = representatives[column]
            var equal = (value == 128) == (other == 128) and _ascii_word(
                value
            ) == _ascii_word(other)
            for instruction in program:
                if (
                    instruction.kind == _NFA_MATCH
                    or instruction.kind == _NFA_SPLIT
                    or instruction.kind == _NFA_ASSERT
                ):
                    continue
                if _ascii_accepts(instruction, value) != _ascii_accepts(
                    instruction, other
                ):
                    equal = False
                    break
            if equal:
                found = column
                break
        if found < 0:
            if len(representatives) == 127:
                return None
            found = len(representatives)
            representatives.append(value)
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
                var seen = List[Bool](length=len(program), fill=False)
                var closure = List[Int]()
                for pc in states[cursor]:
                    _ascii_closure(
                        program, pc, previous[cursor], value, seen, closure
                    )
                if seed:
                    _ascii_closure(
                        program,
                        compiled[1],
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
    var expanded = String()
    for row in range(len(states) * 2):
        for value in range(256):
            if value <= 128:
                var column = Int(classes.as_bytes()[value])
                var offset = (row * len(representatives) + column) * 2
                expanded += String(table[byte = offset : offset + 2])
            else:
                expanded += "\x00\x00"
    return _AsciiDfa(classes, expanded, 256)


@inline(.always)
def _ascii_dfa_count[plan: _AsciiDfa](text: StringSpan) -> Optional[Int]:
    comptime values = _ascii_dfa_values[plan]()
    ref table = global_constant[values]()
    var transitions = ImmPointer(to=table).unsafe_bitcast[UInt16]()
    var position = 0
    var state = 0
    var pending = -1
    var total = 0
    while True:
        while position < text.byte_length():
            var value = Int(text.unsafe_ptr()[unsafe_offset=position])
            if value >= 128 or value == 10:
                return None
            var offset = (state + Int(pending < 0)) * plan.width + value
            var code = Int(transitions[unsafe_offset=offset])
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
        var code = Int(
            transitions[
                unsafe_offset=(state + Int(pending < 0)) * plan.width + 128
            ]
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


def _ascii_dfa_values[
    plan: _AsciiDfa
]() -> Array[UInt16, plan.table.byte_length() // 2]:
    var result = Array[UInt16, plan.table.byte_length() // 2](fill=0)
    for i in range(len(result)):
        result[i] = UInt16(
            Int(plan.table.as_bytes()[i * 2])
            | (Int(plan.table.as_bytes()[i * 2 + 1]) << 7)
        )
    return result^
