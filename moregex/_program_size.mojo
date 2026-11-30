"""Saturating compile-time program sizing before repeat expansion."""
comptime MAX_PROGRAM_BYTES = 100 * 1024 * 1024
comptime MAX_PROGRAM_STATES = MAX_PROGRAM_BYTES // 64

from ._ast import RegexNode


def _program_states(nodes: List[RegexNode], root: Int) -> Int:
    ref node = nodes[root]
    var size = 0
    match node:
        case .Empty(_):
            return 0
        case .Literal(ref literal):
            return min(MAX_PROGRAM_STATES + 1, literal.value.byte_length())
        case .CharClass(ref kind):
            # Unicode sets are lowered only when compiling their bytecode.
            return 10 if kind.kind >= 10 else (
                10 if kind.kind == 5 or kind.kind == 6 else 1
            )
        case .BracketClass(_) | .ZeroWidth(_):
            return 1
        case .Capture(ref capture):
            return min(
                MAX_PROGRAM_STATES + 1,
                2 + _program_states(nodes, capture.child),
            )
        case .Or(ref alternation):
            size = max(0, alternation.count - 1)
            for i in range(alternation.count):
                size += _program_states(nodes, alternation.options[i])
                if size > MAX_PROGRAM_STATES:
                    return MAX_PROGRAM_STATES + 1
        case .Sequence(ref sequence):
            for i in range(sequence.count):
                size += _program_states(nodes, sequence.items[i])
                if size > MAX_PROGRAM_STATES:
                    return MAX_PROGRAM_STATES + 1
        case .Repeat(ref repeat):
            var child = _program_states(nodes, repeat.child)
            var times = (
                repeat.minimum + 1 if repeat.maximum < 0 else repeat.maximum
            )
            if times > MAX_PROGRAM_STATES or child > MAX_PROGRAM_STATES // max(
                1, times
            ):
                return MAX_PROGRAM_STATES + 1
            size = child * times + times
    return min(MAX_PROGRAM_STATES + 1, size)


def _uses_table(nodes: List[RegexNode], captures: Int) -> Bool:
    if captures > 32 or len(nodes) > 256:
        return True
    for node in nodes:
        match node:
            case .CharClass(ref kind):
                if kind.kind >= 10:
                    return True
            case .Repeat(ref repeat):
                if repeat.minimum > 256 or repeat.maximum > 256:
                    return True
            case _:
                pass
    return False
