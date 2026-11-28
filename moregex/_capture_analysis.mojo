"""Capture participation analysis."""

from ._ast import OrNode, RegexNode, SequenceNode
from ._syntax import Regex


def _sequence_mandatory_capture_mask[
    nodes: List[RegexNode], sequence: SequenceNode, item: Int, word: Int = 0
]() -> UInt64:
    comptime if item == sequence.count:
        return 0
    return _mandatory_capture_mask[nodes, sequence.items[item], word]() | (
        _sequence_mandatory_capture_mask[nodes, sequence, item + 1, word]()
    )


def _alternation_mandatory_capture_mask[
    nodes: List[RegexNode], alternation: OrNode, word: Int = 0
]() -> UInt64:
    comptime if alternation.count == 0:
        return 0
    var required = _mandatory_capture_mask[
        nodes, alternation.options[0], word
    ]()
    comptime for option in range(1, alternation.count):
        required &= _mandatory_capture_mask[
            nodes, alternation.options[option], word
        ]()
    return required


def _mandatory_capture_mask[
    nodes: List[RegexNode], node_index: Int, word: Int = 0
]() -> UInt64:
    """Return capture groups participating in every match of an AST node."""
    comptime node = nodes[node_index]
    comptime match node:
        case .Empty(_) | .Literal(_) | .CharClass(_) | .BracketClass(
            _
        ) | .ZeroWidth(_):
            return 0
        case .Or(alternation):
            return _alternation_mandatory_capture_mask[
                nodes, alternation, word
            ]()
        case .Repeat(repeat):
            comptime if repeat.minimum > 0:
                return _mandatory_capture_mask[nodes, repeat.child, word]()
            return 0
        case .Sequence(sequence):
            return _sequence_mandatory_capture_mask[nodes, sequence, 0, word]()
        case .Capture(capture):
            var own = UInt64(0)
            comptime if (capture.index - 1) // 64 == word:
                own = UInt64(1) << UInt64((capture.index - 1) % 64)
            return own | _mandatory_capture_mask[nodes, capture.child, word]()


def _all_captures_mandatory[regex: Regex]() -> Bool:
    """Return whether every numbered group participates in every match."""
    comptime if regex.capture_count == 0:
        return True
    comptime for word in range((regex.capture_count + 63) // 64):
        comptime remaining = min(64, regex.capture_count - word * 64)
        comptime expected = ~UInt64(0) if remaining == 64 else (
            UInt64(1) << UInt64(remaining)
        ) - 1
        comptime if _mandatory_capture_mask[
            regex.nodes, regex.capture_root, word
        ]() != expected:
            return False
    return True


def _fixed_capture_participation(
    nodes: List[RegexNode], node_index: Int
) -> Int:
    # Traverse data at compile time instead of elaborating a template per node.
    ref node = nodes[node_index]
    match node:
        case .Empty(_) | .Literal(_) | .CharClass(_) | .BracketClass(
            _
        ) | .ZeroWidth(_):
            return 0
        case .Capture(ref capture):
            var child = _fixed_capture_participation(nodes, capture.child)
            return child + 1 if child >= 0 else -1
        case .Sequence(ref sequence):
            var total = 0
            for i in range(sequence.count):
                var child = _fixed_capture_participation(
                    nodes, sequence.items[i]
                )
                if child < 0:
                    return -1
                total += child
            return total
        case .Or(ref choices):
            if choices.count == 0:
                return 0
            var expected = _fixed_capture_participation(
                nodes, choices.options[0]
            )
            if expected < 0:
                return -1
            for i in range(1, choices.count):
                if (
                    _fixed_capture_participation(nodes, choices.options[i])
                    != expected
                ):
                    return -1
            return expected
        case .Repeat(ref repeat):
            if repeat.maximum == 0:
                return 0
            var child = _fixed_capture_participation(nodes, repeat.child)
            if child == 0:
                return 0
            if repeat.minimum == 0 or repeat.maximum != 1 or child < 0:
                return -1
            return child


def _constant_capture_count[regex: Regex]() -> Int:
    """Return the fixed participating-group count including group zero."""
    comptime captures = _fixed_capture_participation(
        regex.nodes, regex.capture_root
    )
    comptime if captures < 0:
        return -1
    return captures + 1
