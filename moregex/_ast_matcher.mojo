"""Generic compile-time AST matcher."""

from std.utils import StaticTuple

from ._width import (
    _fixed_node_width,
    _semantic_fixed_width,
    _semantic_minimum_width,
)
from ._ast import (
    BracketClassNode,
    CaptureNode,
    LiteralNode,
    OrNode,
    RegexNode,
    RepeatNode,
    SequenceNode,
)
from ._common import (
    _MatchResult,
    _bracket_accepts,
    _match_class,
    _match_literal,
    _zero_width_matches,
)

from ._byte_predicates import _build_bracket_masks
from ._program_size import _program_states
from ._analysis import _is_one_byte_class_node
from ._byte_scan import _one_byte_run_end


def _first_byte_masks(
    nodes: List[RegexNode], index: Int
) -> StaticTuple[UInt64, 4]:
    """Conservative start-byte masks without specializing on the entire AST."""
    ref node = nodes[index]
    var masks = StaticTuple[UInt64, 4]()
    if node.isa[BracketClassNode]():
        var bracket = node[BracketClassNode]
        for item in range(bracket.count):
            for value in range(
                max(0, bracket.lows[item]), min(255, bracket.highs[item]) + 1
            ):
                masks[value // 64] |= UInt64(1) << UInt64(value % 64)
        if bracket.negated:
            for word in range(4):
                masks[word] = ~masks[word]
        return masks
    if node.isa[LiteralNode]():
        ref literal = node[LiteralNode].value
        if literal.byte_length() > 0:
            var value = Int(literal.as_bytes()[0])
            masks[value // 64] |= UInt64(1) << UInt64(value % 64)
        return masks
    if node.isa[CaptureNode]():
        return _first_byte_masks(nodes, node[CaptureNode].child)
    if node.isa[RepeatNode]():
        var repeat = node[RepeatNode]
        return masks if repeat.maximum == 0 else _first_byte_masks(
            nodes, repeat.child
        )
    if node.isa[SequenceNode]():
        var sequence = node[SequenceNode]
        for item in range(sequence.count):
            var child = _first_byte_masks(nodes, sequence.items[item])
            for word in range(4):
                masks[word] |= child[word]
            if _semantic_minimum_width(nodes, sequence.items[item]) > 0:
                break
        return masks
    if node.isa[OrNode]():
        var alternation = node[OrNode]
        for item in range(alternation.count):
            var child = _first_byte_masks(nodes, alternation.options[item])
            for word in range(4):
                masks[word] |= child[word]
        return masks
    # Unknown predicates and assertions may conservatively accept any start.
    for word in range(4):
        masks[word] = ~UInt64(0)
    return masks


def _alternation_has_unique_width(
    nodes: List[RegexNode], alternation: OrNode
) -> Bool:
    """Whether matching alternatives cannot disagree about consumed width."""
    var widths = List[Int]()
    var starts = List[StaticTuple[UInt64, 4]]()
    for option in range(alternation.count):
        var child = alternation.options[option]
        var width = _semantic_fixed_width(nodes, child, False)
        if width <= 0:
            return False
        var mask = _first_byte_masks(nodes, child)
        for prior in range(len(widths)):
            if widths[prior] != width:
                for word in range(4):
                    if starts[prior][word] & mask[word] != 0:
                        return False
        widths.append(width)
        starts.append(mask)
    return True


@inline(.never)
def _match_disjoint_alternation[
    nodes: List[RegexNode], node_index: Int
](text: StringSpan, start: Int) -> Optional[_MatchResult]:
    # Keep variable UTF-8 widths opaque to LLVM's tail duplication. The
    # alternatives are disjoint, so the sequence continuation is needed once.
    return _match_node[nodes, node_index](text, start)


@inline(.always)
def _match_sequence_from[
    nodes: List[RegexNode], sequence: SequenceNode, item: Int
](text: StringSpan, start: Int) -> Optional[_MatchResult]:
    comptime guard item != sequence.count else:
        return _MatchResult(0)
    comptime child_index = sequence.items[item]
    comptime child = nodes[child_index]
    comptime match child:
        case .Or(alternation):
            # Share the suffix for fixed-width or lead-byte-disjoint choices.
            # Folded scalar sequences would otherwise expand exponentially.
            comptime if not (
                _fixed_node_width[nodes, child_index]() >= 0
                or _alternation_has_unique_width(nodes, alternation)
            ):
                comptime for option in range(alternation.count):
                    var alternative = _match_node[
                        nodes, alternation.options[option]
                    ](text, start)
                    if alternative:
                        var alternative_length = (
                            alternative.unsafe_value().consumed()
                        )
                        var suffix = _match_sequence_from[
                            nodes, sequence, item + 1
                        ](text, start + alternative_length)
                        if suffix:
                            return _MatchResult(
                                alternative_length
                                + suffix.unsafe_value().consumed()
                            )
                return None
        case .Repeat(repeat):
            comptime child_width = _fixed_node_width[nodes, repeat.child]()
            comptime if child_width > 0:
                comptime if not repeat.greedy:
                    var lazy_count = 0
                    var lazy_consumed = 0
                    while lazy_count < repeat.minimum:
                        var required = _match_node[nodes, repeat.child](
                            text, start + lazy_consumed
                        )
                        if not required:
                            return None
                        lazy_count += 1
                        lazy_consumed += child_width

                    while True:
                        var lazy_suffix = _match_sequence_from[
                            nodes, sequence, item + 1
                        ](text, start + lazy_consumed)
                        if lazy_suffix:
                            return _MatchResult(
                                lazy_consumed
                                + lazy_suffix.unsafe_value().consumed()
                            )
                        comptime if repeat.maximum >= 0:
                            if lazy_count >= repeat.maximum:
                                break
                        var next = _match_node[nodes, repeat.child](
                            text, start + lazy_consumed
                        )
                        if not next:
                            break
                        lazy_count += 1
                        lazy_consumed += child_width
                    return None

                var count = 0
                var consumed = 0
                comptime if _is_one_byte_class_node[nodes, repeat.child]():
                    var limit = text.byte_length()
                    comptime if repeat.maximum >= 0:
                        limit = start + min(repeat.maximum, limit - start)
                    consumed = (
                        _one_byte_run_end[nodes, repeat.child](
                            text, start, limit
                        )
                        - start
                    )
                    count = consumed
                else:
                    while True:
                        comptime if repeat.maximum >= 0:
                            if count >= repeat.maximum:
                                break
                        var result = _match_node[nodes, repeat.child](
                            text, start + consumed
                        )
                        if not result:
                            break
                        count += 1
                        consumed += child_width

                while count >= repeat.minimum:
                    var suffix = _match_sequence_from[
                        nodes, sequence, item + 1
                    ](text, start + consumed)
                    if suffix:
                        return _MatchResult(
                            consumed + suffix.unsafe_value().consumed()
                        )
                    count -= 1
                    consumed -= child_width
                return None
        case _:
            pass

    var result: Optional[_MatchResult]
    comptime if child.isa[OrNode]():
        comptime if _fixed_node_width[
            nodes, child_index
        ]() < 0 and _alternation_has_unique_width(nodes, child[OrNode]):
            result = _match_disjoint_alternation[nodes, child_index](
                text, start
            )
        else:
            result = _match_node[nodes, child_index](text, start)
    else:
        result = _match_node[nodes, child_index](text, start)
    if not result:
        return None
    var suffix = _match_sequence_from[nodes, sequence, item + 1](
        text, start + result.unsafe_value().consumed()
    )
    if not suffix:
        return None
    return _MatchResult(
        result.unsafe_value().consumed() + suffix.unsafe_value().consumed()
    )


@inline(.always)
def _match_node_impl[
    nodes: List[RegexNode], node_index: Int
](text: StringSpan, start: Int) -> Optional[_MatchResult]:
    comptime node = nodes[node_index]
    comptime match node:
        case .Empty(_):
            return _MatchResult(0)
        case .Literal(literal):
            return _match_literal[literal.value](text, start)
        case .CharClass(char_class):
            return _match_class[char_class.kind](text, start)
        case .BracketClass(bracket):
            if start >= text.byte_length():
                return None
            var value = Int(text.as_bytes()[start])
            comptime if bracket.count >= 3:
                comptime masks = _build_bracket_masks(bracket)
                var bit = UInt64(1) << UInt64(value % 64)
                return (
                    _MatchResult(1) if masks[value // 64] & bit != 0 else None
                )
            return _MatchResult(1) if _bracket_accepts[bracket](value) else None
        case .ZeroWidth(zero_width):
            return _MatchResult(0) if _zero_width_matches(
                zero_width.kind, text, start
            ) else None
        case .Or(alternation):
            comptime for i in range(alternation.count):
                var result = _match_node[nodes, alternation.options[i]](
                    text, start
                )
                if result:
                    return result^
            return None
        case .Repeat(repeat):
            comptime if _is_one_byte_class_node[nodes, repeat.child]():
                var limit = text.byte_length()
                comptime if not repeat.greedy:
                    limit = start + min(repeat.minimum, limit - start)
                elif repeat.maximum >= 0:
                    limit = start + min(repeat.maximum, limit - start)
                var consumed = (
                    _one_byte_run_end[nodes, repeat.child](text, start, limit)
                    - start
                )
                if consumed >= repeat.minimum:
                    return _MatchResult(consumed)
                return None
            var count = 0
            var consumed = 0
            while True:
                comptime if not repeat.greedy:
                    if count >= repeat.minimum:
                        break
                comptime if repeat.maximum >= 0:
                    if count >= repeat.maximum:
                        break
                var result = _match_node[nodes, repeat.child](
                    text, start + consumed
                )
                if not result or result.unsafe_value().consumed() == 0:
                    break
                count += 1
                consumed += result.unsafe_value().consumed()
            if count >= repeat.minimum:
                return _MatchResult(consumed)
            return None
        case .Sequence(sequence):
            return _match_sequence_from[nodes, sequence, 0](text, start)
        case .Capture(capture):
            return _match_node[nodes, capture.child](text, start)


@inline(.never)
def _match_large_node[
    nodes: List[RegexNode], node_index: Int
](text: StringSpan, start: Int) -> Optional[_MatchResult]:
    return _match_node_impl[nodes, node_index](text, start)


@inline(.always)
def _match_node[
    nodes: List[RegexNode], node_index: Int
](text: StringSpan, start: Int) -> Optional[_MatchResult]:
    comptime node = nodes[node_index]
    # Keep folded literal sequences inline: their short alternatives depend
    # on continuation folding. Bound duplication for larger repeated trees.
    comptime if (
        node.isa[OrNode]() or node.isa[SequenceNode]() or node.isa[RepeatNode]()
    ) and _contains_repeat(nodes, node_index) and _program_states(
        nodes, node_index
    ) > 16:
        return _match_large_node[nodes, node_index](text, start)
    return _match_node_impl[nodes, node_index](text, start)


def _contains_repeat(nodes: List[RegexNode], index: Int) -> Bool:
    ref node = nodes[index]
    match node:
        case .Repeat(_):
            return True
        case .Capture(capture):
            return _contains_repeat(nodes, capture.child)
        case .Sequence(sequence):
            for item in range(sequence.count):
                if _contains_repeat(nodes, sequence.items[item]):
                    return True
        case .Or(alternation):
            for option in range(alternation.count):
                if _contains_repeat(nodes, alternation.options[option]):
                    return True
        case _:
            pass
    return False
