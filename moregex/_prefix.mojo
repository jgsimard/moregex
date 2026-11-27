"""Bounded, conservative multi-byte prefilters for variable-width matches."""

from std.utils import StaticTuple

from ._ast import BracketClassNode, RegexNode
from ._analysis import _bracket_mask
from ._byte_predicates import _build_bracket_masks
from ._width import _semantic_fixed_width
from ._common import _runtime_class_accepts
from ._unicode_predicates import _unicode_accepts


def _prefix_byte_masks(
    nodes: List[RegexNode], index: Int, limit: Int
) -> List[StaticTuple[UInt64, 4]]:
    """Union possible bytes at guaranteed offsets, stopping at uncertain widths.

    Alternatives share only their common prefix length. A variable-width child
    ends a sequence's prefix: later bytes cannot be assigned a fixed offset.
    Ignoring correlations between offsets admits false positives only.
    """
    var result = List[StaticTuple[UInt64, 4]]()
    if limit <= 0:
        return result^
    ref node = nodes[index]
    match node:
        case .Literal(ref literal):
            for offset in range(min(limit, literal.value.byte_length())):
                var masks = StaticTuple[UInt64, 4]()
                var value = Int(literal.value.as_bytes()[offset])
                masks[value // 64] |= UInt64(1) << UInt64(value % 64)
                result.append(masks)
        case .BracketClass(ref bracket):
            result.append(_build_bracket_masks(bracket))
        case .Capture(ref capture):
            return _prefix_byte_masks(nodes, capture.child, limit)
        case .Or(ref alternation):
            for option in range(alternation.count):
                var child = _prefix_byte_masks(
                    nodes, alternation.options[option], limit
                )
                if option == 0:
                    result = child^
                else:
                    while len(result) > len(child):
                        _ = result.pop()
                    for offset in range(len(result)):
                        for word in range(4):
                            result[offset][word] |= child[offset][word]
                if len(result) == 0:
                    break
        case .Sequence(ref sequence):
            for item in range(sequence.count):
                var index = sequence.items[item]
                var child = _prefix_byte_masks(
                    nodes, index, limit - len(result)
                )
                var child_length = len(child)
                for offset in range(child_length):
                    result.append(child[offset])
                if (
                    len(result) == limit
                    or _semantic_fixed_width(nodes, index) != child_length
                ):
                    break
        case .Repeat(ref repeat):
            if repeat.minimum > 0:
                var child = _prefix_byte_masks(nodes, repeat.child, limit)
                var child_width = _semantic_fixed_width(nodes, repeat.child)
                for _ in range(min(repeat.minimum, limit)):
                    for offset in range(len(child)):
                        if len(result) == limit:
                            return result^
                        result.append(child[offset])
                    if child_width <= 0 or child_width != len(child):
                        break
        case .CharClass(ref kind):
            var masks = StaticTuple[UInt64, 4]()
            for value in range(256):
                var accepts = _runtime_class_accepts(kind.kind, value)
                if kind.kind >= 10:
                    accepts = _unicode_accepts(
                        kind.kind, value
                    ) if value < 128 else (0xC2 <= value <= 0xF4)
                elif kind.kind == 5 or kind.kind == 6:
                    accepts = value < 128 or 0xC2 <= value <= 0xF4
                if accepts:
                    masks[value // 64] |= UInt64(1) << UInt64(value % 64)
            result.append(masks)
        case .Empty(_) | .ZeroWidth(_):
            # Unhandled consuming predicates stop extraction; assertions are
            # skipped by the enclosing sequence's zero-width check.
            pass
    return result^


@fieldwise_init
struct _PrefixPrefilter(Copyable):
    var offsets: StaticTuple[Int, 3]
    var classes: List[BracketClassNode]
    var count: Int


def _prefix_prefilter(nodes: List[RegexNode], root: Int) -> _PrefixPrefilter:
    """Choose up to three narrow byte sets from the first eight prefix bytes."""
    var plan = _PrefixPrefilter(
        StaticTuple[Int, 3](), List[BracketClassNode](), 0
    )
    var prefix = _prefix_byte_masks(nodes, root, 8)
    var used = StaticTuple[Bool, 8]()
    for probe in range(3):
        var best = -1
        var best_score = 257
        for offset in range(len(prefix)):
            if used[offset]:
                continue
            var coverage = 0
            var all_utf8_leads = True
            for value in range(256):
                if prefix[offset][value // 64] & (
                    UInt64(1) << UInt64(value % 64)
                ):
                    coverage += 1
                    all_utf8_leads = all_utf8_leads and 0xC2 <= value <= 0xF4
            if coverage == 0 or coverage > 16:
                continue
            # UTF-8 lead bytes occur frequently in non-ASCII text. Prefer
            # continuation bytes or ASCII at equally narrow positions.
            var score = coverage * (16 if all_utf8_leads else 1)
            if score < best_score:
                best = offset
                best_score = score
        if best < 0:
            break
        used[best] = True
        plan.offsets[probe] = best
        var bracket = BracketClassNode(
            StaticTuple[Int, 32](), StaticTuple[Int, 32](), 0, False
        )
        for value in range(256):
            if prefix[best][value // 64] & (UInt64(1) << UInt64(value % 64)):
                bracket.lows[bracket.count] = value
                bracket.highs[bracket.count] = value
                bracket.count += 1
        plan.classes.append(bracket)
        plan.count += 1
    # One byte alone does not justify replacing the existing start filter.
    if plan.count < 2:
        plan.count = 0
    return plan^


@inline(.always)
def _prefix_mask[
    plan: _PrefixPrefilter, width: Int
](text: StringSpan, offset: Int) -> SIMD[.bool, width]:
    var accepted = SIMD[.bool, width](fill=True)
    comptime for probe in range(plan.count):
        var values = text.unsafe_ptr().unsafe_load[width=width, alignment=1](
            offset + plan.offsets[probe]
        )
        accepted &= _bracket_mask[plan.classes[probe], width](values)
    return accepted
