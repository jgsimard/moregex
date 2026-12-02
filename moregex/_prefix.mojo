"""Bounded, conservative multi-byte prefilters for variable-width matches."""

from std.utils import StaticTuple
from std.bit import pop_count, count_trailing_zeros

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
                var masks = StaticTuple[UInt64, 4](fill=0)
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
            var masks = StaticTuple[UInt64, 4](fill=0)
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
    # Score each byte set once. Counting its four words avoids repeated
    # scans over all 256 byte values for every probe.
    var scores = Array[Int, 8](fill=257)
    for offset in range(len(prefix)):
        var coverage = 0
        for word in range(4):
            coverage += Int(pop_count(prefix[offset][word]))
        if coverage == 0 or coverage > 16:
            continue
        # C2..F4 occupies bits 2..52 of the final 64-bit word.
        var utf8_leads = ((UInt64(1) << 53) - 1) & ~UInt64(3)
        var all_utf8_leads = (
            prefix[offset][0] | prefix[offset][1] | prefix[offset][2]
        ) == 0 and (prefix[offset][3] & ~utf8_leads) == 0
        scores[offset] = coverage * (16 if all_utf8_leads else 1)
    for probe in range(3):
        var best = -1
        var best_score = 257
        for offset in range(len(prefix)):
            if scores[offset] < best_score:
                best = offset
                best_score = scores[offset]
        if best < 0:
            break
        scores[best] = 257
        plan.offsets[probe] = best
        var bracket = BracketClassNode(
            StaticTuple[Int, 32](), StaticTuple[Int, 32](), 0, False
        )
        for word in range(4):
            var pending = prefix[best][word]
            while pending != 0:
                var value = word * 64 + Int(count_trailing_zeros(pending))
                pending &= pending - 1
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
