"""Shared byte masks, character predicates, and NFA assertions."""

from std.utils import StaticTuple

from ._ast import BracketClassNode


@inline(.always)
def _runtime_bracket_accepts(node: BracketClassNode, value: Int) -> Bool:
    for item in range(node.count):
        if node.lows[item] <= value <= node.highs[item]:
            return not node.negated
    return node.negated


@inline(.always)
def _build_bracket_masks(node: BracketClassNode) -> StaticTuple[UInt64, 4]:
    """Compile a bracket class into a 256-bit byte lookup table."""
    var masks = StaticTuple[UInt64, 4](fill=0)
    for item in range(node.count):
        var low = max(0, node.lows[item])
        var high = min(255, node.highs[item])
        if low > high:
            continue
        var first = low // 64
        var last = high // 64
        for word in range(first, last + 1):
            var begin = low % 64 if word == first else 0
            var end = high % 64 if word == last else 63
            masks[word] |= (~UInt64(0) << UInt64(begin)) & (
                ~UInt64(0) >> UInt64(63 - end)
            )
    if node.negated:
        for word in range(4):
            masks[word] = ~masks[word]
    return masks
