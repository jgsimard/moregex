"""Sorted interval operations used by nested regex character classes."""

from ._normalization import _append_range
from ._unicode_classes import _ordered_range


@fieldwise_init
struct _ClassSet(Copyable):
    var lows: List[Int]
    var highs: List[Int]
    var scalar: Int


def _empty_class_set() -> _ClassSet:
    return _ClassSet(List[Int](), List[Int](), -1)


def _class_union(mut left: _ClassSet, right: _ClassSet):
    for i in range(len(right.lows)):
        _append_range(left.lows, left.highs, right.lows[i], right.highs[i])
    left.scalar = -1


def _class_intersection(left: _ClassSet, right: _ClassSet) -> _ClassSet:
    var result = _empty_class_set()
    var i = 0
    var j = 0
    while i < len(left.lows) and j < len(right.lows):
        _ordered_range(
            result.lows,
            result.highs,
            max(left.lows[i], right.lows[j]),
            min(left.highs[i], right.highs[j]),
        )
        if left.highs[i] < right.highs[j]:
            i += 1
        else:
            j += 1
    return result^


def _class_difference(left: _ClassSet, right: _ClassSet) -> _ClassSet:
    var result = _empty_class_set()
    var cursor = 0
    for i in range(len(left.lows)):
        var low = left.lows[i]
        var high = left.highs[i]
        while cursor < len(right.lows) and right.highs[cursor] < low:
            cursor += 1
        var j = cursor
        while j < len(right.lows) and right.lows[j] <= high:
            _ordered_range(
                result.lows, result.highs, low, min(high, right.lows[j] - 1)
            )
            low = max(low, right.highs[j] + 1)
            j += 1
        _ordered_range(result.lows, result.highs, low, high)
    return result^
