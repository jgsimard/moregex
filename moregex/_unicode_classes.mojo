"""Unicode scalar sets and simple folding lowered to the byte AST."""

from std.utils import StaticTuple

from ._ast import (
    BracketClassNode,
    MAX_BRANCHES,
    MAX_CLASS_RANGES,
    MAX_SEQUENCE_ITEMS,
    OrNode,
    RegexNode,
    SequenceNode,
)
from ._normalization import _add_node, _append_range
from ._ast_equal import _same_bracket_class
from ._unicode_casefold import (
    _FOLD_COUNT,
    _fold_data,
    _fold_member,
    _fold_lower_bound,
    _fold_row,
)


def _ordered_range(
    mut lows: List[Int], mut highs: List[Int], low: Int, high: Int
):
    if low > high:
        return
    if len(lows) > 0 and low <= highs[len(highs) - 1] + 1:
        highs[len(highs) - 1] = max(highs[len(highs) - 1], high)
    else:
        lows.append(low)
        highs.append(high)


def _range_contains(lows: List[Int], highs: List[Int], value: Int) -> Bool:
    var low = 0
    var high = len(lows)
    while low < high:
        var middle = (low + high) // 2
        if highs[middle] < value:
            low = middle + 1
        else:
            high = middle
    return low < len(lows) and lows[low] <= value


def _close_unicode_ranges(mut lows: List[Int], mut highs: List[Int]):
    if len(lows) == 1 and lows[0] == highs[0]:
        var value = lows[0]
        lows.clear()
        highs.clear()
        _fold_literal_ranges(value, lows, highs)
        return
    # Visit only folded keys in the original intervals, then merge their
    # missing equivalents. Full equivalence classes need no fixed-point loop.
    var extra_values = List[Int]()
    for index in range(len(lows)):
        var row_index = _fold_lower_bound(lows[index])
        while row_index < _FOLD_COUNT:
            var row = _fold_data(row_index)
            if Int(row >> 32) > highs[index]:
                break
            var offset = Int((row & 0xFFFFFFFF) >> 4)
            for item in range(Int(row & 15)):
                var value = _fold_member(offset + item)
                if not _range_contains(lows, highs, value):
                    extra_values.append(value)
            row_index += 1
    if len(extra_values) == 0:
        return
    # Bottom-up merge sort bounds preparation work for large Unicode ranges.
    var scratch = List[Int](length=len(extra_values), fill=0)
    var width = 1
    while width < len(extra_values):
        for start in range(0, len(extra_values), width * 2):
            var left = start
            var middle = min(start + width, len(extra_values))
            var right = middle
            var end = min(start + width * 2, len(extra_values))
            for target in range(start, end):
                if right == end or (
                    left < middle and extra_values[left] <= extra_values[right]
                ):
                    scratch[target] = extra_values[left]
                    left += 1
                else:
                    scratch[target] = extra_values[right]
                    right += 1
        for index in range(len(extra_values)):
            extra_values[index] = scratch[index]
        width *= 2
    var extra_lows = List[Int]()
    var extra_highs = List[Int]()
    for value in extra_values:
        _ordered_range(extra_lows, extra_highs, value, value)
    var merged_lows = List[Int]()
    var merged_highs = List[Int]()
    var original = 0
    var extra = 0
    while original < len(lows) or extra < len(extra_lows):
        if extra == len(extra_lows) or (
            original < len(lows) and lows[original] <= extra_lows[extra]
        ):
            _ordered_range(
                merged_lows, merged_highs, lows[original], highs[original]
            )
            original += 1
        else:
            _ordered_range(
                merged_lows, merged_highs, extra_lows[extra], extra_highs[extra]
            )
            extra += 1
    lows = merged_lows^
    highs = merged_highs^


def _complement_unicode_ranges(
    mut lows: List[Int], mut highs: List[Int], maximum: Int = 0x10FFFF
):
    var result_lows = List[Int]()
    var result_highs = List[Int]()
    var next = 0
    for index in range(len(lows)):
        _ordered_range(result_lows, result_highs, next, lows[index] - 1)
        next = highs[index] + 1
    _ordered_range(result_lows, result_highs, next, maximum)
    lows = result_lows^
    highs = result_highs^


def _fold_literal_ranges(value: Int, mut lows: List[Int], mut highs: List[Int]):
    var index = _fold_row(value)
    if index < 0:
        _append_range(lows, highs, value, value)
        return
    var row = _fold_data(index)
    var offset = Int((row & 0xFFFFFFFF) >> 4)
    for item in range(Int(row & 15)):
        var member = _fold_member(offset + item)
        _append_range(lows, highs, member, member)


def _byte_range(mut nodes: List[RegexNode], low: Int, high: Int) -> Int:
    var lows = StaticTuple[Int, MAX_CLASS_RANGES]()
    var highs = StaticTuple[Int, MAX_CLASS_RANGES]()
    lows[0] = low
    highs[0] = high
    return _add_node(
        nodes, RegexNode.BracketClass(BracketClassNode(lows, highs, 1, False))
    )


def _unicode_alternatives(
    mut nodes: List[RegexNode], choices: List[Int]
) -> Int:
    if len(choices) == 1:
        return choices[0]
    if len(choices) == 0:
        # An empty character set must fail, rather than match an empty string.
        return _add_node(
            nodes,
            RegexNode.BracketClass(
                BracketClassNode(
                    StaticTuple[Int, MAX_CLASS_RANGES](),
                    StaticTuple[Int, MAX_CLASS_RANGES](),
                    0,
                    False,
                )
            ),
        )
    if len(choices) > MAX_BRANCHES:
        var groups = List[Int]()
        for start in range(0, len(choices), MAX_BRANCHES):
            var chunk = List[Int]()
            for index in range(start, min(start + MAX_BRANCHES, len(choices))):
                chunk.append(choices[index])
            groups.append(_unicode_alternatives(nodes, chunk))
        return _unicode_alternatives(nodes, groups)
    var options = StaticTuple[Int, MAX_BRANCHES]()
    for index in range(len(choices)):
        options[index] = choices[index]
    return _add_node(nodes, RegexNode.Or(OrNode(options, len(choices))))


def _unicode_sequence(mut nodes: List[RegexNode], first: Int, rest: Int) -> Int:
    var items = StaticTuple[Int, MAX_SEQUENCE_ITEMS]()
    items[0] = first
    if nodes[rest].isa[SequenceNode]():
        var sequence = nodes[rest][SequenceNode]
        if sequence.count < MAX_SEQUENCE_ITEMS:
            for index in range(sequence.count):
                items[index + 1] = sequence.items[index]
            return _add_node(
                nodes,
                RegexNode.Sequence(SequenceNode(items, sequence.count + 1)),
            )
    items[1] = rest
    return _add_node(nodes, RegexNode.Sequence(SequenceNode(items, 2)))


def _encode_scalar(value: Int, width: Int) -> StaticTuple[Int, 4]:
    var result = StaticTuple[Int, 4]()
    var remaining = value
    for index in range(width - 1, 0, -1):
        result[index] = 0x80 | (remaining & 0x3F)
        remaining >>= 6
    var lead = 0 if width == 1 else (
        0xC0 if width == 2 else (0xE0 if width == 3 else 0xF0)
    )
    result[0] = lead | remaining
    return result


def _lower_utf8_interval(
    mut nodes: List[RegexNode],
    low: StaticTuple[Int, 4],
    high: StaticTuple[Int, 4],
    depth: Int,
    width: Int,
) -> Int:
    if depth == width - 1:
        return _byte_range(nodes, low[depth], high[depth])
    if low[depth] == high[depth]:
        var prefix = _byte_range(nodes, low[depth], low[depth])
        var suffix = _lower_utf8_interval(nodes, low, high, depth + 1, width)
        return _unicode_sequence(nodes, prefix, suffix)

    var first_partial = False
    var last_partial = False
    for index in range(depth + 1, width):
        first_partial = first_partial or low[index] != 0x80
        last_partial = last_partial or high[index] != 0xBF
    var choices = List[Int]()
    var first = low[depth]
    var last = high[depth]
    if first_partial:
        var end = low
        for index in range(depth + 1, width):
            end[index] = 0xBF
        var prefix = _byte_range(nodes, first, first)
        var suffix = _lower_utf8_interval(nodes, low, end, depth + 1, width)
        choices.append(_unicode_sequence(nodes, prefix, suffix))
        first += 1
    if first <= last - Int(last_partial):
        var prefix = _byte_range(nodes, first, last - Int(last_partial))
        var suffix = _byte_range(nodes, 0x80, 0xBF)
        for _ in range(width - depth - 2):
            suffix = _unicode_sequence(
                nodes, _byte_range(nodes, 0x80, 0xBF), suffix
            )
        choices.append(_unicode_sequence(nodes, prefix, suffix))
    if last_partial:
        var start = high
        for index in range(depth + 1, width):
            start[index] = 0x80
        var prefix = _byte_range(nodes, last, last)
        var suffix = _lower_utf8_interval(nodes, start, high, depth + 1, width)
        choices.append(_unicode_sequence(nodes, prefix, suffix))
    return _unicode_alternatives(nodes, choices)


def _build_unicode_class(
    mut nodes: List[RegexNode], lows: List[Int], highs: List[Int]
) -> Int:
    var choices = List[Int]()
    var byte_lows = StaticTuple[Int, MAX_CLASS_RANGES]()
    var byte_highs = StaticTuple[Int, MAX_CLASS_RANGES]()
    var byte_count = 0
    for index in range(len(lows)):
        if lows[index] > 0x7F:
            break
        byte_lows[byte_count] = lows[index]
        byte_highs[byte_count] = min(highs[index], 0x7F)
        byte_count += 1
        if byte_count == MAX_CLASS_RANGES:
            choices.append(
                _add_node(
                    nodes,
                    RegexNode.BracketClass(
                        BracketClassNode(
                            byte_lows, byte_highs, byte_count, False
                        )
                    ),
                )
            )
            byte_count = 0
    if byte_count > 0:
        choices.append(
            _add_node(
                nodes,
                RegexNode.BracketClass(
                    BracketClassNode(byte_lows, byte_highs, byte_count, False)
                ),
            )
        )
    # Splitting at UTF-8 widths and the surrogate gap prevents overlong
    # encodings, surrogates, continuation starts, and values above U+10FFFF.
    var starts: Array[Int, 4] = [0x80, 0x800, 0xE000, 0x10000]
    var ends: Array[Int, 4] = [0x7FF, 0xD7FF, 0xFFFF, 0x10FFFF]
    var widths: Array[Int, 4] = [2, 3, 3, 4]
    for part in range(4):
        for index in range(len(lows)):
            var low = max(lows[index], starts[part])
            var high = min(highs[index], ends[part])
            if low <= high:
                var lowered = _lower_utf8_interval(
                    nodes,
                    _encode_scalar(low, widths[part]),
                    _encode_scalar(high, widths[part]),
                    0,
                    widths[part],
                )
                if nodes[lowered].isa[OrNode]():
                    var alternatives = nodes[lowered][OrNode]
                    for option in range(alternatives.count):
                        choices.append(alternatives.options[option])
                else:
                    choices.append(lowered)
    return _unicode_alternatives(nodes, choices)


def _factor_two_byte_classes(mut nodes: List[RegexNode], root: Int) -> Int:
    if not nodes[root].isa[OrNode]():
        return root
    var alternation = nodes[root][OrNode]
    var used = List[Bool](length=alternation.count, fill=False)
    var choices = List[Int]()
    for index in range(alternation.count):
        if used[index]:
            continue
        var option = alternation.options[index]
        if not nodes[option].isa[SequenceNode]():
            choices.append(option)
            continue
        var sequence = nodes[option][SequenceNode]
        if (
            sequence.count != 2
            or not nodes[sequence.items[1]].isa[BracketClassNode]()
        ):
            choices.append(option)
            continue
        var first = sequence.items[0]
        var lows = List[Int]()
        var highs = List[Int]()
        for candidate in range(index, alternation.count):
            var other = alternation.options[candidate]
            if used[candidate] or not nodes[other].isa[SequenceNode]():
                continue
            var other_sequence = nodes[other][SequenceNode]
            if (
                other_sequence.count != 2
                or not nodes[other_sequence.items[1]].isa[BracketClassNode]()
            ):
                continue
            if not _same_bracket_class(
                nodes[first][BracketClassNode],
                nodes[other_sequence.items[0]][BracketClassNode],
            ):
                continue
            var suffix = nodes[other_sequence.items[1]][BracketClassNode]
            for item in range(suffix.count):
                _append_range(
                    lows, highs, suffix.lows[item], suffix.highs[item]
                )
            used[candidate] = True
        var byte_lows = StaticTuple[Int, MAX_CLASS_RANGES]()
        var byte_highs = StaticTuple[Int, MAX_CLASS_RANGES]()
        for item in range(len(lows)):
            byte_lows[item] = lows[item]
            byte_highs[item] = highs[item]
        var suffix = _add_node(
            nodes,
            RegexNode.BracketClass(
                BracketClassNode(byte_lows, byte_highs, len(lows), False)
            ),
        )
        choices.append(_unicode_sequence(nodes, first, suffix))
    return _unicode_alternatives(nodes, choices)


def _intern_class_node(
    mut nodes: List[RegexNode], var candidate: RegexNode
) -> Int:
    # Bound interpreter allocations: scanning a large arena for every class
    # copies predicate payloads repeatedly. Large expressions use bytecode and
    # do not need this small-pattern specialization-key deduplication.
    if len(nodes) > 256:
        return _add_node(nodes, candidate^)
    # Repeated letters, including letters in different alternatives, share the
    # same immutable class graph instead of multiplying specialization keys.
    for index in range(len(nodes)):
        ref existing = nodes[index]
        if (
            candidate.isa[BracketClassNode]()
            and existing.isa[BracketClassNode]()
        ):
            if _same_bracket_class(
                candidate[BracketClassNode], existing[BracketClassNode]
            ):
                return index
        elif candidate.isa[SequenceNode]() and existing.isa[SequenceNode]():
            ref left = candidate[SequenceNode]
            ref right = existing[SequenceNode]
            var same = left.count == right.count
            if same:
                for item in range(left.count):
                    same = same and left.items[item] == right.items[item]
            if same:
                return index
        elif candidate.isa[OrNode]() and existing.isa[OrNode]():
            ref left = candidate[OrNode]
            ref right = existing[OrNode]
            var same = left.count == right.count
            if same:
                for item in range(left.count):
                    same = same and left.options[item] == right.options[item]
            if same:
                return index
    return _add_node(nodes, candidate^)


def _append_class_graph(
    source: List[RegexNode],
    root: Int,
    mut destination: List[RegexNode],
    mut mapping: List[Int],
) -> Int:
    if mapping[root] >= 0:
        return mapping[root]
    ref node = source[root]
    var result: Int
    if node.isa[BracketClassNode]():
        var copied = node.copy()
        result = _intern_class_node(destination, copied^)
    elif node.isa[SequenceNode]():
        var sequence = node[SequenceNode]
        var items = StaticTuple[Int, MAX_SEQUENCE_ITEMS]()
        for index in range(sequence.count):
            items[index] = _append_class_graph(
                source, sequence.items[index], destination, mapping
            )
        result = _intern_class_node(
            destination, RegexNode.Sequence(SequenceNode(items, sequence.count))
        )
    else:
        var alternation = node[OrNode]
        var options = StaticTuple[Int, MAX_BRANCHES]()
        for index in range(alternation.count):
            options[index] = _append_class_graph(
                source, alternation.options[index], destination, mapping
            )
        result = _intern_class_node(
            destination, RegexNode.Or(OrNode(options, alternation.count))
        )
    mapping[root] = result
    return result


def _lower_unicode_class(
    mut nodes: List[RegexNode], lows: List[Int], highs: List[Int]
) -> Int:
    # ASCII scalar sets already are byte predicates. Avoid interning them by
    # scanning the full arena for every repeated numeric class in large regexes.
    if len(lows) <= MAX_CLASS_RANGES and (
        len(highs) == 0 or highs[len(highs) - 1] < 128
    ):
        var byte_lows = StaticTuple[Int, MAX_CLASS_RANGES]()
        var byte_highs = StaticTuple[Int, MAX_CLASS_RANGES]()
        for index in range(len(lows)):
            byte_lows[index] = lows[index]
            byte_highs[index] = highs[index]
        return _add_node(
            nodes,
            RegexNode.BracketClass(
                BracketClassNode(byte_lows, byte_highs, len(lows), False)
            ),
        )
    # Prepare each class locally, so discarded interval splits and factoring
    # intermediates never inflate every downstream regex specialization.
    var prepared = List[RegexNode]()
    var root = _build_unicode_class(prepared, lows, highs)
    root = _factor_two_byte_classes(prepared, root)
    var mapping = List[Int](length=len(prepared), fill=-1)
    return _append_class_graph(prepared, root, nodes, mapping)


@fieldwise_init
struct _FoldedScalarClass(Copyable):
    """Prepared byte AST for one scalar's Unicode folding class."""

    var scalar: Int
    var nodes: List[RegexNode]
    var root: Int


def _prepare_folded_scalar_class(scalar: Int) -> _FoldedScalarClass:
    var lows = List[Int]()
    var highs = List[Int]()
    _fold_literal_ranges(scalar, lows, highs)
    var prepared = List[RegexNode]()
    var root = _build_unicode_class(prepared, lows, highs)
    root = _factor_two_byte_classes(prepared, root)
    return _FoldedScalarClass(scalar, prepared^, root)


def _append_folded_scalar_class(
    mut nodes: List[RegexNode], prepared: _FoldedScalarClass
) -> Int:
    var mapping = List[Int](length=len(prepared.nodes), fill=-1)
    return _append_class_graph(prepared.nodes, prepared.root, nodes, mapping)
