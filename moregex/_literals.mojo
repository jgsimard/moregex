"""Specialized literal-alternation kernels."""

from ._ast import (
    BracketClassNode,
    LiteralNode,
    MAX_BRANCHES,
    OrNode,
    RegexNode,
    SequenceNode,
)
from std.bit import count_trailing_zeros
from std.memory import pack_bits
from std.sys import CompilationTarget, llvm_intrinsic
from std.utils import StaticTuple

from ._common import (
    CLASS_SIMD_WIDTH,
    _match_checksum,
    _match_literal,
)

from ._analysis import (
    _all_literal_options,
    _literal_alternation_same_first_byte,
    _sequence_prefix_literal_index,
)


def _literal_alternation_first_masks[
    nodes: List[RegexNode], alternation: OrNode
]() -> StaticTuple[UInt64, 4]:
    """Build a compact lookup set for all literal-leading bytes."""
    var masks = StaticTuple[UInt64, 4]()
    comptime for option in range(alternation.count):
        comptime literal = nodes[alternation.options[option]][LiteralNode]
        comptime first = Int(literal.value.as_bytes()[0])
        masks[first // 64] |= UInt64(1) << UInt64(first % 64)
    return masks


@inline(.always)
def _literal_alternation_first_accepts[
    masks: StaticTuple[UInt64, 4]
](value: Int) -> Bool:
    return masks[value // 64] & (UInt64(1) << UInt64(value % 64)) != 0


@inline(.always)
def _literal_alternation_matches_at[
    nodes: List[RegexNode], alternation: OrNode
](text: StringSpan, start: Int) -> Bool:
    comptime for i in range(alternation.count):
        comptime literal = nodes[alternation.options[i]][LiteralNode]
        comptime first = Int(literal.value.as_bytes()[0])
        if Int(text.as_bytes()[start]) == first:
            if _match_literal[literal.value](text, start):
                return True
    return False


@inline(.always)
def _literal_alternation_max_width[
    nodes: List[RegexNode], alternation: OrNode
]() -> Int:
    var maximum = 0
    comptime for option in range(alternation.count):
        comptime literal = nodes[alternation.options[option]][LiteralNode]
        maximum = max(maximum, literal.value.byte_length())
    return maximum


@inline(.always)
def _literal_alternation_block_fits[
    nodes: List[RegexNode], alternation: OrNode, width: Int
](length: Int, offset: Int) -> Bool:
    comptime maximum = _literal_alternation_max_width[nodes, alternation]()
    return offset + width + maximum - 1 <= length


@inline(.always)
def _literal_alternation_block_matches[
    nodes: List[RegexNode], alternation: OrNode, width: Int
](text: StringSpan, offset: Int, first_values: SIMD[.uint8, width]) -> Bool:
    # _literal_alternation_block_fits proves every shifted vector load below is
    # in bounds for every compile-time branch.
    var pointer = text.unsafe_ptr()
    comptime for i in range(alternation.count):
        comptime literal = nodes[alternation.options[i]][LiteralNode]
        comptime first = literal.value.as_bytes()[0]
        var branch = first_values.eq(first)
        if any(branch):
            comptime for position in range(1, literal.value.byte_length()):
                var values = pointer.unsafe_load[width=width, alignment=1](
                    offset + position
                )
                comptime expected = literal.value.as_bytes()[position]
                branch &= values.eq(expected)
            if any(branch):
                return True
    return False


@inline(.always)
def _literal_alternation_uniform_block_matches[
    nodes: List[RegexNode], alternation: OrNode, width: Int
](text: StringSpan, offset: Int, value: UInt8) -> Bool:
    """Check only alternatives that can start in a uniform-byte block."""
    var pointer = text.unsafe_ptr()
    comptime for i in range(alternation.count):
        comptime literal = nodes[alternation.options[i]][LiteralNode]
        comptime first = literal.value.as_bytes()[0]
        if value == first:
            var branch = SIMD[.bool, width](fill=True)
            comptime for position in range(1, literal.value.byte_length()):
                var values = pointer.unsafe_load[width=width, alignment=1](
                    offset + position
                )
                comptime expected = literal.value.as_bytes()[position]
                branch &= values.eq(expected)
            if any(branch):
                return True
    return False


@inline(.always)
def _literal_alternation_full_mask[
    nodes: List[RegexNode], alternation: OrNode, width: Int
](text: StringSpan, offset: Int, first_values: SIMD[.uint8, width]) -> SIMD[
    .bool, width
]:
    """Return starts where any literal alternative matches completely."""
    var matched = SIMD[.bool, width](fill=False)
    var pointer = text.unsafe_ptr()
    comptime for i in range(alternation.count):
        comptime literal = nodes[alternation.options[i]][LiteralNode]
        comptime first = literal.value.as_bytes()[0]
        var branch = first_values.eq(first)
        comptime for position in range(1, literal.value.byte_length()):
            var values = pointer.unsafe_load[width=width, alignment=1](
                offset + position
            )
            comptime expected = literal.value.as_bytes()[position]
            branch &= values.eq(expected)
        matched |= branch
    return matched


@inline(.always)
def _alternation_two_position_mask[
    nodes: List[RegexNode],
    alternation: OrNode,
    first_position: Int,
    second_position: Int,
    prefixed: Bool,
    width: Int,
](
    first_values: SIMD[.uint8, width],
    second_values: SIMD[.uint8, width],
) -> SIMD[.bool, width]:
    """Filter alternatives using two selected literal positions."""
    var matched = SIMD[.bool, width](fill=False)
    comptime for i in range(alternation.count):
        comptime first = _alternation_byte[
            nodes, alternation, first_position, prefixed, False, i
        ]()
        comptime second = _alternation_byte[
            nodes, alternation, second_position, prefixed, False, i
        ]()
        matched |= first_values.eq(first) & second_values.eq(second)
    return matched


@inline(.always)
def _alternation_three_position_mask[
    nodes: List[RegexNode],
    alternation: OrNode,
    first_position: Int,
    second_position: Int,
    third_position: Int,
    width: Int,
](
    first_values: SIMD[.uint8, width],
    second_values: SIMD[.uint8, width],
    third_values: SIMD[.uint8, width],
) -> SIMD[.bool, width]:
    var matched = SIMD[.bool, width](fill=False)
    comptime for i in range(alternation.count):
        comptime first = _alternation_byte[
            nodes, alternation, first_position, False, False, i
        ]()
        comptime second = _alternation_byte[
            nodes, alternation, second_position, False, False, i
        ]()
        comptime third = _alternation_byte[
            nodes, alternation, third_position, False, False, i
        ]()
        matched |= (
            first_values.eq(first)
            & second_values.eq(second)
            & third_values.eq(third)
        )
    return matched


@inline(.always)
def _literal_alternation_three_byte_mask[
    nodes: List[RegexNode], alternation: OrNode, width: Int
](
    first_values: SIMD[.uint8, width],
    second_values: SIMD[.uint8, width],
    third_values: SIMD[.uint8, width],
) -> SIMD[.bool, width]:
    """Filter larger literal sets using exact three-byte prefixes."""
    var matched = SIMD[.bool, width](fill=False)
    comptime for i in range(alternation.count):
        comptime literal = nodes[alternation.options[i]][LiteralNode]
        comptime first = literal.value.as_bytes()[0]
        comptime second = literal.value.as_bytes()[1]
        comptime third = literal.value.as_bytes()[2]
        matched |= (
            first_values.eq(first)
            & second_values.eq(second)
            & third_values.eq(third)
        )
    return matched


def _alternation_byte[
    nodes: List[RegexNode],
    alternation: OrNode,
    position: Int,
    prefixed: Bool,
    casefold: Bool,
    option: Int,
]() -> UInt8:
    comptime if prefixed:
        comptime literal_index = _sequence_prefix_literal_index[
            nodes, alternation.options[option]
        ]()
        comptime literal = nodes[literal_index][LiteralNode]
        return literal.value.as_bytes()[position]
    elif casefold:
        comptime sequence = nodes[alternation.options[option]][SequenceNode]
        comptime letter = nodes[sequence.items[position]][BracketClassNode]
        return UInt8(letter.lows[0] | 0x20)
    else:
        comptime literal = nodes[alternation.options[option]][LiteralNode]
        return literal.value.as_bytes()[position]


def _build_alternation_nibble_table[
    width: Int
](
    nodes: List[RegexNode],
    alternation: OrNode,
    position: Int,
    casefold: Bool,
    high: Bool,
) -> SIMD[.uint8, width]:
    var table = SIMD[.uint8, width]()
    for option in range(alternation.count):
        var byte: Int
        if casefold:
            ref sequence = nodes[alternation.options[option]][SequenceNode]
            ref letter = nodes[sequence.items[position]][BracketClassNode]
            byte = letter.lows[0] | 0x20
        else:
            ref literal = nodes[alternation.options[option]][LiteralNode]
            byte = Int(literal.value.as_bytes()[position])
        var nibble = (byte >> 4) if high else (byte & 0xF)
        for lane in range(nibble, width, 16):
            table[lane] |= UInt8(1 << option)
    return table


@inline(.always)
def _alternation_nibble_table[
    nodes: List[RegexNode],
    alternation: OrNode,
    position: Int,
    casefold: Bool,
    high: Bool,
    width: Int,
]() -> SIMD[.uint8, width]:
    return comptime (
        _build_alternation_nibble_table[width](
            nodes, alternation, position, casefold, high
        )
    )


@inline(.always)
def _avx512_nibble_lookup[
    width: Int
](table: SIMD[.uint8, width], values: SIMD[.uint8, width]) -> SIMD[
    .uint8, width
]:
    var indices = values & 0xF
    return llvm_intrinsic[
        "llvm.x86.avx512.pshuf.b.512",
        SIMD[.uint8, width],
        has_side_effect=False,
    ](table, indices)


@inline(.always)
def _literal_alternation_teddy_mask[
    nodes: List[RegexNode], alternation: OrNode, width: Int
](
    first_values: SIMD[.uint8, width],
    second_values: SIMD[.uint8, width],
    eighth_values: SIMD[.uint8, width],
) -> SIMD[.bool, width]:
    comptime first_literal = nodes[alternation.options[0]][LiteralNode]
    comptime common_first = first_literal.value.as_bytes()[0]
    var pattern_bits = _alternation_teddy_position_bits[
        nodes, alternation, 1, False, width
    ](second_values)
    pattern_bits &= _alternation_teddy_position_bits[
        nodes, alternation, 7, False, width
    ](eighth_values)
    return first_values.eq(common_first) & pattern_bits.ne(0)


@inline(.always)
def _alternation_teddy_position_bits[
    nodes: List[RegexNode],
    alternation: OrNode,
    position: Int,
    casefold: Bool,
    width: Int,
](values: SIMD[.uint8, width]) -> SIMD[.uint8, width]:
    var indexed = values
    comptime if casefold:
        indexed |= 0x20
    var low = _avx512_nibble_lookup[width](
        _alternation_nibble_table[
            nodes, alternation, position, casefold, False, width
        ](),
        indexed,
    )
    var high = _avx512_nibble_lookup[width](
        _alternation_nibble_table[
            nodes, alternation, position, casefold, True, width
        ](),
        indexed >> 4,
    )
    return low & high


@inline(.always)
def _alternation_teddy3_mask[
    nodes: List[RegexNode], alternation: OrNode, casefold: Bool, width: Int
](
    first_values: SIMD[.uint8, width],
    second_values: SIMD[.uint8, width],
    third_values: SIMD[.uint8, width],
) -> SIMD[.bool, width]:
    """Use three correlated nibble tables for up to eight literals."""
    var pattern_bits = _alternation_teddy_position_bits[
        nodes, alternation, 0, casefold, width
    ](first_values)
    pattern_bits &= _alternation_teddy_position_bits[
        nodes, alternation, 1, casefold, width
    ](second_values)
    pattern_bits &= _alternation_teddy_position_bits[
        nodes, alternation, 2, casefold, width
    ](third_values)
    return pattern_bits.ne(0)


@inline(.always)
def _literal_alternation_candidate_mask[
    nodes: List[RegexNode], alternation: OrNode, width: Int
](text: StringSpan, offset: Int, first_values: SIMD[.uint8, width]) -> SIMD[
    .bool, width
]:
    comptime first_literal = nodes[alternation.options[0]][LiteralNode]
    comptime first_byte = Int(first_literal.value.as_bytes()[0])
    comptime if (
        width == 64
        and 4 <= alternation.count <= 8
        and first_byte < 0x80
        and _all_literal_options[nodes, alternation, 3]()
        and CompilationTarget.is_x86()
        and CompilationTarget.has_avx512f()
    ):
        var second_values = text.unsafe_ptr().unsafe_load[
            width=width, alignment=1
        ](offset + 1)
        var third_values = text.unsafe_ptr().unsafe_load[
            width=width, alignment=1
        ](offset + 2)
        return _alternation_teddy3_mask[nodes, alternation, False, width](
            first_values, second_values, third_values
        )
    elif (
        alternation.count >= 4
        and first_byte >= 0x80
        and not _literal_alternation_same_first_byte[nodes, alternation]()
        and _all_literal_options[nodes, alternation, 8]()
    ):
        var second_values = text.unsafe_ptr().unsafe_load[
            width=width, alignment=1
        ](offset + 1)
        var eighth_values = text.unsafe_ptr().unsafe_load[
            width=width, alignment=1
        ](offset + 7)
        comptime if (
            width == 64
            and alternation.count <= 8
            and CompilationTarget.is_x86()
            and CompilationTarget.has_avx512f()
        ):
            var pattern_bits = _alternation_teddy_position_bits[
                nodes, alternation, 0, False, width
            ](first_values)
            pattern_bits &= _alternation_teddy_position_bits[
                nodes, alternation, 1, False, width
            ](second_values)
            pattern_bits &= _alternation_teddy_position_bits[
                nodes, alternation, 7, False, width
            ](eighth_values)
            return pattern_bits.ne(0)
        else:
            return _alternation_three_position_mask[
                nodes, alternation, 0, 1, 7, width
            ](first_values, second_values, eighth_values)
    elif (
        alternation.count >= 4
        and first_byte >= 0x80
        and _literal_alternation_same_first_byte[nodes, alternation]()
        and _all_literal_options[nodes, alternation, 8]()
    ):
        var second_values = text.unsafe_ptr().unsafe_load[
            width=width, alignment=1
        ](offset + 1)
        var eighth_values = text.unsafe_ptr().unsafe_load[
            width=width, alignment=1
        ](offset + 7)
        comptime if (
            width == 64
            and alternation.count <= 8
            and CompilationTarget.is_x86()
            and CompilationTarget.has_avx512f()
        ):
            return _literal_alternation_teddy_mask[nodes, alternation, width](
                first_values, second_values, eighth_values
            )
        comptime first = nodes[alternation.options[0]][
            LiteralNode
        ].value.as_bytes()[0]
        return first_values.eq(first) & _alternation_two_position_mask[
            nodes, alternation, 1, 7, False, width
        ](second_values, eighth_values)
    elif (
        alternation.count >= 4 and _all_literal_options[nodes, alternation, 3]()
    ):
        var second_values = text.unsafe_ptr().unsafe_load[
            width=width, alignment=1
        ](offset + 1)
        var third_values = text.unsafe_ptr().unsafe_load[
            width=width, alignment=1
        ](offset + 2)
        return _literal_alternation_three_byte_mask[nodes, alternation, width](
            first_values, second_values, third_values
        )
    elif _all_literal_options[nodes, alternation, 3]():
        var third_values = text.unsafe_ptr().unsafe_load[
            width=width, alignment=1
        ](offset + 2)
        return _alternation_two_position_mask[
            nodes, alternation, 0, 2, False, width
        ](first_values, third_values)
    elif _all_literal_options[nodes, alternation, 2]():
        var second_values = text.unsafe_ptr().unsafe_load[
            width=width, alignment=1
        ](offset + 1)
        return _alternation_two_position_mask[
            nodes, alternation, 0, 1, False, width
        ](first_values, second_values)
    else:
        return _literal_alternation_full_mask[nodes, alternation, width](
            text, offset, first_values
        )


@inline(.always)
def _literal_alternation_match_length_at[
    nodes: List[RegexNode], alternation: OrNode
](text: StringSpan, start: Int) -> Int:
    comptime for i in range(alternation.count):
        comptime literal = nodes[alternation.options[i]][LiteralNode]
        comptime literal_length = literal.value.byte_length()
        if start + literal_length > text.byte_length():
            continue
        comptime if literal_length >= 2:
            comptime second = literal.value.as_bytes()[1]
            if text.as_bytes()[start + 1] != second:
                continue
        if _match_literal[literal.value](text, start):
            return literal.value.byte_length()
    return 0


@inline(.always)
def _count_literal_alternation_find[
    nodes: List[RegexNode], alternation: OrNode, sum_spans: Bool
](text: StringSpan) -> Int:
    """Merge full-literal search streams when all first bytes collide."""
    var candidates = Array[Int, MAX_BRANCHES](uninitialized=True)
    comptime for i in range(alternation.count):
        comptime literal = nodes[alternation.options[i]][LiteralNode]
        candidates[i] = text.find(literal.value).or_else(-1)

    var total = 0
    while True:
        var earliest = -1
        comptime for i in range(alternation.count):
            if candidates[i] >= 0 and (
                earliest < 0 or candidates[i] < earliest
            ):
                earliest = candidates[i]
        if earliest < 0:
            break

        var match_length = 0
        comptime for i in range(alternation.count):
            comptime literal = nodes[alternation.options[i]][LiteralNode]
            if match_length == 0 and candidates[i] == earliest:
                match_length = literal.value.byte_length()
        total += _match_checksum[sum_spans](match_length)
        var next_start = earliest + match_length

        comptime for i in range(alternation.count):
            if candidates[i] >= 0 and candidates[i] < next_start:
                comptime literal = nodes[alternation.options[i]][LiteralNode]
                candidates[i] = text.find(literal.value, next_start).or_else(-1)
    return total


@inline(.always)
def _count_literal_alternation[
    nodes: List[RegexNode], alternation: OrNode, sum_spans: Bool
](text: StringSpan) -> Int:
    """Count literal alternatives using SIMD prefix candidate masks."""
    comptime first_literal = nodes[alternation.options[0]][LiteralNode]
    comptime first_byte = Int(first_literal.value.as_bytes()[0])
    comptime if (
        alternation.count >= 4
        and first_byte < 0x80
        and _literal_alternation_same_first_byte[nodes, alternation]()
    ):
        return _count_literal_alternation_find[nodes, alternation, sum_spans](
            text
        )
    var length = text.byte_length()
    var total = 0
    var next_start = 0
    var offset = 0
    var pointer = text.unsafe_ptr()
    comptime first_masks = _literal_alternation_first_masks[
        nodes, alternation
    ]()
    while offset + CLASS_SIMD_WIDTH <= length:
        if not _literal_alternation_block_fits[
            nodes, alternation, CLASS_SIMD_WIDTH
        ](length, offset):
            break
        var first_values = pointer.unsafe_load[
            width=CLASS_SIMD_WIDTH, alignment=1
        ](offset)
        var candidates = _literal_alternation_candidate_mask[
            nodes, alternation, CLASS_SIMD_WIDTH
        ](text, offset, first_values)
        var pending = pack_bits(candidates)
        while pending != 0:
            var lane = Int(count_trailing_zeros(pending))
            pending &= pending - 1
            var start = offset + lane
            if start >= next_start:
                var match_length = _literal_alternation_match_length_at[
                    nodes, alternation
                ](text, start)
                if match_length > 0:
                    total += _match_checksum[sum_spans](match_length)
                    next_start = start + match_length
        offset += CLASS_SIMD_WIDTH

    while offset < length:
        if offset >= next_start and _literal_alternation_first_accepts[
            first_masks
        ](Int(text.as_bytes()[offset])):
            var match_length = _literal_alternation_match_length_at[
                nodes, alternation
            ](text, offset)
            if match_length > 0:
                total += _match_checksum[sum_spans](match_length)
                next_start = offset + match_length
        offset += 1
    return total


@inline(.always)
def _search_literal_alternation[
    nodes: List[RegexNode], alternation: OrNode
](text: StringSpan) -> Bool:
    # Search once for the union of all first bytes. Full literal comparisons
    # are only evaluated in vector blocks that contain a candidate.
    var length = text.byte_length()
    var pointer = text.unsafe_ptr()
    var offset = 0
    comptime first_masks = _literal_alternation_first_masks[
        nodes, alternation
    ]()
    while offset + CLASS_SIMD_WIDTH <= length:
        var values = pointer.unsafe_load[width=CLASS_SIMD_WIDTH, alignment=1](
            offset
        )
        if _literal_alternation_block_fits[
            nodes, alternation, CLASS_SIMD_WIDTH
        ](length, offset):
            var first_value = values[0]
            if all(values.eq(first_value)):
                if _literal_alternation_uniform_block_matches[
                    nodes, alternation, CLASS_SIMD_WIDTH
                ](text, offset, first_value):
                    return True
                offset += CLASS_SIMD_WIDTH
                continue
        comptime if alternation.count >= 5:
            if _literal_alternation_block_fits[
                nodes, alternation, CLASS_SIMD_WIDTH
            ](length, offset):
                # Large alternations already have a correlated multi-byte
                # candidate filter for counting. Reuse it here so common
                # first bytes do not trigger full vector comparisons for
                # every branch in every block.
                var filtered = _literal_alternation_candidate_mask[
                    nodes, alternation, CLASS_SIMD_WIDTH
                ](text, offset, values)
                var pending = pack_bits(filtered)
                while pending != 0:
                    var lane = Int(count_trailing_zeros(pending))
                    pending &= pending - 1
                    if _literal_alternation_matches_at[nodes, alternation](
                        text, offset + lane
                    ):
                        return True
                offset += CLASS_SIMD_WIDTH
                continue
        var candidates = SIMD[.bool, CLASS_SIMD_WIDTH](fill=False)
        comptime for i in range(alternation.count):
            comptime literal = nodes[alternation.options[i]][LiteralNode]
            comptime first = literal.value.as_bytes()[0]
            candidates |= values.eq(first)
        if any(candidates):
            if _literal_alternation_block_fits[
                nodes, alternation, CLASS_SIMD_WIDTH
            ](length, offset):
                if _literal_alternation_block_matches[
                    nodes, alternation, CLASS_SIMD_WIDTH
                ](text, offset, values):
                    return True
                offset += CLASS_SIMD_WIDTH
            else:
                var end = offset + CLASS_SIMD_WIDTH
                while offset < end:
                    if _literal_alternation_matches_at[nodes, alternation](
                        text, offset
                    ):
                        return True
                    offset += 1
        else:
            offset += CLASS_SIMD_WIDTH

    while offset < length:
        if _literal_alternation_first_accepts[first_masks](
            Int(text.as_bytes()[offset])
        ) and _literal_alternation_matches_at[nodes, alternation](text, offset):
            return True
        offset += 1
    return False
