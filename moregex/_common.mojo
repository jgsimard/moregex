"""Shared regex execution primitives and SIMD constants."""

from ._ast import (
    ASSERT_INPUT_END,
    ASSERT_INPUT_START,
    ASSERT_LINE_END,
    ASSERT_LINE_START,
    ASSERT_WORD_BOUNDARY,
    CHAR_ASCII_DIGIT,
    CHAR_ASCII_NON_DIGIT,
    CHAR_ASCII_NON_WHITESPACE,
    CHAR_ASCII_NON_WORD,
    CHAR_ASCII_WHITESPACE,
    CHAR_ASCII_WORD,
    CHAR_BYTE_DOT,
    CHAR_BYTE_DOTALL,
    CHAR_UNICODE_DOT,
    CHAR_UNICODE_DOTALL,
    BracketClassNode,
)
from ._unicode_predicates import _unicode_boundary, _unicode_accepts, _scalar_at
from std.memory import MaybeUninit
from std.sys import size_of, Endian
from std.bit import byte_swap
from std.utils._nicheable import UnsafeSingleNicheable

from ._simd import (
    CLASS_SIMD_WIDTH,
    CLASS_TAIL_SIMD_WIDTH,
)


@inline(.always)
def _bracket_accepts[node: BracketClassNode](value: Int) -> Bool:
    comptime for item in range(node.count):
        if node.lows[item] <= value <= node.highs[item]:
            return not node.negated
    return node.negated


struct _MatchResult(Copyable, UnsafeSingleNicheable):
    """The consumed length of a successful match.

    Zero is reserved as the invalid niche, so the stored value is one greater
    than the consumed length. This preserves zero-width matches while making
    `Optional[_MatchResult]` exactly one machine word.
    """

    var _encoded_length: Int

    @inline(.always)
    def __init__(out self, consumed: Int):
        comptime assert size_of[Optional[Self]]() == size_of[Int]()
        self._encoded_length = consumed + 1

    @inline(.always)
    def consumed(self) -> Int:
        return self._encoded_length - 1

    @staticmethod
    @inline(.always)
    def write_niche(memory: MutPointer[MaybeUninit[Self], _]):
        memory.unsafe_bitcast[Int]().unsafe_store(0)

    @staticmethod
    @inline(.always)
    def isa_niche(memory: ImmPointer[MaybeUninit[Self], _]) -> Bool:
        return memory.unsafe_bitcast[Int]()[] == 0


def _literal_word(value: String, start: Int, size: Int) -> UInt64:
    var word = UInt64(0)
    for i in range(size):
        word |= UInt64(value.as_bytes()[start + i]) << UInt64(8 * i)
    return word


@inline(.always)
def _literal_chunk_equal[
    size: Int, expected: UInt64
](text: StringSpan, offset: Int) -> Bool:
    comptime if size == 8:
        var word = (
            text.unsafe_ptr()
            .unsafe_offset(offset)
            .unsafe_bitcast[UInt64]()
            .unsafe_load[alignment=1]()
        )
        comptime if Endian.native() == .big:
            word = byte_swap(word)
        return word == expected
    elif size == 4:
        var word = (
            text.unsafe_ptr()
            .unsafe_offset(offset)
            .unsafe_bitcast[UInt32]()
            .unsafe_load[alignment=1]()
        )
        comptime if Endian.native() == .big:
            word = byte_swap(word)
        return word == UInt32(expected)
    elif size == 2:
        var word = (
            text.unsafe_ptr()
            .unsafe_offset(offset)
            .unsafe_bitcast[UInt16]()
            .unsafe_load[alignment=1]()
        )
        comptime if Endian.native() == .big:
            word = byte_swap(word)
        return word == UInt16(expected)
    else:
        return text.as_bytes()[offset] == UInt8(expected)


@inline(.always)
def _match_literal[
    value: String
](text: StringSpan, start: Int) -> Optional[_MatchResult]:
    if start + value.byte_length() > text.byte_length():
        return None
    comptime length = value.byte_length()
    comptime for offset in range(0, length - length % 8, 8):
        comptime expected = _literal_word(value, offset, 8)
        if not _literal_chunk_equal[8, expected](text, start + offset):
            return None
    comptime base = length - length % 8
    comptime if length % 8 >= 4:
        comptime expected = _literal_word(value, base, 4)
        if not _literal_chunk_equal[4, expected](text, start + base):
            return None
    comptime offset2 = base + (4 if length % 8 >= 4 else 0)
    comptime if length % 4 >= 2:
        comptime expected = _literal_word(value, offset2, 2)
        if not _literal_chunk_equal[2, expected](text, start + offset2):
            return None
    comptime if length % 2:
        if text.as_bytes()[start + length - 1] != value.as_bytes()[length - 1]:
            return None
    return _MatchResult(length)


@inline(.always)
def _is_ascii_digit(value: Int) -> Bool:
    return ord("0") <= value <= ord("9")


@inline(.always)
def _is_ascii_word(value: Int) -> Bool:
    var folded = value | 0x20
    return (
        (ord("a") <= folded <= ord("z"))
        or _is_ascii_digit(value)
        or value == ord("_")
    )


@inline(.always)
def _zero_width_matches(kind: Int, text: StringSpan, position: Int) -> Bool:
    """Evaluate a standard zero-width assertion at an input position."""
    if kind == 6 or kind == 7:
        return _unicode_boundary(text, position, kind == 7)
    if kind == ASSERT_INPUT_START:
        return position == 0
    if kind == ASSERT_INPUT_END:
        return position == text.byte_length() or (
            position + 1 == text.byte_length()
            and Int(text.as_bytes()[position]) == ord("\n")
        )
    if kind == ASSERT_LINE_START:
        return position == 0 or Int(text.as_bytes()[position - 1]) == ord("\n")
    if kind == ASSERT_LINE_END:
        return position == text.byte_length() or Int(
            text.as_bytes()[position]
        ) == ord("\n")
    var left_is_word = position > 0 and _is_ascii_word(
        Int(text.as_bytes()[position - 1])
    )
    var right_is_word = position < text.byte_length() and _is_ascii_word(
        Int(text.as_bytes()[position])
    )
    var boundary = left_is_word != right_is_word
    return boundary if kind == ASSERT_WORD_BOUNDARY else not boundary


@inline(.always)
def _runtime_class_accepts(kind: Int, value: Int) -> Bool:
    """Evaluate a byte-oriented character class selected at runtime."""
    if kind == CHAR_BYTE_DOT:
        return value != ord("\n")
    if kind == CHAR_ASCII_WORD:
        return _is_ascii_word(value)
    if kind == CHAR_ASCII_DIGIT:
        return _is_ascii_digit(value)
    if kind == CHAR_ASCII_WHITESPACE:
        return value == 32 or 9 <= value <= 13
    if kind == CHAR_ASCII_NON_WORD:
        return not _is_ascii_word(value)
    if kind == CHAR_ASCII_NON_DIGIT:
        return not _is_ascii_digit(value)
    if kind == CHAR_ASCII_NON_WHITESPACE:
        return not (value == 32 or 9 <= value <= 13)
    return kind == CHAR_BYTE_DOTALL


@inline(.always)
def _accepts_class[kind: Int](value: Int) -> Bool:
    """Evaluate a compile-time-selected byte-oriented character class."""
    comptime if kind >= 10:
        return True
    comptime if kind == CHAR_UNICODE_DOT or kind == CHAR_UNICODE_DOTALL:
        # Unicode classes validate code-point boundaries in `_match_class`;
        # byte-level filtering must conservatively keep every candidate.
        return True
    return _runtime_class_accepts(kind, value)


@inline(.always)
def _utf8_codepoint_width(text: StringSpan, start: Int) -> Int:
    """Return the UTF-8 code-point width at a leading byte, or zero."""
    var scalar = _scalar_at(text, start)
    if scalar < 0:
        return 0
    return 1 if scalar < 128 else (
        2 if scalar < 0x800 else (3 if scalar < 0x10000 else 4)
    )


@inline(.always)
def _match_class[
    kind: Int
](text: StringSpan, start: Int) -> Optional[_MatchResult]:
    if start >= text.byte_length():
        return None
    comptime if kind >= 10:
        if _unicode_accepts(kind, _scalar_at(text, start)):
            return _MatchResult(_utf8_codepoint_width(text, start))
        return None
    comptime if kind == CHAR_UNICODE_DOT or kind == CHAR_UNICODE_DOTALL:
        var width = _utf8_codepoint_width(text, start)
        if width == 0:
            return None
        comptime if kind == CHAR_UNICODE_DOT:
            if Int(text.as_bytes()[start]) == ord("\n"):
                return None
        return _MatchResult(width)
    if _accepts_class[kind](Int(text.as_bytes()[start])):
        return _MatchResult(1)
    return None


@inline(.always)
def _byte_range_mask[
    low: Int, high: Int, width: Int
](values: SIMD[.uint8, width]) -> SIMD[.bool, width]:
    return values.ge(UInt8(low)) & values.le(UInt8(high))


@inline(.always)
def _class_mask[
    kind: Int, width: Int
](values: SIMD[.uint8, width]) -> SIMD[.bool, width]:
    comptime if kind == CHAR_BYTE_DOT:
        return values.eq(UInt8(ord("\n"))) ^ SIMD[.bool, width](fill=True)
    elif kind == CHAR_ASCII_WORD:
        var folded = values | 0x20
        var letter = _byte_range_mask[ord("a"), ord("z"), width](folded)
        var digit = _byte_range_mask[ord("0"), ord("9"), width](values)
        return letter | digit | values.eq(UInt8(ord("_")))
    elif kind == CHAR_ASCII_DIGIT:
        return _byte_range_mask[ord("0"), ord("9"), width](values)
    elif kind == CHAR_ASCII_WHITESPACE:
        return (
            values.eq(UInt8(32))
            | values.eq(UInt8(9))
            | _byte_range_mask[10, 13, width](values)
        )
    elif kind == CHAR_ASCII_NON_WORD:
        return _class_mask[CHAR_ASCII_WORD, width](values) ^ SIMD[.bool, width](
            fill=True
        )
    elif kind == CHAR_ASCII_NON_DIGIT:
        return _class_mask[CHAR_ASCII_DIGIT, width](values) ^ SIMD[
            .bool, width
        ](fill=True)
    elif kind == CHAR_ASCII_NON_WHITESPACE:
        return _class_mask[CHAR_ASCII_WHITESPACE, width](values) ^ SIMD[
            .bool, width
        ](fill=True)
    else:
        return SIMD[.bool, width](fill=True)


@inline(.always)
def _matches_class_run[kind: Int](text: StringSpan) -> Bool:
    var length = text.byte_length()
    if length == 0:
        return False
    var pointer = text.unsafe_ptr()
    var offset = 0
    comptime widths = [CLASS_SIMD_WIDTH, CLASS_TAIL_SIMD_WIDTH]
    comptime for width in widths:
        while offset + width <= length:
            # The loop guard proves the unaligned vector load is in bounds.
            var values = pointer.unsafe_load[width=width, alignment=1](offset)
            if not all(_class_mask[kind, width](values)):
                return False
            offset += width

    var bytes = text.as_bytes()
    while offset < length:
        if not _accepts_class[kind](Int(bytes[offset])):
            return False
        offset += 1
    return True


@inline(.always)
def _match_checksum[sum_spans: Bool](consumed: Int) -> Int:
    comptime if sum_spans:
        return consumed
    return 1
