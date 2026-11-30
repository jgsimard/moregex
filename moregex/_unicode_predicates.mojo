"""Unicode scalar decoding, required properties and word assertions."""
from ._unicode_properties import (
    _UNICODE_FLAG_WORD,
    _UNICODE_FLAG_DIGIT,
    _UNICODE_FLAG_SPACE,
    _UNICODE_FLAG_LETTER,
    _unicode_property_flags,
)
from ._unicode_property_names import _named_property_contains

comptime CHAR_UNICODE_WORD = 10
comptime CHAR_UNICODE_DIGIT = 11
comptime CHAR_UNICODE_SPACE = 12
comptime CHAR_UNICODE_NON_WORD = 13
comptime CHAR_UNICODE_NON_DIGIT = 14
comptime CHAR_UNICODE_NON_SPACE = 15
comptime CHAR_UNICODE_LETTER = 16
comptime CHAR_UNICODE_NON_LETTER = 17
comptime ASSERT_UNICODE_BOUNDARY = 6
comptime ASSERT_UNICODE_NON_BOUNDARY = 7


@inline(.always)
def _scalar_at(text: StringSpan, position: Int) -> Int:
    if position < 0 or position >= text.byte_length():
        return -1
    var bytes = text.as_bytes()
    var first = Int(bytes[position])
    if first < 128:
        return first
    var width = 2 if first < 0xE0 else (3 if first < 0xF0 else 4)
    if first < 0xC2 or first > 0xF4 or position + width > len(bytes):
        return -1
    var scalar = first & (0x7F >> width)
    for i in range(1, width):
        var next = Int(bytes[position + i])
        if next & 0xC0 != 0x80:
            return -1
        scalar = (scalar << 6) | (next & 63)
    if scalar > 0x10FFFF or 0xD800 <= scalar <= 0xDFFF:
        return -1
    if scalar < (0x80 if width == 2 else (0x800 if width == 3 else 0x10000)):
        return -1
    return scalar


@inline(.always)
def _unicode_accepts(kind: Int, scalar: Int) -> Bool:
    if scalar < 0:
        return False
    if kind == 5 or kind == 6:
        return kind == 6 or scalar != 10
    if kind >= 18:
        var member = _named_property_contains((kind - 18) // 2, scalar)
        return not member if (kind - 18) & 1 else member
    if scalar < 128:
        var letter = 65 <= scalar <= 90 or 97 <= scalar <= 122
        var digit = 48 <= scalar <= 57
        var word = letter or digit or scalar == 95
        var space = scalar == 32 or 9 <= scalar <= 13
        if kind == CHAR_UNICODE_WORD:
            return word
        if kind == CHAR_UNICODE_NON_WORD:
            return not word
        if kind == CHAR_UNICODE_DIGIT:
            return digit
        if kind == CHAR_UNICODE_NON_DIGIT:
            return not digit
        if kind == CHAR_UNICODE_SPACE:
            return space
        if kind == CHAR_UNICODE_NON_SPACE:
            return not space
        return letter if kind == CHAR_UNICODE_LETTER else not letter
    var flags = _unicode_property_flags(scalar)
    if kind == CHAR_UNICODE_WORD or kind == CHAR_UNICODE_NON_WORD:
        var member = flags & _UNICODE_FLAG_WORD != 0
        return member if kind == CHAR_UNICODE_WORD else not member
    if kind == CHAR_UNICODE_DIGIT or kind == CHAR_UNICODE_NON_DIGIT:
        var member = flags & _UNICODE_FLAG_DIGIT != 0
        return member if kind == CHAR_UNICODE_DIGIT else not member
    if kind == CHAR_UNICODE_SPACE or kind == CHAR_UNICODE_NON_SPACE:
        var member = flags & _UNICODE_FLAG_SPACE != 0
        return member if kind == CHAR_UNICODE_SPACE else not member
    var member = flags & _UNICODE_FLAG_LETTER != 0
    return member if kind == CHAR_UNICODE_LETTER else not member


def _unicode_boundary(text: StringSpan, position: Int, negated: Bool) -> Bool:
    if position < 0 or position > text.byte_length():
        return False
    if (
        position < text.byte_length()
        and Int(text.as_bytes()[position]) & 0xC0 == 0x80
    ):
        return False
    var before = position - 1
    while before >= 0 and Int(text.as_bytes()[before]) & 0xC0 == 0x80:
        before -= 1
    var left = _unicode_accepts(CHAR_UNICODE_WORD, _scalar_at(text, before))
    var right = _unicode_accepts(CHAR_UNICODE_WORD, _scalar_at(text, position))
    return (left == right) if negated else (left != right)
