"""Unicode run counting agrees with the general ordered table matcher."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true
from moregex._simd import CLASS_SIMD_WIDTH
from moregex import Regex, count, count_span, count_spans
from moregex._execute import _count_impl, _count_planned
from moregex._large import _large_count
from moregex._unicode_runs import _unicode_run_plan
from moregex._unicode_predicates import _unicode_accepts
from moregex._unicode_properties import (
    _UNICODE_LETTER,
    _UNICODE_DIGIT,
    _UNICODE_SPACE,
    _UNICODE_WORD,
    _property_hex,
    _unicode_property_flags,
)


def check_property_lookup[
    intervals: StaticString, bit: Int, positive: Int, negative: Int
]() raises:
    # Walk the original intervals independently of the generated page index.
    # Decode endpoints only when crossing a range, keeping this exhaustive
    # check linear over the Unicode space.
    var offset = 0
    var low = _property_hex(intervals, 0)
    var high = _property_hex(intervals, 6)
    for scalar in range(0x110000):
        if scalar > high:
            offset += 12
            if offset < intervals.byte_length():
                low = _property_hex(intervals, offset)
                high = _property_hex(intervals, offset + 6)
            else:
                low = 0x110000
                high = 0x110000
        var expected = low <= scalar <= high
        assert_equal(_unicode_property_flags(scalar) & bit != 0, expected)
        assert_equal(_unicode_accepts(positive, scalar), expected)
        assert_equal(_unicode_accepts(negative, scalar), not expected)


def test_paged_properties_exhaustive() raises:
    check_property_lookup[_UNICODE_LETTER, 1, 16, 17]()
    check_property_lookup[_UNICODE_DIGIT, 2, 11, 14]()
    check_property_lookup[_UNICODE_SPACE, 4, 12, 15]()
    check_property_lookup[_UNICODE_WORD, 8, 10, 13]()
    assert_equal(_unicode_property_flags(-1), 0)
    assert_equal(_unicode_property_flags(0x110000), 0)
    assert_false(_unicode_accepts(13, -1))
    assert_true(_unicode_accepts(13, 0x110000))


def check_run[regex: Regex](text: StringSpan) raises:
    var expected = _large_count[regex, 0](text)
    var expected_bytes = _large_count[regex, 1](text)
    assert_equal(count_span[regex](text), expected)
    assert_equal(_count_impl[regex, True](text), expected_bytes)
    assert_equal(_count_planned[regex, False](text), expected)
    assert_equal(_count_planned[regex, True](text), expected_bytes)


def test_bounded_greedy_and_lazy_lengths() raises:
    comptime greedy = Regex("\\p{L}{8,13}", unicode=True)
    comptime lazy = Regex("\\p{L}{8,13}?", unicode=True)
    for size in range(46):
        var text = "я" * size
        var groups = size // 13 + Int(size % 13 >= 8)
        var matched = (size // 13) * 13 + (size % 13 if size % 13 >= 8 else 0)
        assert_equal(count[greedy](text), groups)
        assert_equal(count_spans[greedy](text), matched * 2)
        assert_equal(count[lazy](text), size // 8)
        assert_equal(count_spans[lazy](text), size // 8 * 16)
        check_run[greedy](text)
        check_run[lazy](text)


def test_unicode_properties_and_mixed_widths() raises:
    comptime patterns = [
        "\\p{L}{2,3}",
        "\\p{L}{2,3}?",
        "\\p{L}{2,}",
        "\\p{L}{2,}?",
        "\\w{2,5}",
        "\\W{2,}",
        "\\d{2,4}",
        "\\D{1,3}",
        "\\s+",
        "\\S{2,3}",
        "\\P{L}{2,5}",
    ]
    comptime for pattern in patterns:
        comptime regex = Regex(pattern, unicode=True)
        comptime planned = Bool(_unicode_run_plan(regex.nodes, regex.root))
        assert_true(planned)
        for text in List[String](
            "",
            "a",
            "abcde",
            "Яё猫𐐀aβé!aЯ猫𐐀",
            "á‿‌‍猫١_😀𝟙９१२٣",
            "\t\v\f\r\n\u0085\u00A0\u2003x",
            "a" * 401,
            __list_literal__=None,
        ):
            check_run[regex](text)


def test_unicode_word_boundaries_require_entire_runs() raises:
    comptime patterns = [
        "\\b\\w+\\b",
        "\\b\\w{3,}\\b",
        "\\b\\w{2,4}\\b",
        "\\b\\w{2,4}?\\b",
    ]
    comptime for pattern in patterns:
        comptime regex = Regex(pattern, unicode=True)
        for text in List[String](
            "",
            "a",
            "абвгд абвг абв аб",
            "😀я́‿‌‍猫١_𐐀!",
            "0123!abcde 𐐀猫аб\n",
            "́abć _ a‿b",
            __list_literal__=None,
        ):
            check_run[regex](text)
    comptime bounded = Regex("\\b\\w{2,4}?\\b", unicode=True)
    assert_equal(count[bounded]("abcde"), 0)
    assert_equal(count_spans[bounded]("я猫𐐀"), 9)


def test_borrowed_span_edges_and_planner_rejections() raises:
    comptime letters = Regex("\\p{L}{1,3}", unicode=True)
    comptime words = Regex("\\b\\w+\\b", unicode=True)
    var text = "я猫𐐀!á‿_"
    for start in range(text.byte_length() + 1):
        if (
            start < text.byte_length()
            and Int(text.as_bytes()[start]) & 0xC0 == 0x80
        ):
            continue
        for end in range(start, text.byte_length() + 1):
            if (
                end < text.byte_length()
                and Int(text.as_bytes()[end]) & 0xC0 == 0x80
            ):
                continue
            check_run[letters](text[byte=start:end])
            check_run[words](text[byte=start:end])
    comptime rejected = [
        "\\w*",
        "\\w{0,3}",
        "\\b\\d+\\b",
        "\\B\\w+\\B",
        "\\w+!",
        "[a-z]+",
    ]
    comptime for pattern in rejected:
        comptime regex = Regex(pattern, unicode=True)
        comptime planned = Bool(_unicode_run_plan(regex.nodes, regex.root))
        assert_false(planned)


def check_count_members[regex: Regex](text: StringSpan) raises:
    assert_equal(count_span[regex](text), _large_count[regex, 0](text))


def test_all_one_and_two_byte_scalars_in_native_blocks() raises:
    comptime patterns = [
        "\\w{2,5}",
        "\\W{2,5}",
        "\\d{2,5}",
        "\\D{2,5}",
        "\\s{2,5}",
        "\\S{2,5}",
        "\\p{L}{2,5}",
        "\\P{L}{2,5}",
    ]
    comptime for pattern in patterns:
        comptime regex = Regex(pattern, unicode=True)
        for scalar in range(2048):
            var text = chr(scalar) * (CLASS_SIMD_WIDTH + 5)
            check_count_members[regex](text)


def test_mixed_blocks_scalar_fallback_and_all_alignments() raises:
    comptime patterns = [
        "\\w{2,5}",
        "\\W{2,5}",
        "\\d{2,5}",
        "\\D{2,5}",
        "\\s{2,5}",
        "\\S{2,5}",
        "\\p{L}{8,13}",
        "\\p{L}{8,13}?",
        "\\p{L}{2,}",
        "\\p{L}{2,}?",
        "\\P{L}{2,5}",
    ]
    comptime for pattern in patterns:
        comptime regex = Regex(pattern, unicode=True)
        for padding in range(2 * CLASS_SIMD_WIDTH + 4):
            var text = "!" * padding + "Ая" * CLASS_SIMD_WIDTH
            text += "ab猫😀\u00A0β\u0482á\u0483\u0085\n"
            text += (
                "9" * CLASS_SIMD_WIDTH + "é" * 9 + "Я" * (CLASS_SIMD_WIDTH + 1)
            )
            check_count_members[regex](text)


def run_tests[_discovery: Bool = True]() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
