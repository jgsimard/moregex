"""Bounded byte prefixes preserve ordering, assertions and variable UTF-8 folds."""

from std.testing import TestSuite, assert_equal, assert_true, assert_false
from moregex import Regex, count, count_spans, count_span, count_spans_span
from moregex._finite_prefix import _finite_prefix_plan, _count_finite_prefix
from moregex._table import _table_from, _table_count
from moregex._simd import CLASS_SIMD_WIDTH


def check_prefix[regex: Regex](text: StringSpan) raises:
    comptime possible = _finite_prefix_plan(regex)
    comptime selected = Bool(possible)
    assert_true(selected)
    comptime plan = possible.unsafe_value()
    var program = _table_from[plan.built]()
    var expected = _table_count[0](program, text)
    var expected_bytes = _table_count[1](program, text)
    assert_equal(count_span[regex](text), expected)
    assert_equal(count_spans_span[regex](text), expected_bytes)
    # Exhaust each arena and check that fallback restarts the current search.
    assert_equal(_count_finite_prefix[plan, False, 1](text), expected)
    assert_equal(
        _count_finite_prefix[plan, True, 2048, 1](text), expected_bytes
    )
    assert_equal(
        _count_finite_prefix[plan, False, 2048, 16384, 1](text), expected
    )


def test_variable_length_folds_and_simd_boundaries() raises:
    comptime regex = Regex("Джон|Остов", case_insensitive=True, unicode=True)
    var rare = "\u1C81жон \u1C82\u1C83\u1C84\u1C82в \u1C82\u1C83\u1C85\u1C82В"
    assert_equal(count[regex](rare), 3)
    for padding in range(2 * CLASS_SIMD_WIDTH + 4):
        var text = "!" * padding + "ДЖОН остов " + rare + "?"
        check_prefix[regex](text)
    for text in List[String](
        "", "Д", "Джо", "Джон", "ОСТОВ", "джон!джон", __list_literal__=None
    ):
        check_prefix[regex](text)


def test_priorities_greediness_captures_and_full_input_assertions() raises:
    comptime patterns = [
        "(?i:абвг)|(?i:абвгд)",
        "(?i:абвгд)|(?i:абвг)",
        "(?i:абв){2,4}?|(?i:абвг)",
        "(?i:абв){2,4}|(?i:абвг)",
        "(?i:\\bабвг\\b)|(?i:^дежз$)",
        "(?i:абвг).{1,2}|(?i:дежз)",
        "(?i:аб)\\p{L}{2,3}|(?i:дежз)",
        "(?i:аб)\\P{L}{2,3}|(?i:дежз)",
        "(?i:абвг)|EXACT",
        "(?i:(абвг)|(дежз))",
    ]
    comptime for pattern in patterns:
        comptime regex = Regex(pattern, unicode=True)
        for text in List[String](
            "абвгд абвга абвабвабвабв ДЕЖЗ",
            "дежз",
            "xабвгx абвг",
            "абвг😀! дежз\nАБВГ\r\n",
            "EXACT exact АБВГ",
            "абя猫 АБab аб١я аб😀! дежз",
            __list_literal__=None,
        ):
            check_prefix[regex](text)
    comptime ascii_word = Regex("аб\\w{2,4}|дежз")
    check_prefix[ascii_word]("абab аб99 абя猫 дежз")


def test_planner_rejects_unbounded_nullable_literal_and_ascii_shapes() raises:
    comptime patterns = [
        "абвг|дежз",
        "(?i)abcd|efgh",
        "(?i)аб.*|cdef",
        "(?i)аб|x",
        "(?i)абвг|",
    ]
    comptime for pattern in patterns:
        comptime selected = Bool(
            _finite_prefix_plan(Regex(pattern, unicode=True))
        )
        assert_false(selected)


def run_tests[_discovery: Bool = True]() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
