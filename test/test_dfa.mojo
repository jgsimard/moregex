"""Cached ordered transitions agree with the original Pike interpreter."""

from std.testing import TestSuite, assert_equal, assert_true, assert_false
from moregex import Regex, RegexSet, count, count_spans
from moregex._table import (
    _table_program,
    _table_count,
    _table_find,
    _TableWorkspace,
)
from moregex._dfa import _dfa_count, _count_cached, _DfaCache, _dfa_anchored_end
from moregex._set import _analyze_set, _set_build, _set_table


def check_dfa[pattern: String, unicode: Bool = False](text: String) raises:
    var program = _table_program[Regex(pattern, unicode=unicode)]()
    var count_result = _dfa_count[False](program, text)
    var span_result = _dfa_count[True](program, text)
    assert_true(Bool(count_result))
    assert_true(Bool(span_result))
    assert_equal(count_result.unsafe_value(), _table_count[0](program, text))
    assert_equal(span_result.unsafe_value(), _table_count[1](program, text))


def test_ordered_starts_greediness_and_empty_progress() raises:
    comptime patterns = [
        "a|ab",
        "ab|a",
        "a+",
        "a+?",
        "(?:ab|a)+",
        "(?:a|ab)+?",
        "a.*?z",
        "a.*z",
        "(?:ab|a)b",
        "(?:ab|a){1,3}",
        "a*",
        "a*?",
        "(?:a|)b?",
        "(?:a?)*b",
        "a{2,4}?",
        "a.*z|b",
        "abcdef|bc",
        "a*ab|b",
        "",
    ]
    comptime for pattern in patterns:
        for text in List[String](
            "",
            "a",
            "aaab",
            "ababa z aaaz",
            "ab no z abzzz",
            "a\nz",
            "bbaa",
            "abcXYbc",
            "a" * 65 + "z",
            __list_literal__=None,
        ):
            check_dfa[pattern](text)


def test_assertions_and_unicode_context() raises:
    comptime patterns = [
        "\\b\\w+\\b",
        "\\B\\w+\\B",
        "\\p{L}{1,3}",
        "\\D+",
        "\\W+",
        "(?m)^\\w+$",
        "\\s+$",
        "^a.*?z$",
        "\\b\\p{L}+\\b|\\d+",
        "\\w*|😀",
        "\\b|\\B",
        "(?m)^|$",
    ]
    comptime for pattern in patterns:
        for text in List[String](
            "",
            "a\n",
            "a\nz\n",
            "ab: abc\r\n",
            "αβ я猫😀_١!",
            "á‿‌猫١ 😀",
            "猫😀é猫\n9_é\n",
            "\t\u0085\u00A0a\n",
            __list_literal__=None,
        ):
            check_dfa[pattern, True](text)
            comptime if pattern.find("\\p{").or_else(-1) < 0:
                check_dfa[pattern, False](text)


def test_multiple_patterns_and_public_counting() raises:
    comptime patterns = RegexSet(["ab.*?z", "b+", "a", "\\d+"])
    comptime analysis = _analyze_set(patterns)
    var program = _set_table[_set_build(analysis)]()
    var text = "abbbz aa 123 ! abbz bbb " * 250
    var counted = _dfa_count[False](program, text)
    var spanned = _dfa_count[True](program, text)
    assert_true(Bool(counted))
    assert_true(Bool(spanned))
    assert_equal(counted.unsafe_value(), _table_count[0](program, text))
    assert_equal(spanned.unsafe_value(), _table_count[1](program, text))
    assert_equal(count[patterns](text), counted.unsafe_value())
    assert_equal(count_spans[patterns](text), spanned.unsafe_value())


def test_bounded_cache_falls_back_after_partial_results() raises:
    comptime regex = Regex("a{65}|ab|b")
    var program = _table_program[regex]()
    var text = "b" * 4100 + "a" * 65
    # Two states handle the initial b matches. The a prefix then needs a
    # third state: the caller must discard partial totals and run the NFA.
    assert_false(Bool(_dfa_count[False](program, text, 2, 64, 4096)))
    assert_false(Bool(_dfa_count[True](program, text, 2048, 1, 4096)))
    assert_false(Bool(_dfa_count[True](program, text, 2048, 16384, 1)))
    assert_equal(_count_cached[0, 2, 64, 4096](program, text), 4101)
    assert_equal(_count_cached[1, 2, 64, 4096](program, text), 4165)
    assert_equal(count[regex](text), 4101)
    assert_equal(count_spans[regex](text), 4165)


def check_anchored_cache[pattern: String, unicode: Bool = False]() raises:
    var program = _table_program[Regex(pattern, unicode=unicode)]()
    var cache = _DfaCache(program.state_count, 2048, 16384, 524288)
    var work = _TableWorkspace(program.state_count, 0)
    # Reuse across input positions and texts to expose missing context keys.
    for text in List[String](
        "",
        "a",
        "ababa z aaaz",
        "a\nz\n",
        "bbbaaab",
        "αβ я猫😀_١!",
        "á‿‌猫١ 😀",
        "\t\r\n",
        __list_literal__=None,
    ):
        for start in range(text.byte_length() + 2):
            var expected = _table_find[0](program, text, start, work, True)
            var actual = _dfa_anchored_end(program, text, start, cache)
            assert_true(Bool(actual))
            assert_equal(
                actual.unsafe_value(),
                expected.unsafe_value().span.end if expected else -1,
            )


def test_anchored_cache_priorities_and_unicode_context() raises:
    comptime patterns = [
        "a|ab",
        "ab|a",
        "a.*?z",
        "a.*z",
        "(?:ab|a){1,3}",
        "a*ab|b",
        "a*",
        "",
        "\\b\\w+\\b",
        "\\B\\w+\\B",
        "(?m)^\\w+$",
        "\\s+$",
        "^a.*?z$",
        "\\b\\p{L}+\\b|\\d+",
        "\\w*|😀",
        "\\b|\\B",
        "(?m)^|$",
    ]
    comptime for pattern in patterns:
        check_anchored_cache[pattern, True]()


def test_anchored_cache_exhaustion_returns_no_partial_match() raises:
    var program = _table_program[Regex("a{65}|ab|b")]()
    var states = _DfaCache(program.state_count, 1, 16384, 524288)
    var transitions = _DfaCache(program.state_count, 2048, 1, 524288)
    var data = _DfaCache(program.state_count, 2048, 16384, 1)
    var text = "a" * 65
    assert_false(Bool(_dfa_anchored_end(program, text, 0, states)))
    assert_false(Bool(_dfa_anchored_end(program, text, 0, transitions)))
    assert_false(Bool(_dfa_anchored_end(program, text, 0, data)))


def run_tests[_discovery: Bool = True]() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
