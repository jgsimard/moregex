"""Multi-pattern priority, IDs, spans, flag scope and empty iteration."""
from std.testing import TestSuite, assert_equal, assert_true, assert_false
from moregex import (
    RegexSet,
    count,
    count_span,
    count_spans,
    search,
    find,
    finditer,
    find_span,
)


def test_pattern_identity_and_priority() raises:
    comptime literals = RegexSet(["abcd", "b", "ab", "abcd"])
    var found = find[literals]("!abcd").unsafe_value()
    assert_equal(found.pattern_id(), 0)
    assert_equal(found.start(), 1)
    assert_equal(found.end(), 5)
    comptime prefix = RegexSet(["ab", "abcd"])
    assert_equal(find[prefix]("abcd").unsafe_value().end(), 2)
    comptime empty = RegexSet(["", "a"])
    assert_equal(find[empty]("a").unsafe_value().pattern_id(), 0)
    assert_equal(count[empty]("ab"), 3)
    comptime none = RegexSet([])
    assert_equal(count[none]("abc"), 0)
    assert_false(search[none]("abc"))


def test_general_set_and_flag_scope() raises:
    comptime regex = RegexSet(["(?i)ab+", "CD", "[0-9]+"])
    var found = find[regex]("!ABBB!CD!12!").unsafe_value()
    assert_equal(found.pattern_id(), 0)
    assert_equal(found.start(), 1)
    assert_equal(found.end(), 5)
    assert_equal(count[regex]("!ABBB!CD!12!"), 3)
    assert_equal(count_span[regex]("!ABBB!CD!12!"), 3)
    assert_equal(count_spans[regex]("!ABBB!CD!12!"), 8)
    assert_false(search[regex]("cd"))
    var matches = finditer[regex]("!ABBB!CD!12!")
    assert_equal(len(matches), 3)
    assert_equal(matches[1].pattern_id(), 1)
    assert_equal(matches[2].pattern_id(), 2)
    assert_equal(find_span[regex]("!ABBB!CD!12!", 5).unsafe_value().start(), 6)
    comptime greedy = RegexSet(["a+", "aa"])
    assert_equal(find[greedy]("aaa").unsafe_value().end(), 3)
    comptime lazy = RegexSet(["a+?", "aa"])
    assert_equal(find[lazy]("aaa").unsafe_value().end(), 1)
    comptime nullable = RegexSet(["a*", "b"])
    assert_equal(count[nullable]("ab"), 2)
    assert_equal(len(finditer[nullable]("ab")), 2)


def test_unicode_set_and_offsets() raises:
    comptime unicode = RegexSet(["\\b\\w+\\b", "😀"], unicode=True)
    var found = find[unicode]("!мир😀").unsafe_value()
    assert_equal(found.pattern_id(), 0)
    assert_equal(found.start(), 1)
    assert_equal(found.end(), 7)
    assert_equal(count[unicode]("!мир😀"), 2)
    assert_equal(count_spans[unicode]("!мир😀"), 10)
    comptime folded = RegexSet(
        ["ШЕРЛОК", "Σ"], unicode=True, case_insensitive=True
    )
    assert_true(search[folded]("шерлок"))
    assert_equal(find[folded]("!ς").unsafe_value().pattern_id(), 1)


def run_tests[_discovery: Bool = True]() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
