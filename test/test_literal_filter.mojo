"""Shared literal filtering must preserve the original ordered verifier."""

from std.testing import TestSuite, assert_equal, assert_true
from moregex import Regex, RegexSet
from moregex._set import _analyze_set, _set_build, _set_table, _SetAnalysis
from moregex._literal_filter_plan import (
    _LiteralFilterPlan,
    _append_literal_branches,
)
from moregex._literal_filter import (
    _count_filtered,
    _literal_filter_program,
    _scan_literal_filter,
)
from moregex._table import (
    _table_count,
    _table_find,
    _TableWorkspace,
)
from moregex._simd import CLASS_SIMD_WIDTH


def filter_plan(analysis: _SetAnalysis) -> _LiteralFilterPlan:
    var plan = _LiteralFilterPlan()
    for regex in analysis.regexes:
        _append_literal_branches(regex.nodes, regex.root, plan)
    return plan^


def check_filter[
    patterns: List[String], unicode: Bool = False, all_starts: Bool = True
](text: String) raises:
    comptime analysis = _analyze_set(RegexSet(patterns, unicode=unicode))
    comptime built = _set_build(analysis)
    comptime plan = filter_plan(analysis)
    var program = _set_table[built]()
    assert_equal(
        _count_filtered[0, plan, 1, 0](program, text),
        _table_count[0](program, text),
    )
    assert_equal(
        _count_filtered[1, plan, 1, 0](program, text),
        _table_count[1](program, text),
    )
    comptime if not plan.disabled and all_starts:
        var candidates = _scan_literal_filter(
            _literal_filter_program[plan](), text
        )
        var reference_work = _TableWorkspace(program.state_count, 0)
        var filtered_work = _TableWorkspace(program.state_count, 0)
        # Search from every byte offset, including within UTF-8 encodings.
        # No input slicing or start relocation is allowed in the verifier.
        for start in range(text.byte_length() + 1):
            var expected = _table_find[0](program, text, start, reference_work)
            var actual = _table_find[0, True](
                program,
                text,
                start,
                filtered_work,
                False,
                False,
                candidates.starts,
                candidates.present,
                candidates.fallback,
                candidates.has_fallback,
            )
            assert_equal(Bool(actual), Bool(expected))
            if expected:
                ref wanted = expected.unsafe_value()
                ref found = actual.unsafe_value()
                assert_equal(found.span.start, wanted.span.start)
                assert_equal(found.span.end, wanted.span.end)
                assert_equal(found.pattern, wanted.pattern)


def test_overlapping_outputs_and_case_folding() raises:
    comptime overlap: List[String] = ["foobar.{1,3}X", "bar[0-9]+", "foo[!]"]
    for text in List[String](
        "",
        "foobar7",
        "foo! foobarXX bar99",
        "foobar1 foobar2",
        __list_literal__=None,
    ):
        check_filter[overlap](text)
    comptime folded: List[String] = [
        "(?i)alpha[0-9]+",
        "EXACT:[a-z]+",
        "(?i)(?:foo|bar)_[a-z]{3}",
    ]
    check_filter[folded]("AlPhA12 exact:bad EXACT:good BAR_abc FOO_xyz")
    check_filter[folded]("ALPHA! exact:bad bar_x")


def test_bounded_prefixes_and_whole_input_assertions() raises:
    comptime prefixes: List[String] = [
        "[0-9]{1,4}secret[A-Z]+",
        "\\s{0,3}foo",
        "(?:x|YZ)?token",
        ".alpha",
    ]
    check_filter[prefixes]("12345secretABC  foo YZtoken 猫alpha")
    check_filter[prefixes, True]("  foo 猫alpha 12secretABC xtoken")
    comptime assertions: List[String] = [
        "(?m)^\\s{0,3}foo$",
        "\\bbar[0-9]+\\b",
        "(?:\\bfoo)+bar",
    ]
    check_filter[assertions]("foo\n  foo\nfoofoo xbar12 bar12!\nfoobar\n")
    comptime unicode: List[String] = [
        "\\p{L}{1,2}ключ:[0-9]+",
        "😀foo[0-9]",
        "猫.*end",
        "(?i)KEy-[0-9]+",
    ]
    check_filter[unicode, True]("я猫ключ:12 😀foo7 猫abcend KEy-99 kEy-1")


def test_unbounded_prefixes_unknown_and_nullable_branches() raises:
    comptime unbounded: List[String] = [
        "[0-9]+:AA[a-z]{2,5}",
        "https://[a-z]+\\.shopify\\.com",
        ".*OMEGA",
        "alpha[0-9]+",
    ]
    check_filter[unbounded]("12:AAabc OMEGA 77:AAxyz\nalpha123")
    check_filter[unbounded]("https://shop.shopify.com then alpha9")
    check_filter[unbounded]("unrelated text alpha1")
    comptime unknown: List[String] = ["alpha", "[a-z]+", ""]
    check_filter[unknown]("alpha other 123")
    check_filter[unknown]("")
    comptime weak: List[String] = ["[a-z]+:", "needle"]
    check_filter[weak]("abc: needle")


def single_pattern(value: String) -> List[String]:
    var result = List[String]()
    result.append(value)
    return result^


def many_patterns() -> List[String]:
    var result = List[String]()
    for i in range(70):
        result.append("token" + String(i) + "!")
    return result^


def oversized_plan() -> _LiteralFilterPlan:
    var regex = Regex("literal")
    var plan = _LiteralFilterPlan()
    for _ in range(257):
        _append_literal_branches(regex.nodes, regex.root, plan)
    return plan^


def test_masks_candidate_words_and_simd_tails() raises:
    check_filter[many_patterns()]("token0! token55! token56! token69!")
    for padding in range(2 * CLASS_SIMD_WIDTH + 3):
        var before = "!" * padding
        check_filter[single_pattern("[0-9]+:AA[a-z]{2,5}"), False, False](
            before + "12:AAabc"
        )
        check_filter[single_pattern("[0-9]{1,4}secret"), False, False](
            before + "12345secret"
        )
    comptime sparse: List[String] = ["[0-9]+:AA[a-z]{2,5}", "alpha[0-9]+"]
    check_filter[sparse, False, False]("x0 " * 1000 + "12:AAabc alpha7")
    comptime analysis = _analyze_set(RegexSet(many_patterns()))
    comptime plan = filter_plan(analysis)
    comptime disabled = plan.disabled
    assert_true(not disabled)
    comptime capped = oversized_plan().disabled
    assert_true(capped)


def run_tests[_discovery: Bool = True]() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
