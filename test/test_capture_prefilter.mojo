"""Required-literal rejection must preserve original capture semantics."""
from std.testing import TestSuite, assert_equal, assert_true, assert_false
from moregex import Regex, count_captures, grep_captures, grep, search_span
from moregex._required import (
    _required_literals,
    _RequiredNeedle,
    _contains_short_set,
    _short_literal_set,
    _contains_folded,
    _needle_score,
    _capture_candidate,
)
from moregex._nfa import _nfa_find_capture_participation
from moregex._large import _large_count
from moregex._simd import CLASS_SIMD_WIDTH

comptime AWS = Regex(
    "(('|\")((?:ASIA|AKIA|AROA|AIDA)([A-Z0-7]{16}))('|\").*?(\\n^.*?){0,4}(('|\")[a-zA-Z0-9+/]{40}('|\"))+|('|\")[a-zA-Z0-9+/]{40}('|\").*?(\\n^.*?){0,3}('|\")((?:ASIA|AKIA|AROA|AIDA)([A-Z0-7]{16}))('|\"))+"
)
comptime NOQA = Regex(
    "(\\s*)((?:# [Nn][Oo][Qq][Aa])(?::\\s?(([A-Z]+[0-9]+(?:[,\\s]+)?)+))?)"
)


def reference_captures[regex: Regex](text: StringSpan) -> Int:
    comptime guard not regex.uses_table else:
        return _large_count[regex, 2](text)
    var total = 0
    var offset = 0
    while offset <= text.byte_length():
        var next = _nfa_find_capture_participation[regex](text, offset)
        if not next:
            break
        var found = next.unsafe_value()
        total += 1
        var groups = found.groups
        while groups != 0:
            total += 1
            groups &= groups - 1
        offset = (
            found.span.end if found.span.end
            > found.span.start else found.span.end + 1
        )
    return total


def check_captures[regex: Regex](text: String) raises:
    var expected = reference_captures[regex](text)
    assert_equal(count_captures[regex](text), expected)
    if expected > 0:
        assert_true(_capture_candidate[regex](text))
    var lines_expected = 0
    var start = 0
    while start < text.byte_length():
        var newline = text.find("\n", start).or_else(text.byte_length())
        var end = newline
        if end > start and text.as_bytes()[end - 1] == 13:
            end -= 1
        lines_expected += reference_captures[regex](text[byte=start:end])
        start = newline + 1
    assert_equal(grep_captures[regex](text), lines_expected)


def test_original_patterns_choose_required_conditions() raises:
    comptime aws = _required_literals(AWS.nodes, AWS.root)
    comptime aws_count = len(aws)
    comptime aws_score = _needle_score(aws)
    assert_equal(aws_count, 4)
    assert_equal(aws_score, 4)
    assert_false(_capture_candidate[AWS]("ordinary source code"))
    assert_true(_capture_candidate[AWS]("prefix AKIA suffix"))
    comptime noqa = _required_literals(NOQA.nodes, NOQA.root)
    comptime noqa_count = len(noqa)
    comptime noqa_value = noqa[0].value
    comptime noqa_folded = noqa[0].folded
    assert_equal(noqa_count, 1)
    assert_equal(materialize[noqa_value](), "# noqa")
    assert_true(noqa_folded)
    assert_false(_capture_candidate[NOQA]("# not a suppression"))
    assert_true(_capture_candidate[NOQA]("  # nOqA: E123"))


def test_aws_both_orders_and_false_positives() raises:
    var key = "AKIA" + "A" * 16
    var secret = "b" * 40
    var forward = '  "' + key + '" "' + secret + '"'
    var reverse = '  "' + secret + '" "' + key + '"'
    # Both alternatives must really match; the filter cannot move the start
    # to the access-key location because the secret may precede it.
    assert_true(reference_captures[AWS](forward) > 0)
    assert_true(reference_captures[AWS](reverse) > 0)
    check_captures[AWS](forward)
    check_captures[AWS](reverse)
    check_captures[AWS]("unrelated\r\n" + forward + "\r\n" + reverse + "\n")
    check_captures[AWS]("AKIA but no complete key or secret")
    check_captures[AWS]('"' + key + '" only')
    check_captures[AWS]('"' + secret + '" only')
    check_captures[AWS]("ASIA AROA AIDA")


def test_noqa_captures_and_line_terminators() raises:
    for text in List[String](
        "",
        "source",
        "# nope",
        "# noqa",
        "  # NoQa: E123, F401",
        "x  # NOQA\r\n\t# noqa: E123\n",
        __list_literal__=None,
    ):
        check_captures[NOQA](text)
    assert_equal(grep_captures[NOQA]("  # noqa"), 3)
    assert_equal(grep_captures[NOQA]("\t# noqa: E123"), 5)


def test_optional_unknown_and_bounded_alternatives() raises:
    comptime optional = Regex("(never)?")
    comptime nullable = Regex("(never)|()")
    assert_true(_capture_candidate[optional](""))
    assert_true(_capture_candidate[nullable](""))
    comptime unknown = Regex("(needle)|([a-z]+)")
    check_captures[unknown]("other")
    comptime bounded = Regex("(aa|bb|cc|dd|ee|ff|gg|hh|ii)")
    assert_true(_capture_candidate[bounded]("ii"))
    check_captures[bounded]("ii hh aa")
    comptime mandatory = Regex("((foo){2})(bar)?")
    check_captures[mandatory]("foofoobar foofoo")
    check_captures[mandatory]("bar only")
    comptime large = Regex("(a)" * 33 + "(target)?")
    check_captures[large]("a" * 33)
    check_captures[large]("a" * 33 + "target")
    check_captures[large]("nothing relevant")


def test_folded_search_simd_tails_and_utf8() raises:
    comptime letters = Regex("(?i:(alpha))([0-9]+)?")
    comptime unicode = Regex("(?i:(alpha))雪")
    comptime long_literal = Regex("猫" * 11 + "(x)")
    for padding in range(2 * CLASS_SIMD_WIDTH + 3):
        var before = "!" * padding
        check_captures[letters](before + "aLpHa123")
        assert_false(_capture_candidate[letters](before + "aLohA123"))
        check_captures[letters](before + "alph")
        check_captures[unicode](before + "ALpHa雪")
        check_captures[unicode](before + "alpha雨")
    check_captures[long_literal]("猫" * 11 + "x")
    check_captures[long_literal]("猫" * 10 + "x")


def short_needles(values: List[String], folded: Bool) -> List[_RequiredNeedle]:
    var result = List[_RequiredNeedle]()
    for value in values:
        result.append(_RequiredNeedle(value, folded))
    return result^


def check_short_needles[values: List[String], folded: Bool = False]() raises:
    comptime needles = short_needles(values, folded)
    comptime eligible = _short_literal_set(needles)
    assert_true(eligible)
    var runtime_values = materialize[values]()
    for padding in range(2 * CLASS_SIMD_WIDTH + 3):
        for value in runtime_values:
            for text in List[String](
                "!" * padding + value,
                value + "!" * padding,
                "!" * padding + "AB cD AkIA",
                "猫" * padding,
                "",
                __list_literal__=None,
            ):
                var expected = False
                comptime for i in range(len(values)):
                    comptime if folded:
                        expected = expected or _contains_folded[values[i]](text)
                    else:
                        expected = (
                            expected
                            or text.find(materialize[values[i]]()).or_else(-1)
                            >= 0
                        )
                assert_equal(_contains_short_set[needles](text), expected)


def test_combined_short_literal_simd_tails_and_folding() raises:
    comptime aws: List[String] = ["AKIA", "ASIA", "AROA", "AIDA"]
    comptime pairs: List[String] = ["Ab", "cD"]
    comptime unicode: List[String] = ["猫", "犬"]
    comptime mixed: List[String] = ["éA", "éB"]
    comptime long: List[String] = ["abcdefgh", "12345678"]
    check_short_needles[aws]()
    check_short_needles[pairs]()
    check_short_needles[pairs, True]()
    check_short_needles[unicode]()
    check_short_needles[mixed, True]()
    check_short_needles[long]()


def check_candidate_lines[regex: Regex](text: String) raises:
    var expected = 0
    var captures = 0
    var start = 0
    while start < text.byte_length():
        var newline = text.find("\n", start).or_else(-1)
        var end = text.byte_length() if newline < 0 else newline
        if end > start and Int(text.as_bytes()[end - 1]) == 13:
            end -= 1
        var line = text[byte=start:end]
        expected += Int(search_span[regex](line))
        captures += reference_captures[regex](line)
        if newline < 0:
            break
        start = newline + 1
    assert_equal(grep[regex](text), expected)
    assert_equal(grep_captures[regex](text), captures)


def test_candidate_line_selection_boundaries_and_captures() raises:
    comptime patterns = [
        "(foo|bar)",
        "(?i:(foo|bar))",
        "(a\\nb)|(xyz)",
        "(^|[ ])(foo|bar)$",
        "(猫)|(犬)",
        "(# noqa)",
        "(?s:foo.*bar)",
    ]
    comptime for pattern in patterns:
        comptime regex = Regex(pattern)
        for padding in range(2 * CLASS_SIMD_WIDTH + 3):
            for text in List[String](
                "",
                "foo\r\nbar\n",
                "a\nb\nxyz",
                "foo\rbar",
                "\n\nxyz\r",
                "FOO BAR\n猫犬\n# noqa",
                "!" * padding + "foo\nbar",
                "foo\n" + "!" * padding + "bar",
                __list_literal__=None,
            ):
                check_candidate_lines[regex](text)


def run_tests[_discovery: Bool = True]() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
