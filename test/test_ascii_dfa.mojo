"""Compare prepared ASCII count execution with the ordered NFA."""
comptime TEST_FUNCTIONS = __functions_in_module()

from std.testing import assert_equal, assert_true, assert_false
from moregex import Regex, count_captures_bytes, grep_captures_bytes
from moregex._ascii_dfa import (
    _ascii_dfa,
    _ascii_dfa_count,
    _ascii_dfa_transition,
)
from moregex._table import _freeze, _table_program, _table_count


def test_packed_transitions() raises:
    comptime table = _freeze[
        String("\x00\x00\x7f\x00\x00\x01\x7f\x01\x7f\x03\x7f\x7f")
    ]()
    var values: List[Int] = [0, 127, 128, 255, 511, 16383]
    for offset, expected in enumerate(values):
        assert_equal(_ascii_dfa_transition(StringSpan(table), offset), expected)


@inline(.never)
def check[regex: Regex]() raises:
    var plan = _ascii_dfa[regex]()
    var available = Bool(plan)
    assert_true(available)
    if plan:
        var program = _table_program[regex]()
        for text in List[String](
            "",
            "a",
            "aaaa",
            "ababa",
            "bbaaaabb",
            "and True and False",
            "x:=1 + 2 * 3",
            "  ab a b  ",
            "foo bar and andy",
            "\t# NOQA: E123, F401",
            '"abc"',
            "a\x00b",
            __list_literal__=None,
        ):
            var actual = _ascii_dfa_count(plan.unsafe_value(), text)
            assert_true(Bool(actual))
            assert_equal(actual.unsafe_value(), _table_count[0](program, text))
        var seed = UInt64(8197)
        var alphabet = "ab =:+-and_09\t\r'\""
        for _ in range(300):
            var text = String()
            seed = seed * 6364136223846793005 + 1
            var length = Int((seed >> 32) % 100)
            for _ in range(length):
                seed = seed * 6364136223846793005 + 1
                text += chr(
                    Int(
                        alphabet.as_bytes()[
                            Int((seed >> 32) % UInt64(alphabet.byte_length()))
                        ]
                    )
                )
            assert_equal(
                _ascii_dfa_count(plan.unsafe_value(), text).unsafe_value(),
                _table_count[0](program, text),
            )
        assert_false(Bool(_ascii_dfa_count(plan.unsafe_value(), "é")))
        assert_false(Bool(_ascii_dfa_count(plan.unsafe_value(), "a\nb")))


def test_priority_greediness_and_assertions() raises:
    check[Regex("a|ab")]()
    check[Regex("ab|a")]()
    check[Regex("a+?")]()
    check[Regex("a+b|a")]()
    check[Regex("a(?:b|a)*b")]()
    check[Regex("^a+$")]()
    check[Regex("\\ba+\\b", unicode=True)]()
    check[Regex("\\Ba+\\B", unicode=True)]()
    check[Regex("(\\s*)\\b(?:and|True|False)\\b(\\s*)", unicode=True)]()
    check[Regex("[^,\\s](\\s*)(?:[-+*/|!<=>%&^]+|:=)(\\s*)", unicode=True)]()


def test_nullable_and_byte_fallback() raises:
    var nullable = _ascii_dfa[Regex("a*")]()
    var available = Bool(nullable)
    assert_false(available)
    var data: List[UInt8] = [97, 0xFF, 97, 32, 0xC3, 0xA9, 10]
    assert_equal(
        grep_captures_bytes[Regex("(a+)", unicode=True)](Span(data)), 4
    )
    assert_equal(
        count_captures_bytes[Regex("(.)", unicode=True)](Span(data)), 8
    )
    assert_equal(
        count_captures_bytes[Regex("(.+)", unicode=True)](Span(data)), 4
    )
    assert_equal(
        count_captures_bytes[Regex("((?s:.+))", unicode=True)](Span(data)), 4
    )
