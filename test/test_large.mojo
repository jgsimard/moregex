"""Large pattern execution, unbounded source arity and capture payloads."""
from std.testing import TestSuite, assert_equal, assert_true, assert_false
from moregex import (
    Regex,
    count,
    count_spans,
    count_captures,
    find,
    matches,
    search,
    grep_captures,
)
from moregex._capture_analysis import _all_captures_mandatory


def alternatives(size: Int) -> String:
    var pattern = String()
    for i in range(size):
        if i > 0:
            pattern += "|"
        pattern += "token" + String(i) + "!"
    return pattern


def check_captures[size: Int]() raises:
    comptime regex = Regex("(a)" * size)
    var text = "a" * size
    assert_true(_all_captures_mandatory[regex]())
    assert_equal(count_captures[regex](text), size + 1)
    assert_equal(grep_captures[regex](text + "\r\n" + text), 2 * (size + 1))
    var found = find[regex]("!" + text).unsafe_value()
    assert_equal(found.start(size), size)
    assert_equal(found.end(size), size + 1)
    assert_equal(found.group_count(), size)


def test_capture_word_boundaries() raises:
    check_captures[32]()
    check_captures[33]()
    check_captures[64]()
    check_captures[65]()
    check_captures[88]()
    comptime optional = Regex("(a)" * 64 + "(b)?" * 24)
    assert_false(_all_captures_mandatory[optional]())
    assert_equal(count_captures[optional]("a" * 64), 65)
    assert_equal(count_captures[optional]("a" * 64 + "b" * 24), 89)
    var found = find[optional]("a" * 64).unsafe_value()
    assert_equal(found.start(64), 63)
    assert_equal(found.start(65), -1)
    assert_equal(found.start(88), -1)


def test_large_alternation_and_sequence() raises:
    comptime regex = Regex(alternatives(2700))
    assert_equal(count[regex]("!token0!!token2699!!token64!"), 3)
    assert_equal(count_spans[regex]("token2699!"), 10)
    assert_true(search[regex]("token2048!"))
    assert_false(search[regex]("token9999!"))
    assert_true(matches[regex]("token2699!"))
    assert_false(matches[regex]("token2699! extra"))
    var found = find[regex]("!token2699!").unsafe_value()
    assert_equal(found.start(), 1)
    assert_equal(found.end(), 11)
    # A long source sequence must preserve capture numbering across chunks.
    comptime sequence = Regex("(?:[a])" * 100)
    assert_true(matches[sequence]("a" * 100))
    assert_equal(count[sequence]("a" * 200), 2)


def capture_alternatives(size: Int, varying: Bool = False) -> String:
    var pattern = String()
    for i in range(size):
        if i > 0:
            pattern += "|"
        var token = "token" + String(i) + "!"
        pattern += "((" + token + "))" if varying and i == size - 1 else (
            "(" + token + ")"
        )
    return pattern


def test_large_capture_counts_with_equal_and_varying_branches() raises:
    comptime equal = Regex(capture_alternatives(40))
    comptime varying = Regex(capture_alternatives(40, True))
    var text = "token0! token39! token12! missing token39!"
    assert_equal(count_captures[equal](text), 8)
    assert_equal(count_captures[varying](text), 10)
    assert_equal(grep_captures[equal](text + "\n" + text), 16)
    assert_equal(grep_captures[varying](text + "\n" + text), 20)


def test_large_repeat_priority_and_flags() raises:
    comptime bounded = Regex("(a|aa){257}suffix")
    assert_true(matches[bounded]("a" * 257 + "suffix"))
    assert_equal(count[bounded]("!" + "a" * 257 + "suffix"), 1)
    comptime optional = Regex("ya29\\.[A-Za-z0-9]{20,1024}!")
    assert_equal(count[optional]("ya29." + "a" * 1024 + "!"), 1)
    comptime scoped = Regex("(?:(?i)abc)|DEF")
    assert_true(matches[scoped]("ABC"))
    assert_true(matches[scoped]("DEF"))
    assert_false(matches[scoped]("def"))
    comptime captures = Regex("((?i)abc)DEF")
    assert_true(matches[captures]("ABCDEF"))
    assert_false(matches[captures]("ABCdef"))
    comptime whitespace = Regex("[\\t\\v\\f ]+")
    assert_true(matches[whitespace]("\t\x0B\x0C "))
    comptime shorthand = Regex("\\s+")
    assert_true(matches[shorthand]("\t\n\x0B\x0C\r "))


def run_tests[_discovery: Bool = True]() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
