"""Immutable literal tables preserve leftmost starts, rank and exact matches."""

from std.testing import TestSuite, assert_equal, assert_false
from moregex import RegexSet, count, count_spans
from moregex._trie import (
    _pack_trie_int,
    _trie_int,
    _trie_byte,
    _trie_program,
    _trie_find,
    _trie_full,
)
from moregex._table import _freeze


@fieldwise_init
struct _Expected(TrivialRegisterPassable):
    var start: Int
    var end: Int
    var tag: Int


def tags(patterns: List[String]) -> List[Int]:
    var result = List[Int]()
    for rank in range(len(patterns)):
        result.append(100 + rank * 3)
    return result^


def literal_reference[
    patterns: List[String]
](text: String, start: Int) -> Optional[_Expected]:
    var best = -1
    var end = -1
    var tag = -1
    comptime for rank in range(len(patterns)):
        comptime pattern = patterns[rank]
        var hit = text.find(pattern, start).or_else(-1)
        if hit >= 0 and (best < 0 or hit < best):
            best = hit
            end = hit + pattern.byte_length()
            tag = 100 + rank * 3
    if best < 0:
        return None
    return _Expected(best, end, tag)


def check_literals[patterns: List[String]](text: String) raises:
    var program = _trie_program[patterns, tags(patterns)]()
    for start in range(text.byte_length() + 1):
        if (
            start < text.byte_length()
            and Int(text.as_bytes()[start]) & 0xC0 == 0x80
        ):
            continue
        var expected = literal_reference[patterns](text, start)
        var actual = _trie_find(program, text, start)
        assert_equal(Bool(actual), Bool(expected))
        if expected:
            ref wanted = expected.unsafe_value()
            ref found = actual.unsafe_value()
            assert_equal(found.span.start, wanted.start)
            assert_equal(found.span.end, wanted.end)
            assert_equal(found.pattern, wanted.tag)
    assert_false(Bool(_trie_find(program, text, text.byte_length() + 1)))
    var full = False
    comptime for rank in range(len(patterns)):
        comptime pattern = patterns[rank]
        full = full or text == pattern
    assert_equal(_trie_full(program, text), full)


def priority_cases() -> List[List[String]]:
    var result = List[List[String]]()
    result.append(["abcd", "b", "ab", "abcd"])
    result.append(["ab", "abcd"])
    result.append(["he", "she", "his", "hers"])
    result.append(["abcd", "bc", "c", ""])
    result.append(["", "a", "abcd"])
    result.append(["a", ""])
    result.append(["abxxxxxxxxxxxxxxxx", "b", "abcd", "zabcd"])
    return result^


def test_priority_failure_outputs_and_empty_patterns() raises:
    comptime choices = priority_cases()
    comptime for patterns in choices:
        for text in List[String](
            "",
            "a",
            "ab",
            "!abcd ab",
            "ushers his hers",
            "abxxabxabcd",
            "bbababbb",
            "!bcd",
            "xabc",
            "zabcd",
            __list_literal__=None,
        ):
            check_literals[patterns](text)
    comptime repeated = RegexSet(["abcd", "b", "ab", "abcd"])
    assert_equal(count[repeated]("!abcd ab"), 2)
    assert_equal(count_spans[repeated]("!abcd ab"), 6)
    comptime empty = RegexSet(["", "a"])
    assert_equal(count[empty]("ab"), 3)


def branching_patterns() -> List[String]:
    var result = List[String]()
    for scalar in range(0x4E00, 0x4E40):
        result.append(chr(scalar) + "!")
    for byte in range(40, 104):
        result.append("ab" + chr(byte) + "!")
    result.append("猫")
    result.append("😀")
    return result^


def test_sparse_branching_and_utf8() raises:
    comptime patterns = branching_patterns()
    check_literals[patterns]("!丁! 丿! 一? 猫 😀 ab(! abg! ab~! abx!")
    check_literals[patterns]("cat? абв? 😀猫丁!ab[! ab[? repeated ab(!")
    check_literals[patterns]("丁!")
    check_literals[patterns]("x丁!")
    check_literals[patterns]("一?")


def packed_bytes() -> String:
    var result = String()
    for value in range(256):
        result += chr(value & 127)
        result += chr(value >> 7)
    return result


def test_packed_fields_and_unaligned_loads() raises:
    comptime values = [
        -1,
        0,
        1,
        126,
        127,
        128,
        16382,
        16383,
        16384,
        1 << 20,
        (1 << 28) - 2,
    ]
    comptime for value in values:
        comptime packed = "x" + _pack_trie_int(value)
        assert_equal(_trie_int(_freeze[packed](), 1), value)
    var bytes = _freeze[packed_bytes()]()
    for value in range(256):
        assert_equal(_trie_byte(bytes, value * 2), value)


def run_tests[_discovery: Bool = True]() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
