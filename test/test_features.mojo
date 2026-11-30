"""Rebar feature coverage: Unicode syntax, class algebra, flags and byte input."""
from std.testing import TestSuite, assert_equal, assert_true, assert_false
from moregex import (
    Regex,
    RegexSet,
    count,
    count_spans,
    matches,
    search,
    find,
    find_captures,
    count_captures,
    grep,
    grep_captures,
    count_bytes,
    count_spans_bytes,
    count_captures_bytes,
    search_bytes,
    matches_bytes,
    find_bytes,
    grep_bytes,
    grep_captures_bytes,
    find_captures_bytes,
    findall_bytes,
)
from moregex._parser import _Parser


def test_unicode_property_names_aliases_and_scripts() raises:
    assert_equal(count[Regex("\\pL", unicode=True)]("aδ猫!"), 3)
    assert_true(matches[Regex("\\p{lEtTeR}+", unicode=True)]("aδ猫"))
    assert_true(matches[Regex("\\p{gc=Letter}+", unicode=True)]("aδ猫"))
    assert_true(
        matches[Regex("\\p{General_Category:Lu}+", unicode=True)]("ΑБA")
    )
    assert_true(matches[Regex("\\p{Ll}+", unicode=True)]("αбa"))
    assert_true(matches[Regex("\\p{Greek}+", unicode=True)]("Ελληνικά"))
    assert_true(matches[Regex("\\p{Script=Cyrl}+", unicode=True)]("Русский"))
    assert_true(matches[Regex("\\p{scx=Grek}", unicode=True)]("͂"))
    assert_true(matches[Regex("\\p{Sm}", unicode=True)]("∑"))
    assert_true(matches[Regex("\\p{Math}", unicode=True)]("𝛃"))
    assert_true(matches[Regex("\\pZ+", unicode=True)](" \u00A0"))
    assert_true(matches[Regex("\\p{Any}", unicode=True)]("😀"))
    assert_true(matches[Regex("\\P{ASCII}+", unicode=True)]("猫😀"))
    assert_true(matches[Regex("\\p{gcb=CR}\\p{gcb=LF}", unicode=True)]("\r\n"))
    assert_true(
        matches[Regex("\\p{Grapheme_Cluster_Break=Extend}", unicode=True)]("́")
    )
    assert_true(matches[Regex("\\p{Extended_Pictographic}", unicode=True)]("😀"))
    assert_true(matches[Regex("\\p{gcb=Other}", unicode=True)]("a"))
    assert_false(search[Regex("\\p{Greek}", unicode=True)]("abcРусский"))


def test_nested_class_algebra_and_unicode_escapes() raises:
    assert_true(matches[Regex("[a-z&&[^aeiou]]+")]("rhythm"))
    assert_false(matches[Regex("[a-z--[aeiou]]+")]("hello"))
    assert_true(matches[Regex("[a-c~~b-d]")]("a"))
    assert_false(matches[Regex("[a-c~~b-d]")]("b"))
    assert_true(matches[Regex("[[:alpha:][:digit:]_]+")]("Alpha_123"))
    assert_false(matches[Regex("[[:^space:]]+")]("a b"))
    assert_true(matches[Regex("[[:^space:]----]")]("a"))
    assert_true(matches[Regex("(?i:[[:alpha:]--k])", unicode=True)]("Q"))
    assert_false(matches[Regex("(?i:[[:alpha:]--k])", unicode=True)]("K"))
    assert_true(matches[Regex("[\\w&&\\p{Cyrillic}]+", unicode=True)]("Привет"))
    assert_true(
        matches[Regex("[\\p{math}&&\\u{10000}-\\u{10FFFF}]", unicode=True)]("𝛃")
    )
    assert_true(matches[Regex("\\u{1F600}", unicode=True)]("😀"))
    assert_true(matches[Regex("\\x{03B4}", unicode=True)]("δ"))
    assert_false(search[Regex("[a&&b]")]("ab"))


def test_flags_named_captures_and_scope() raises:
    comptime named = Regex(
        "(?x) (?P<word> a b # comment\n c ) (?<digits> [0-9]+ )?"
    )
    var hit = find[named]("abc12").unsafe_value()
    assert_equal(hit.group("abc12", "word"), "abc")
    assert_equal(hit.group("abc12", "digits"), "12")
    assert_equal(hit.span("word"), (0, 3))
    var optional = find[named]("abc").unsafe_value()
    assert_equal(optional.start("digits"), -1)
    assert_false(Bool(optional.group_optional("abc", "digits")))
    assert_true(matches[Regex("(?x) a (?-x: b ) c")]("a b c"))
    assert_true(matches[Regex("(?i:a)(?-i:b)")]("Ab"))
    assert_false(matches[Regex("(?i:a)(?-i:b)")]("AB"))
    assert_true(matches[Regex("(?x)a\\#\\ b")]("a# b"))
    assert_true(matches[Regex("(?x)a\u00A0b")]("ab"))
    var unicode_name = find[Regex("(?P<λέξη>abc)")]("abc").unsafe_value()
    assert_equal(unicode_name.group("abc", "λέξη"), "abc")
    assert_equal(count[Regex("(?-u:[\\x80-\\xFF])", unicode=True)]("é"), 2)
    assert_equal(count[Regex("(?u:\\w+)(?-u:\\d+)")]("猫12"), 1)


def test_raw_bytes_validate_unicode_without_repairing_input() raises:
    var data: List[UInt8] = [0xFF, 0xC3, 0xA9, 0x80, 0xC3]
    assert_equal(count_bytes[Regex(".")](Span(data)), 5)
    assert_equal(count_bytes[Regex(".", unicode=True)](Span(data)), 1)
    assert_equal(count_spans_bytes[Regex("\\pL", unicode=True)](Span(data)), 2)
    assert_equal(count_bytes[Regex("\\xFF")](Span(data)), 1)
    assert_false(matches_bytes[Regex(".", unicode=True)](Span(data)))
    assert_true(search_bytes[Regex("\\xFF")](Span(data)))
    var captured = find_bytes[Regex("(?P<byte>\\xFF)")](
        Span(data)
    ).unsafe_value()
    assert_equal(
        captured.group_bytes(Span(data), "byte"), List[UInt8]([UInt8(255)])
    )
    var lines: List[UInt8] = [97, 0xFF, 13, 10, 0xFF, 10]
    assert_equal(grep_bytes[Regex("\\xFF")](Span(lines)), 2)
    assert_equal(grep_captures_bytes[Regex("(\\xFF)")](Span(lines)), 4)
    assert_equal(count_captures_bytes[Regex("(\\xFF)")](Span(lines)), 4)
    var overlong: List[UInt8] = [
        0xC0,
        0xAF,
        0xED,
        0xA0,
        0x80,
        0xF4,
        0x90,
        0x80,
        0x80,
    ]
    assert_equal(count_bytes[Regex(".", unicode=True)](Span(overlong)), 0)
    assert_equal(
        count_bytes[Regex("\\p{Any}", unicode=True)](Span(overlong)), 0
    )
    assert_equal(len(findall_bytes[Regex(".")](Span(data))), 5)
    assert_equal(len(findall_bytes[Regex(".", unicode=True)](Span(data))), 1)
    var raw_capture = (
        find_captures_bytes[RegexSet(["(?P<byte>\\xFF)"])](Span(data))
        .unsafe_value()
        .copy()
    )
    assert_equal(raw_capture.pattern_id(), 0)
    assert_equal(
        raw_capture.group_bytes(Span(data), "byte"), List[UInt8]([UInt8(255)])
    )


def test_multi_pattern_capture_identity_participation_and_names() raises:
    comptime patterns = RegexSet(["(?P<left>a+)(b)?", "(?P<left>c)(d)"])
    assert_equal(count_captures[patterns]("aaa cd"), 5)
    assert_equal(grep_captures[patterns]("aaa\r\ncd\n"), 5)
    assert_equal(grep[patterns]("aaa\r\nx\ncd\n"), 2)
    var first = find_captures[patterns]("aaa cd").unsafe_value().copy()
    assert_equal(first.pattern_id(), 0)
    assert_equal(first.group_count(), 2)
    assert_equal(first.group("aaa cd", "left"), "aaa")
    assert_equal(first.start(2), -1)
    var second = find_captures[patterns]("aaa cd", 3).unsafe_value().copy()
    assert_equal(second.pattern_id(), 1)
    assert_equal(second.group("aaa cd", "left"), "c")
    comptime earlier = RegexSet(["(ab)", "(a)(b)"])
    assert_equal(count_captures[earlier]("ab"), 2)
    assert_equal(count_captures[RegexSet([])]("ab"), 0)


def test_invalid_feature_syntax_is_rejected() raises:
    for pattern in List[String](
        "\\p{not_a_property}",
        "(?P<x>a)(?P<x>b)",
        "[z-a]",
        "\\u{D800}",
        "(?=a)",
        __list_literal__=None,
    ):
        var parser = _Parser(pattern, False, True)
        var rejected = False
        try:
            _ = parser.parse()
        except:
            rejected = True
        assert_true(rejected, pattern)


def run_tests[_discovery: Bool = True]() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
