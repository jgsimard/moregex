"""Immutable literal tables preserve leftmost starts, rank and exact matches."""

comptime TEST_FUNCTIONS = __functions_in_module()

from std.testing import assert_equal, assert_false
from moregex import RegexSet, count, count_spans
from moregex._syntax import _plain_alternatives, _plain_alternation_info
from moregex._trie import (
    _pack_trie_int,
    _packed_trie_char,
    _trie_tags,
    _write_trie_int,
    _trie_int,
    _trie_byte,
    _trie_program,
    _trie_find,
    _trie_prepared_find,
    _trie_full,
    _run_profile,
    _trie_count,
    _trie_prepared_count,
    _trie_key,
    _trie_key_values,
    _build_trie,
)
from moregex._table import _freeze
from moregex._simd import CLASS_SIMD_WIDTH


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


@inline(.never)
def literal_reference(
    patterns: List[String], text: String, start: Int
) -> Optional[_Expected]:
    var best = -1
    var end = -1
    var tag = -1
    for rank in range(len(patterns)):
        ref pattern = patterns[rank]
        var hit = text.find(pattern, start).or_else(-1)
        if hit >= 0 and (best < 0 or hit < best):
            best = hit
            end = hit + pattern.byte_length()
            tag = 100 + rank * 3
    if best < 0:
        return None
    return _Expected(best, end, tag)


@inline(.never)
def check_literals[patterns: List[String]](text: String) raises:
    var program = _trie_program[patterns, tags(patterns)]()
    var reference_patterns = List[String]()
    comptime for rank in range(len(patterns)):
        comptime pattern = patterns[rank]
        reference_patterns.append(pattern)
    for start in range(text.byte_length() + 1):
        if (
            start < text.byte_length()
            and Int(text.as_bytes()[start]) & 0xC0 == 0x80
        ):
            continue
        var expected = literal_reference(reference_patterns, text, start)
        var actual = _trie_find(program, text, start)
        assert_equal(Bool(actual), Bool(expected))
        if expected:
            ref wanted = expected.unsafe_value()
            ref found = actual.unsafe_value()
            assert_equal(found.span.start, wanted.start)
            assert_equal(found.span.end, wanted.end)
            assert_equal(found.pattern, wanted.tag)
        var prepared = _trie_prepared_find[patterns, tags(patterns)](
            text, start
        )
        assert_equal(Bool(prepared), Bool(expected))
        if prepared:
            ref wanted = expected.unsafe_value()
            ref found = prepared.unsafe_value()
            assert_equal(found.span.start, wanted.start)
            assert_equal(found.span.end, wanted.end)
            assert_equal(found.pattern, wanted.tag)
    assert_false(Bool(_trie_find(program, text, text.byte_length() + 1)))
    var full = False
    for pattern in reference_patterns:
        full = full or text == pattern
    assert_equal(_trie_full(program, text), full)
    assert_equal(
        _trie_prepared_count[patterns, tags(patterns), False](text),
        _trie_count[False](program, text),
    )
    assert_equal(
        _trie_prepared_count[patterns, tags(patterns), True](text),
        _trie_count[True](program, text),
    )
    assert_equal(
        _trie_count[False, 0, 0, 255, True](program, text),
        _trie_count[False](program, text),
    )
    assert_equal(
        _trie_count[True, 0, 0, 255, True](program, text),
        _trie_count[True](program, text),
    )


def case_variants() -> List[String]:
    var result = List[String]()
    for bits in range(32):
        var word = String("sherl")
        for position in range(5):
            if bits & (1 << position):
                word.unsafe_as_bytes_mut()[position] -= 32
        result.append(word^)
    result.append("ſher")
    result.append("ſHER")
    return result^


def test_prefix_filters_case_variants_boundaries_and_false_positives() raises:
    comptime variants = case_variants()
    comptime overlap: List[String] = ["abcd", "bc", "ab", "abcd", "bcdefg"]
    comptime buckets: List[String] = [
        "as",
        "break",
        "const",
        "continue",
        "crate",
        "else",
        "enum",
        "extern",
        "false",
        "fn",
        "for",
        "if",
        "impl",
        "in",
        "let",
        "loop",
        "Self",
    ]
    # The folded fingerprints deliberately collide for case, punctuation,
    # and high bytes. Original byte matching must reject those candidates.
    comptime collisions: List[String] = ["ABCD", "@[xy", "猫犬", "αβ"]
    for padding in range(2 * CLASS_SIMD_WIDTH + 4):
        var pad = "!" * padding
        check_literals[variants](pad + "sher? ShErL!ſHER?ſhe? SHERL")
        check_literals[overlap](pad + "abcdefg!abcd!bcab")
        check_literals[buckets](pad + "CONst!const!continue!as!Self!self!fN!fn")
        check_literals[collisions](pad + "abcd!@{xy!@[xy!ABCD!猫犬αβ")
    check_literals[variants]("sher? " * 32 + "ShErL")
    check_literals[variants]("sher? " * 32)
    comptime shared: List[String] = ["a" * 24 + "Z", "a" * 24 + "Y"]
    check_literals[shared]("a" * 96 + "?" + "a" * 24 + "Y")
    check_literals[shared]("a" * 96 + "?")


def priority_cases() -> List[List[String]]:
    var result = List[List[String]]()
    result.append(["abcd", "b", "ab", "abcd"])
    result.append(["ab", "abcd"])
    result.append(["he", "she", "his", "hers"])
    result.append(["abcd", "bc", "c", ""])
    result.append(["", "a", "abcd"])
    result.append(["a", ""])
    result.append(["abxxxxxxxxxxxxxxxx", "b", "abcd", "zabcd"])
    result.append(["abcdefghijklmnop", "bc", "abcdefghijX"])
    result.append(["abcdefghijX", "bc", "abcdefghijklmnop"])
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
            "abcdefghijklmnop abcdefghijX abcdefghij?",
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


def test_long_shared_prefixes_preserve_terminals_and_priority() raises:
    comptime patterns: List[String] = [
        "a" * 48 + "bc",
        "a" * 24,
        "a" * 48 + "bd",
        "a" * 48 + "bc",
        "猫" + "a" * 48,
    ]
    check_literals[patterns](
        "!" + "a" * 48 + "bd " + "a" * 48 + "bc 猫" + "a" * 48
    )
    check_literals[patterns]("a" * 23 + "!" + "a" * 24)


def test_static_keys_preserve_pattern_boundaries_and_utf8() raises:
    comptime patterns: List[String] = ["", "\x00a", "猫😀", "x" * 128, ""]
    comptime key = _freeze[_trie_key(patterns)]()
    comptime size = len(patterns)
    var restored = _trie_key_values(key)
    assert_equal(len(restored), size)
    comptime for i in range(size):
        comptime expected = patterns[i]
        assert_equal(restored[i], expected)
    assert_false(_trie_key(["ab", "c"]) == _trie_key(["a", "bc"]))
    assert_false(_trie_key(["", "a"]) == _trie_key(["a", ""]))
    check_literals[patterns]("猫😀\x00a" + "x" * 128)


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
        comptime expected = _pack_trie_int(value)
        for offset in range(4):
            var buffer = "!" * 10
            _write_trie_int(buffer, offset, value)
            assert_equal(String(buffer[byte = offset : offset + 4]), expected)
            assert_equal(String(buffer[byte=0:offset]), "!" * offset)
            assert_equal(
                String(buffer[byte = offset + 4 : 10]), "!" * (6 - offset)
            )
    var bytes = _freeze[packed_bytes()]()
    for value in range(256):
        assert_equal(_trie_byte(bytes, value * 2), value)


@inline(.never)
def check_run_filter[values: List[String]](text: String) raises:
    comptime prepared_tags = tags(values)
    comptime profile = _run_profile(values)
    var program = _trie_program[values, prepared_tags]()
    assert_equal(
        _trie_prepared_count[values, prepared_tags, False](text),
        _trie_count[False](program, text),
    )
    assert_equal(
        _trie_prepared_count[values, prepared_tags, True](text),
        _trie_count[True](program, text),
    )
    for start in range(text.byte_length() + 2):
        var expected = _trie_find(program, text, start)
        var actual = _trie_find[profile[0], profile[1], profile[2]](
            program, text, start
        )
        assert_equal(Bool(actual), Bool(expected))
        if expected:
            ref a = actual.unsafe_value()
            ref e = expected.unsafe_value()
            assert_equal(a.span.start, e.span.start)
            assert_equal(a.span.end, e.span.end)
            assert_equal(a.pattern, e.pattern)


def test_native_run_filter_priorities_substrings_and_boundaries() raises:
    comptime first: List[String] = ["abcdefghXYZ", "abcdefghi", "bcdefghi"]
    comptime second: List[String] = ["abcdefgh", "abcdefghXYZ", "ghijklmn"]
    comptime long: List[String] = ["a" * 70 + "Z", "b" * 8]
    comptime utf8: List[String] = ["猫犬猫犬", "犬猫犬猫"]
    comptime one: List[String] = ["a" * 70 + "Z"]
    comptime wide: List[String] = ["abcdefgh", "猫犬猫犬"]
    comptime zero: List[String] = ["\x00abcEFGH", "abcdEFGH"]
    comptime short: List[String] = ["", "abcdefgh", "bc"]
    for n in range(2 * CLASS_SIMD_WIDTH + 3):
        var pad = " " * n
        check_run_filter[first](pad + "abcdefghXYZ bcdefghi !abcdefghi")
        check_run_filter[second]("xabcdefghXYZ" + pad + "ghijklmn")
        check_run_filter[long](pad + "a" * 70 + "Z bbbbbbbb")
        check_run_filter[utf8](pad + "x猫犬猫犬犬猫犬猫")
        check_run_filter[short](pad + "abcdefgh")
        check_run_filter[one](pad + "a" * 69 + "? " + "a" * 70 + "Z")
        check_run_filter[wide](pad + "prefixabcdefghsuffix 猫犬猫犬")
        check_run_filter[zero](pad + "\x00abcEFGH")
    check_run_filter[first](
        "small words without any long contiguous spans " * 100
    )


def test_run_filter_keeps_utf8_dictionaries_with_wide_byte_ranges() raises:
    comptime patterns: List[String] = [
        "appliquéing",
        "abcdefghij",
        "'abcdefghi",
    ]
    comptime profile = _run_profile(patterns)
    comptime minimum = profile[0]
    comptime low = profile[1]
    comptime high = profile[2]
    comptime if 16 <= CLASS_SIMD_WIDTH <= 64:
        assert_equal(minimum, min(10, CLASS_SIMD_WIDTH // 2))
        assert_equal(low, 39)
        assert_equal(high, 195)
    else:
        assert_equal(minimum, 0)
    for padding in range(2 * CLASS_SIMD_WIDTH + 3):
        check_run_filter[patterns](
            " " * padding + "'abcdefghi!appliquéing?abcdefghij"
        )


def shallow_fanout_patterns() -> List[String]:
    var result = List[String]()
    for i in range(16):
        result.append(chr(i * 8) + "!" + chr(127 - i * 8))
    return result^


def test_builder_shallow_rows_and_byte_leads() raises:
    comptime patterns = shallow_fanout_patterns()
    var program = _trie_program[patterns, tags(patterns)]()
    for i in range(16):
        var text = "猫" + chr(i * 8) + "!" + chr(127 - i * 8)
        var found = _trie_find(program, text, 0)
        assert_equal(Bool(found), True)
        ref hit = found.unsafe_value()
        assert_equal(hit.span.start, 3)
        assert_equal(hit.span.end, 6)
        assert_equal(hit.pattern, 100 + i * 3)


def wide_character_words_match() -> Bool:
    for value in range(256):
        for offset in range(7):
            var buffer = String("!!!!!!!!")
            buffer.unsafe_ptr_mut().unsafe_offset(offset).unsafe_bitcast[
                UInt16
            ]().unsafe_store[alignment=1](_packed_trie_char(UInt8(value)))
            var expected = (
                "!" * offset
                + chr(value & 127)
                + chr(value >> 7)
                + "!" * (6 - offset)
            )
            if buffer != expected:
                return False
    return True


def tag_words_match() -> Bool:
    var ids: List[Int] = [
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
    for value in range(301):
        ids.append(value * 131)
    var expected = String()
    for tag in ids:
        expected += _pack_trie_int(tag)
    var empty = List[Int]()
    return _trie_tags(ids) == expected and _trie_tags(empty) == String("")


def test_wide_character_and_tag_serialization() raises:
    comptime characters_equal = wide_character_words_match()
    comptime tags_equal = tag_words_match()
    assert_equal(characters_equal, True)
    assert_equal(tags_equal, True)
    assert_equal(wide_character_words_match(), True)
    assert_equal(tag_words_match(), True)


def test_compact_literal_source_validation() raises:
    var patterns: List[String] = [
        "",
        "a",
        "a|b",
        "(?:a)|b",
        "a|(?:b)",
        "猫|(?:犬)",
        "a\x00b|猫",
        "a|",
        "|a",
        "a||b",
        "(?:)|a",
        "(?:a|b)",
        "(a)|b",
        "a.*|b",
        "(?:a",
        "a\\|b",
        "a|[b]",
        "a|(?:b)c",
    ]
    for pattern in patterns:
        var info = _plain_alternation_info(pattern)
        var values = _plain_alternatives(pattern)
        assert_equal(Bool(info), Bool(values))
        if values:
            assert_equal(info.unsafe_value()[0], len(values.unsafe_value()))
            var states = len(values.unsafe_value()) - 1
            for value in values.unsafe_value():
                states += value.byte_length()
            assert_equal(info.unsafe_value()[1], states)


def test_source_trie_matches_literal_list_builder() raises:
    var patterns: List[String] = ["ab", "a", "猫犬", "猫", "ab", "a\x00b"]
    var source = "(?:ab)|a|(?:猫犬)|猫|ab|(?:a\x00b)"
    var expected = _build_trie(patterns)
    var actual = _build_trie(List[String](), source)
    assert_equal(actual.nodes, expected.nodes)
    assert_equal(actual.edges, expected.edges)
    assert_equal(actual.dense, expected.dense)
    assert_equal(actual.maximum, expected.maximum)
