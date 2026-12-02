"""Unicode 16 simple folding and Unicode scalar character classes."""

comptime TEST_FUNCTIONS = __functions_in_module()

from std.testing import assert_equal, assert_false, assert_true

from moregex import (
    Regex,
    count,
    count_span,
    count_spans,
    count_captures,
    find,
    finditer,
    matches,
    search,
    search_span,
)
from moregex._unicode_casefold import (
    _FOLD_COUNT,
    _fold_data,
    _fold_key,
    _fold_member,
    _fold_row,
)
from moregex._utf8_runs import _utf8_byte_class_width
from moregex._ast_matcher import _match_node
from moregex._scan import _scan_generic
from moregex._simd import CLASS_SIMD_WIDTH
from moregex._ast import CharClassNode


@inline(.never)
def check_negated_shorthand[
    pattern: StaticString, complement: StaticString
]() raises:
    comptime actual = Regex(pattern, unicode=True)
    comptime expected = Regex(complement, unicode=True)
    # Retain the scalar predicate rather than expanding thousands of nodes.
    comptime node_count = len(actual.nodes)
    comptime actual_kind = actual.nodes[actual.root][CharClassNode].kind
    comptime expected_kind = expected.nodes[expected.root][CharClassNode].kind
    assert_equal(node_count, 1)
    assert_equal(actual_kind, expected_kind)
    var samples: List[String] = [
        "",
        "abc_19",
        "猫KſΣ١２𑃰",
        "́‿‌",
        "😀!",
        " \t\n\u00A0\u2007",
        "a😀猫!١\n",
    ]
    for text in samples:
        assert_equal(count[actual](text), count[expected](text))
        assert_equal(count_spans[actual](text), count_spans[expected](text))
        assert_equal(matches[actual](text), matches[expected](text))


def test_negated_unicode_shorthands_remain_compact() raises:
    check_negated_shorthand["[^\\w]", "\\W"]()
    check_negated_shorthand["[^\\W]", "\\w"]()
    check_negated_shorthand["[^\\d]", "\\D"]()
    check_negated_shorthand["[^\\D]", "\\d"]()
    check_negated_shorthand["[^\\s]", "\\S"]()
    check_negated_shorthand["[^\\S]", "\\s"]()
    assert_equal(count[Regex("(?i)[^\\W]+", unicode=True)]("猫Kſ!Σ١"), 2)


@inline(.never)
def check_prefix_scan[regex: Regex](text: String) raises:
    # Independent scalar candidate enumeration catches prefilter false
    # negatives as well as overlapping-match and byte-span mistakes.
    var expected = 0
    var expected_spans = 0
    var offset = 0
    while offset < text.byte_length():
        var result = _match_node[regex.nodes, regex.root](text, offset)
        if result:
            var length = result.unsafe_value().consumed()
            expected += 1
            expected_spans += length
            offset += max(1, length)
        else:
            offset += 1
    assert_equal(_scan_generic[regex, False, False](text), expected)
    assert_equal(_scan_generic[regex, True, False](text), expected_spans)
    assert_equal(_scan_generic[regex, False, True](text) > 0, expected > 0)
    assert_equal(count[regex](text), expected)
    assert_equal(count_spans[regex](text), expected_spans)
    assert_equal(search[regex](text), expected > 0)


def test_unicode_prefix_filters_and_simd_boundaries() raises:
    comptime russian = Regex(
        "Шерлок Холмс", unicode=True, case_insensitive=True
    )
    comptime variable_first = Regex("ОΣk", unicode=True, case_insensitive=True)
    comptime variable_ascii = Regex("skΣ", unicode=True, case_insensitive=True)
    comptime alternatives = Regex(
        "Шерлок|Σk", unicode=True, case_insensitive=True
    )
    comptime optional = Regex("Ш?Σk", unicode=True, case_insensitive=True)
    comptime repeated = Regex(
        "(?:ШΣ){2,3}k", unicode=True, case_insensitive=True
    )
    comptime wildcard = Regex("ШΣ.k", unicode=True, case_insensitive=True)
    comptime empty_alternative = Regex(
        "(?:Шер|)Σk", unicode=True, case_insensitive=True
    )
    # Move matches, near misses, and truncated prefixes through every SIMD
    # alignment and tail length. Historical Cyrillic, long s and Kelvin folds
    # change UTF-8 byte lengths at different points within the prefix.
    for padding in range(2 * CLASS_SIMD_WIDTH + 3):
        var before = "x" * padding
        check_prefix_scan[russian](before + "ШЕРЛОК ХОЛМСшЕрЛᲂк хᲂЛмС!Шерлок")
        check_prefix_scan[russian](before + "ШЕРЛАК ХОЛМС ШЕРЛОК ХОЛМ")
        check_prefix_scan[variable_first](before + "ОΣkᲂςKоσK!ОΣ")
        check_prefix_scan[variable_ascii](before + "skΣſKςSKσ!ſk")
        check_prefix_scan[alternatives](before + "ШЕРЛОКΣKшЕрЛᲂк!Σ")
        check_prefix_scan[optional](before + "ΣKшςkΣK!ШΣ")
        check_prefix_scan[repeated](before + "ШΣшςKшσШΣшςK!ШΣk")
        check_prefix_scan[wildcard](before + "шς猫KШσ😀K!ШΣ猫")
        check_prefix_scan[empty_alternative](before + "ΣKШЕРςk!ШерΣ")


def test_simple_fold_table_equivalence_classes() raises:
    var previous = -1
    for index in range(_FOLD_COUNT):
        var key = _fold_key(index)
        assert_true(key > previous)
        previous = key
        assert_equal(_fold_row(key), index)
        var row = _fold_data(index)
        var offset = Int((row & 0xFFFFFFFF) >> 4)
        var size = Int(row & 15)
        assert_true(size >= 2)
        var includes_self = False
        for member in range(size):
            var value = _fold_member(offset + member)
            includes_self = includes_self or value == key
            assert_true(_fold_row(value) >= 0)
            # Symmetry and transitivity: every member shares the same class.
            assert_equal(
                _fold_data(_fold_row(value)) & 0xFFFFFFFF, row & 0xFFFFFFFF
            )
        assert_true(includes_self)
    assert_equal(_fold_row(ord("猫")), -1)


def test_cyrillic_literal_flags() raises:
    comptime literal = Regex(
        "Шерлок Холмс", unicode=True, case_insensitive=True
    )
    assert_true(matches[literal]("шЕРЛОК хОЛМС"))
    assert_true(search[literal]("До: ШЕРЛОК ХОЛМС / после"))
    assert_equal(count[literal]("Шерлок Холмс;шерлок холмс;ШЕРЛОК ХОЛМС"), 3)
    comptime global_flags = Regex("(?i)Ёлка", unicode=True)
    assert_true(matches[global_flags]("ёЛКА"))
    comptime scoped = Regex("(?i:Шерлок) Холмс", unicode=True)
    assert_true(matches[scoped]("шЕРЛОК Холмс"))
    assert_false(matches[scoped]("шЕРЛОК холмс"))


def test_special_and_supplementary_folds() raises:
    comptime sigma = Regex("Σ", unicode=True, case_insensitive=True)
    assert_equal(count[sigma]("Σσς"), 3)
    comptime kelvin = Regex("k", unicode=True, case_insensitive=True)
    assert_equal(count[kelvin]("kKK"), 3)
    assert_equal(count_spans[kelvin]("kKK"), 5)
    comptime long_s = Regex("s", unicode=True, case_insensitive=True)
    assert_equal(count[long_s]("sSſ"), 3)
    comptime sharp = Regex("ß", unicode=True, case_insensitive=True)
    assert_true(matches[sharp]("ẞ"))
    assert_false(matches[sharp]("ss"))
    assert_false(matches[sharp]("SS"))
    comptime deseret = Regex("𐐀", unicode=True, case_insensitive=True)
    assert_true(matches[deseret]("𐐨"))
    comptime turkish = Regex("i", unicode=True, case_insensitive=True)
    assert_false(matches[turkish]("İ"))
    assert_false(matches[turkish]("ı"))
    comptime accent = Regex("é", unicode=True, case_insensitive=True)
    assert_true(matches[accent]("É"))
    assert_false(matches[accent]("é"))


def test_unicode_ranges_and_case_closure() raises:
    comptime russian = Regex("[А-ЯЁ]+", unicode=True, case_insensitive=True)
    assert_true(matches[russian]("ЁжШЕРЛОКхолмс"))
    assert_false(matches[russian]("Sherlock"))
    comptime ascii = Regex("[a-z]+", unicode=True, case_insensitive=True)
    assert_true(matches[ascii]("KKSſ"))
    comptime sigma = Regex("[Σ]+", unicode=True, case_insensitive=True)
    assert_true(matches[sigma]("ςΣσ"))
    comptime supplementary = Regex(
        "[𐐀-𐐧]+", unicode=True, case_insensitive=True
    )
    assert_true(matches[supplementary]("𐐨𐑏"))
    comptime case_sensitive = Regex("[Ш猫😀]+", unicode=True)
    assert_equal(count_spans[case_sensitive]("Ш猫😀"), 9)
    comptime hex_scalar = Regex("[\\xC3]", unicode=True)
    assert_true(matches[hex_scalar]("Ã"))
    assert_false(matches[hex_scalar]("À"))


def test_unicode_negation_and_shorthands() raises:
    comptime not_k = Regex("[^k]+", unicode=True, case_insensitive=True)
    assert_true(matches[not_k]("猫😀Σ"))
    assert_false(matches[not_k]("K"))
    assert_false(matches[not_k]("K"))
    comptime not_sigma = Regex("[^Σ]+", unicode=True, case_insensitive=True)
    assert_false(matches[not_sigma]("ς"))
    comptime non_word = Regex("[\\W]+", unicode=True, case_insensitive=True)
    assert_true(matches[non_word]("😀!"))
    assert_false(matches[non_word]("K"))
    comptime shorthand = Regex("\\W+", unicode=True, case_insensitive=True)
    assert_true(matches[shorthand]("😀!"))
    assert_false(matches[shorthand]("ſ"))
    comptime any_scalar = Regex("[\\s\\S]", unicode=True)
    assert_equal(count[any_scalar]("A\n猫😀"), 4)
    assert_equal(count_spans[any_scalar]("A\n猫😀"), 9)
    comptime empty_set = Regex("[^\\s\\S]", unicode=True)
    assert_false(search[empty_set]("A猫😀"))
    assert_false(matches[empty_set](""))


def test_utf8_boundaries_and_invalid_slices() raises:
    comptime scalar = Regex("[^x]", unicode=True)
    var boundaries = (
        "\u007F\u0080\u07FF\u0800\uD7FF\uE000\uFFFF\U00010000\U0010FFFF"
    )
    assert_equal(count[scalar](boundaries), 9)
    assert_equal(count_spans[scalar](boundaries), boundaries.byte_length())
    var text = String("猫😀")
    # StringSpan requires valid UTF-8 boundaries. Exercise the lowered byte
    # classifier directly for invalid byte slices, without violating that API.
    var bytes = text.as_bytes()
    assert_equal(
        _utf8_byte_class_width[scalar.nodes, scalar.root](bytes[1:3], 0), 0
    )
    assert_equal(
        _utf8_byte_class_width[scalar.nodes, scalar.root](bytes[3:6], 0), 0
    )
    assert_equal(_utf8_byte_class_width[scalar.nodes, scalar.root](bytes, 3), 4)
    var invalid = List[UInt8](length=4, fill=UInt8(0x80))
    var invalid_bytes = Span(invalid)
    # Overlong encodings, UTF-16 surrogates, and out-of-range scalars.
    invalid[0] = 0xC0
    assert_equal(
        _utf8_byte_class_width[scalar.nodes, scalar.root](invalid_bytes[:2], 0),
        0,
    )
    invalid[0] = 0xE0
    assert_equal(
        _utf8_byte_class_width[scalar.nodes, scalar.root](invalid_bytes[:3], 0),
        0,
    )
    invalid[0] = 0xED
    invalid[1] = 0xA0
    assert_equal(
        _utf8_byte_class_width[scalar.nodes, scalar.root](invalid_bytes[:3], 0),
        0,
    )
    invalid[0] = 0xF0
    invalid[1] = 0x80
    assert_equal(
        _utf8_byte_class_width[scalar.nodes, scalar.root](invalid_bytes, 0), 0
    )
    invalid[0] = 0xF4
    invalid[1] = 0x90
    assert_equal(
        _utf8_byte_class_width[scalar.nodes, scalar.root](invalid_bytes, 0), 0
    )


def test_captures_offsets_repetitions_and_backtracking() raises:
    comptime captured = Regex("(k+)(Σ)?", unicode=True, case_insensitive=True)
    var text = String("!Kkσ!")
    var found = find[captured](text).unsafe_value()
    assert_equal(found.start(), 1)
    assert_equal(found.end(), 7)
    assert_equal(found.group(text, 1), "Kk")
    assert_equal(found.start(2), 5)
    assert_equal(count_captures[captured](text), 3)
    comptime lazy = Regex("(?i:[А-Я]+?)([А-Я])", unicode=True)
    assert_true(matches[lazy]("шЕРЛОК"))
    comptime giveback = Regex("(?i:[k]+)k", unicode=True)
    assert_true(matches[giveback]("Kk"))
    comptime alternatives = Regex("(?i:(Ш|Шерлок)+)", unicode=True)
    assert_true(matches[alternatives]("шерлокШ"))
    comptime bounded = Regex("(?i:[Σ]){2,3}", unicode=True)
    assert_equal(count[bounded]("σςΣσς"), 2)


def test_byte_mode_is_unchanged() raises:
    comptime byte_fold = Regex("k", case_insensitive=True)
    assert_false(matches[byte_fold]("K"))
    comptime russian = Regex("Ш", case_insensitive=True)
    assert_false(matches[russian]("ш"))
    comptime byte_classes = Regex("[\\xC3][\\x80-\\x96]")
    assert_true(matches[byte_classes]("À"))
    assert_true(matches[byte_classes]("Ö"))


def test_unicode_shorthands_properties_and_boundaries() raises:
    comptime words = Regex("\\b\\w+\\b", unicode=True)
    assert_equal(count[words]("Hello мир 猫 ١٢３ 😀"), 4)
    assert_equal(count_spans[words]("Hello мир 猫 ١٢３ 😀"), 21)
    assert_true(matches[Regex("\\w+", unicode=True)]("á‿‌猫١"))
    assert_false(matches[Regex("\\w+")]("猫"))
    comptime digits = Regex("\\d+", unicode=True)
    assert_true(matches[digits]("١２𑃰"))
    assert_false(matches[digits]("²Ⅳ"))
    comptime spaces = Regex("\\s+", unicode=True)
    assert_true(matches[spaces]("\t\n\x0B\x0C\r \u0085\u00A0\u2007\u202F"))
    assert_false(matches[Regex("\\s+")]("\u00A0"))
    assert_true(matches[Regex("[\\W]+", unicode=True)]("😀!"))
    assert_false(matches[Regex("[\\W]+", unicode=True)]("猫"))
    assert_true(matches[Regex("[^\\W]+", unicode=True)]("猫١"))
    comptime letters = Regex("\\p{L}{2,4}", unicode=True)
    assert_equal(count[letters]("ab Шерлок 123 猫猫"), 4)
    assert_true(matches[Regex("\\p{Letter}+", unicode=True)]("猫Ш𐐀"))
    assert_true(matches[Regex("\\P{L}+", unicode=True)]("123😀"))
    assert_false(matches[Regex("\\p{L}+", unicode=True)]("́"))
    comptime boundary = Regex("\\b", unicode=True)
    comptime non_boundary = Regex("\\B", unicode=True)
    assert_equal(count[boundary]("猫"), 2)
    assert_equal(count[non_boundary]("猫猫"), 1)
    assert_equal(count[non_boundary]("😀"), 2)
    # No Unicode assertion may split a scalar, even when both sides would
    # otherwise look like non-word bytes.
    from moregex._unicode_predicates import _unicode_boundary

    for offset in range(1, 4):
        assert_false(_unicode_boundary("😀", offset, False))
        assert_false(_unicode_boundary("😀", offset, True))
