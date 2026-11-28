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
    _raw_int,
    _pack_mask,
)
from moregex._table import (
    _table_count,
    _table_find,
    _TableWorkspace,
    _table_program,
)
from moregex._simd import CLASS_SIMD_WIDTH
from moregex._table import _pack_filters, _pack_code, _pack_int, _RECORD_BYTES
from moregex._nfa_program import _NFAInstruction
from std.utils import StaticTuple
from moregex._trie import _pack_trie_int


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
        var candidates = _scan_literal_filter[plan](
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


def test_prefix_filter_short_literals_live_prefixes_and_block_edges() raises:
    comptime patterns: List[String] = [
        "ab[0-9]",
        "abcdefgh[0-9]",
        "bcdefgh[0-9]",
        "(?i)Secret[0-9]",
        "猫犬[0-9]",
        "prefix" + "a" * 80 + "Z",
    ]
    for padding in range(2 * CLASS_SIMD_WIDTH + 4):
        var text = "!\x00 " * CLASS_SIMD_WIDTH + "!" * padding
        text += "ab1 abcdefgh2 SeCrEt3 猫犬4 prefix" + "a" * 80 + "Z"
        text += "!" * CLASS_SIMD_WIDTH + "ab5"
        check_filter[patterns, False, False](text)
    check_filter[patterns]("!" * (CLASS_SIMD_WIDTH + 1) + "猫犬4 abcdefgh2 ab5")


def test_filter_table_encoding_across_words_and_end_of_input() raises:
    var prefixes = List[List[StaticTuple[UInt64, 4]]]()
    for branch in range(113):
        var prefix = List[StaticTuple[UInt64, 4]]()
        for plane in range(branch % 4):
            var masks = StaticTuple[UInt64, 4]()
            for word in range(4):
                masks[word] = UInt64(0x8040201008040201) << UInt64(
                    (branch + plane + word) % 8
                )
            prefix.append(masks)
        prefixes.append(prefix^)
    var packed = _pack_filters(prefixes)
    var words = (len(prefixes) + 55) // 56
    assert_equal(packed.byte_length(), 3 * 257 * words * 8)
    for plane in range(3):
        for value in range(257):
            for branch in range(words * 56):
                var expected = False
                if branch < len(prefixes):
                    expected = plane >= len(prefixes[branch])
                    if not expected and value < 256:
                        expected = (
                            prefixes[branch][plane][value // 64]
                            & (UInt64(1) << UInt64(value % 64))
                            != 0
                        )
                var local = branch % 56
                var offset = (
                    (plane * 257 + value) * words + branch // 56
                ) * 8 + local // 7
                var actual = Int(packed.as_bytes()[offset])
                assert_true(actual < 128)
                assert_equal((actual & (1 << (local % 7))) != 0, expected)
    assert_equal(_pack_filters(List[List[StaticTuple[UInt64, 4]]]()), "")


def packed_predicate_fields_match_expected_bits() -> Bool:
    var instructions = List[_NFAInstruction]()
    for inverted in range(2):
        for bit in range(257):
            var masks = Array[UInt64, 4](fill=0)
            if bit < 256:
                masks[bit // 64] = UInt64(1) << UInt64(bit % 64)
            if inverted:
                for word in range(4):
                    masks[word] = ~masks[word]
            instructions.append(
                _NFAInstruction(
                    3, 0, -1, 0, masks[0], masks[1], masks[2], masks[3]
                )
            )
    var packed = _pack_code(instructions)
    if packed.byte_length() != 514 * _RECORD_BYTES:
        return False
    for inverted in range(2):
        for bit in range(257):
            var base = (inverted * 257 + bit) * _RECORD_BYTES
            for group in range(37):
                var expected = (
                    1 << (bit % 7)
                ) if bit < 256 and group == bit // 7 else 0
                if inverted:
                    expected ^= 15 if group == 36 else 127
                if Int(packed.as_bytes()[base + 16 + group]) != expected:
                    return False
    var singles: Array[Int, 6] = [0, 255, 256, 257, 512, 513]
    for index in singles:
        var single = List[_NFAInstruction](
            instructions[index], __list_literal__=None
        )
        var base = index * _RECORD_BYTES
        if _pack_code(single) != String(
            packed[byte = base : base + _RECORD_BYTES]
        ):
            return False
    return _pack_code(List[_NFAInstruction]()) == ""


def test_packed_predicate_bits_and_empty_records() raises:
    comptime valid = packed_predicate_fields_match_expected_bits()
    assert_true(valid)
    assert_true(packed_predicate_fields_match_expected_bits())


def test_short_anchors_separate_from_long_prefix_buckets() raises:
    comptime patterns: List[String] = [
        "(?i)ey[0-9]+",
        "\\$2[a-z]+",
        "(?i)user[0-9]+",
        "uid:[a-z]+",
        "api[a-z]{2}",
        "\x00a[0-9]+",
        "é[0-9]+",
    ]
    for offset in range(CLASS_SIMD_WIDTH + 4):
        var pad = "!" * offset
        check_filter[patterns](
            pad + "EY12 user4 uid:ok $2good apiZZ \x00a42 é7" + pad
        )
        check_filter[patterns](pad + "EY! user! uid:! $2! api! \x00a! é!" + pad)
    # All-short plans, the exact unrolling budget and its table-only fallback.
    comptime eight: List[String] = [
        "aa[0-9]",
        "bb[0-9]",
        "cc[0-9]",
        "dd[0-9]",
        "ee[0-9]",
        "ff[0-9]",
        "gg[0-9]",
        "hh[0-9]",
    ]
    comptime nine: List[String] = [
        "aa[0-9]",
        "bb[0-9]",
        "cc[0-9]",
        "dd[0-9]",
        "ee[0-9]",
        "ff[0-9]",
        "gg[0-9]",
        "hh[0-9]",
        "ii[0-9]",
    ]
    for offset in range(CLASS_SIMD_WIDTH + 4):
        var text = (
            "!" * offset
            + "aa1 bb2 cc3 dd4 ee5 ff6 gg7 hh8 ii9"
            + "!" * CLASS_SIMD_WIDTH
        )
        check_filter[eight](text)
        check_filter[nine](text)


def test_exact_one_repeat_exposes_branches_without_losing_priority() raises:
    comptime patterns: List[String] = [
        "(?:(?:alpha[0-9]|alpha[0-9]+){1,1}|beta[a-z]){1,1}",
        "(?:gamma[0-9]|delta[0-9]){1,1}?",
        "epsilon[0-9]",
    ]
    comptime analysis = _analyze_set(RegexSet(patterns))
    comptime built = _set_build(analysis)
    comptime plan = filter_plan(analysis)
    assert_equal(built.branch_count, 6)
    assert_equal(plan.branch_count, built.branch_count)
    for offset in range(CLASS_SIMD_WIDTH + 4):
        var pad = "!" * offset
        check_filter[patterns](
            pad + "alpha123 betaX gamma7 delta8 epsilon9" + pad
        )
    # A capture node must retain its tags and prevent root flattening.
    comptime captured = Regex("((?:alpha[0-9]|beta[0-9]){1,1})")
    var captures = _table_program[captured, True]()
    assert_equal(captures.branch_count, 1)
    assert_equal(_table_count[2](captures, "alpha1 beta2", 1), 4)


def packed_integer_fields_match_original_format() -> Bool:
    var values: List[Int] = [
        -1,
        0,
        1,
        126,
        127,
        128,
        16382,
        16383,
        16384,
        (1 << 21) - 1,
        (1 << 28) - 2,
        (1 << 28) - 1,
        1 << 34,
        (1 << 35) - 2,
    ]
    var instructions = List[_NFAInstruction]()
    for value in values:
        instructions.append(_NFAInstruction(0, value, -1, value, 0, 0, 0, 0))
    var packed = _pack_code(instructions)
    if packed.byte_length() != len(values) * _RECORD_BYTES:
        return False
    for i in range(len(values)):
        var base = i * _RECORD_BYTES
        if String(packed[byte = base + 1 : base + 6]) != _pack_int(values[i]):
            return False
        if String(packed[byte = base + 6 : base + 11]) != _pack_int(-1):
            return False
        if String(packed[byte = base + 11 : base + 16]) != _pack_int(values[i]):
            return False
        for offset in range(16, _RECORD_BYTES):
            if packed.as_bytes()[base + offset] != 0:
                return False
        var single = List[_NFAInstruction](
            instructions[i], __list_literal__=None
        )
        if _pack_code(single) != String(
            packed[byte = base : base + _RECORD_BYTES]
        ):
            return False
    return _pack_code(List[_NFAInstruction]()) == ""


def test_packed_integer_fields_at_compile_time_and_runtime() raises:
    comptime valid = packed_integer_fields_match_original_format()
    assert_true(valid)
    assert_true(packed_integer_fields_match_original_format())


def wide_filter_fields_match_byte_layout() -> Bool:
    for bit in range(64):
        var single = UInt64(1) << UInt64(bit)
        for value in List[UInt64](single, ~single, __list_literal__=None):
            var packed = _pack_mask(value)
            if packed.byte_length() != 8:
                return False
            for byte in range(8):
                if Int(packed.as_bytes()[byte]) != Int(
                    (value >> UInt64(byte * 8)) & 127
                ):
                    return False
    var values: List[Int] = [
        -1,
        0,
        1,
        126,
        127,
        128,
        16382,
        16383,
        16384,
        (1 << 21) - 1,
        (1 << 28) - 2,
    ]
    for offset in range(16):
        for value in values:
            # The field ends at the allocation boundary: no extra read room.
            var data = "!" * offset + _pack_trie_int(value)
            if _raw_int(data, offset) != value:
                return False
    return True


def test_wide_filter_fields_at_compile_time_and_runtime() raises:
    comptime correct = wide_filter_fields_match_byte_layout()
    assert_true(correct)
    assert_true(wide_filter_fields_match_byte_layout())


def run_tests[_discovery: Bool = True]() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
