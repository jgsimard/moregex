"""Correctness checks for generic Thompson-NFA execution."""

comptime TEST_FUNCTIONS = __functions_in_module()

from std.testing import assert_equal, assert_true

from moregex import Regex, search
from moregex._nfa import (
    _nfa_find_capture_participation,
    _nfa_find_captures,
    _nfa_find_from,
    _nfa_full_match,
    _nfa_match_captures_at,
    _nfa_search,
    _nfa_search_from,
    _static_accept_masks,
)


from std.utils import StaticTuple
from moregex._nfa_program import (
    _NFAInstruction,
    _instruction_accepts,
    _emit_byte_range_instruction,
    _runtime_instruction_accepts,
    _NFA_BYTE,
    _NFA_CLASS,
    _NFA_BRACKET,
    _NFA_MATCH,
)


def assert_nfa_search[regex: Regex](text: String, expected: Bool) raises:
    var span = text[byte = 0 : text.byte_length()]
    assert_equal(_nfa_search[regex](span), expected)


def assert_public_search[regex: Regex](text: String, expected: Bool) raises:
    assert_equal(search[regex](text), expected)


def assert_nfa_full[regex: Regex](text: String, expected: Bool) raises:
    var span = text[byte = 0 : text.byte_length()]
    assert_equal(_nfa_full_match[regex](span), expected)


def assert_nfa_find[
    regex: Regex
](text: String, start: Int, consumed: Int) raises:
    var span = text[byte = 0 : text.byte_length()]
    var result = _nfa_find_from[regex](span, 0)
    assert_true(result)
    assert_equal(result.unsafe_value().start, start)
    assert_equal(result.unsafe_value().consumed(), consumed)


def test_basic_nfa_search() raises:
    comptime literal = Regex("cat")
    assert_nfa_search[literal]("a cat naps", True)
    assert_nfa_search[literal]("dogs", False)

    comptime alternation = Regex("cat|dog")
    assert_nfa_search[alternation]("a dog runs", True)
    assert_nfa_search[alternation]("fox", False)

    comptime repeated_alternation = Regex("(?:ab|cd)+!")
    assert_nfa_search[repeated_alternation]("xxabcdab!yy", True)
    assert_nfa_search[repeated_alternation]("xxabcdab?yy", False)

    comptime classes = Regex("[a-z]+:[0-9]+")
    assert_nfa_search[classes]("__abc:123__", True)
    assert_nfa_search[classes]("__abc:xyz__", False)

    comptime negated = Regex("[^0-9]+!")
    assert_nfa_search[negated]("123abc!456", True)
    assert_nfa_search[negated]("123456", False)


def test_nfa_flags_and_boundaries() raises:
    comptime multiline = Regex("(?m)^cat$")
    assert_nfa_search[multiline]("dog\ncat\nfox", True)
    assert_nfa_search[multiline]("dog\nscatter\nfox", False)

    comptime boundary = Regex("\\bcat\\b")
    assert_nfa_search[boundary]("a cat!", True)
    assert_nfa_search[boundary]("scatter", False)

    comptime lazy_suffix = Regex("a+?b")
    assert_nfa_search[lazy_suffix]("xxaaabyy", True)
    assert_nfa_search[lazy_suffix]("xxaaayyb", False)

    comptime bounded = Regex("a{2,4}b")
    assert_nfa_search[bounded]("xaaabx", True)
    assert_nfa_search[bounded]("xax", False)

    comptime folded = Regex("(?i)[a-f]+:cat")
    assert_nfa_search[folded]("__AbCd:CAT__", True)
    assert_nfa_search[folded]("__xyz:cat__", False)


def test_ordered_nfa_execution() raises:
    # The ordered executor must reconsider an earlier alternative when its
    # continuation fails, while retaining branch and quantifier priority.
    comptime reconsider = Regex("(a|aa)c")
    assert_nfa_full[reconsider]("aac", True)
    assert_public_search[reconsider]("zzaac", True)
    assert_nfa_find[reconsider]("ac", 0, 2)
    assert_nfa_full[reconsider]("ac", True)
    assert_nfa_find[reconsider]("zzaac!", 2, 3)
    comptime root_reconsider = Regex("(a|ab)+")
    assert_nfa_full[root_reconsider]("ab", True)
    comptime empty_first = Regex("(|x)")
    assert_nfa_full[empty_first]("", True)
    assert_nfa_full[empty_first]("x", True)

    comptime nested_giveback = Regex("(a+)*ab")
    assert_nfa_full[nested_giveback]("aaab", True)
    assert_nfa_full[nested_giveback]("aaa", False)
    comptime greedy = Regex("a*")
    assert_nfa_find[greedy]("aaab", 0, 3)
    comptime lazy = Regex("a+?")
    assert_nfa_find[lazy]("aaab", 0, 1)
    comptime ordered_short = Regex("a|aa")
    assert_nfa_find[ordered_short]("aa", 0, 1)
    comptime ordered_long = Regex("aa|a")
    assert_nfa_find[ordered_long]("aa", 0, 2)

    # Boolean full matching can discard priority while retaining assertion and
    # end-of-input semantics.
    comptime shared_prefix = Regex("^(?:apple|application|apply):[0-9]+$")
    assert_nfa_full[shared_prefix]("application:12345", True)
    assert_nfa_full[shared_prefix]("applenotvalid:12345", False)
    assert_nfa_full[shared_prefix]("apple:12345\n", False)


def test_ordered_nfa_payload_equivalence() raises:
    """All ordered executor payloads must select the same prioritized match."""
    comptime captured = Regex("(aa|a)(b)?")
    var text = "zzaab!"
    var span = text[byte = 0 : text.byte_length()]

    var plain = _nfa_find_from[captured](span, 0).unsafe_value()
    var offsets = _nfa_find_captures[captured](span, 0).unsafe_value()
    var participation = _nfa_find_capture_participation[captured](
        span, 0
    ).unsafe_value()
    var anchored = _nfa_match_captures_at[captured](span, 2).unsafe_value()

    assert_equal(plain.start, 2)
    assert_equal(plain.end, 5)
    assert_equal(offsets.starts[0], plain.start)
    assert_equal(offsets.ends[0], plain.end)
    assert_equal(offsets.starts[1], 2)
    assert_equal(offsets.ends[1], 4)
    assert_equal(offsets.starts[2], 4)
    assert_equal(offsets.ends[2], 5)
    assert_equal(participation.span.start, plain.start)
    assert_equal(participation.span.end, plain.end)
    assert_equal(participation.groups, UInt64(3))
    assert_equal(anchored.starts[0], plain.start)
    assert_equal(anchored.ends[0], plain.end)

    comptime optional = Regex("(aa|a)(b)?")
    var missing_text = "zzaa!"
    var missing_span = missing_text[byte = 0 : missing_text.byte_length()]
    var missing = _nfa_find_captures[optional](missing_span, 0).unsafe_value()
    var missing_participation = _nfa_find_capture_participation[optional](
        missing_span, 0
    ).unsafe_value()
    assert_equal(missing.starts[2], -1)
    assert_equal(missing.ends[2], -1)
    assert_equal(missing_participation.groups, UInt64(1))

    comptime lazy = Regex("(a+?)(a)")
    var lazy_text = "aaa"
    var lazy_span = lazy_text[byte = 0 : lazy_text.byte_length()]
    var lazy_plain = _nfa_find_from[lazy](lazy_span, 0).unsafe_value()
    var lazy_offsets = _nfa_find_captures[lazy](lazy_span, 0).unsafe_value()
    assert_equal(lazy_plain.end, 2)
    assert_equal(lazy_offsets.starts[1], 0)
    assert_equal(lazy_offsets.ends[1], 1)
    assert_equal(lazy_offsets.starts[2], 1)
    assert_equal(lazy_offsets.ends[2], 2)


def test_large_ordered_full_match() raises:
    # This exceeds the 64-state Boolean executor and needs strict-end path
    # exploration, including reconsidering the shorter first alternative.
    comptime repeated = Regex("(a|ab){40}")
    var text = "ab" * 40
    assert_nfa_full[repeated](text, True)
    assert_nfa_full[repeated](text + "x", False)
    assert_nfa_full[repeated](text + "\n", False)
    assert_nfa_full[repeated]("ab" * 39, False)


def test_unicode_nfa_execution() raises:
    # Unicode dot lowers to disjoint 1-4-byte Thompson branches and therefore
    # participates in the same ordered continuation semantics.
    comptime unicode_suffix = Regex(".+x", unicode=True)
    assert_nfa_full[unicode_suffix]("💩x", True)
    assert_nfa_find[unicode_suffix]("zz💩x", 0, 7)
    comptime nested_unicode = Regex("(.+)*x", unicode=True)
    assert_nfa_full[nested_unicode]("💩x", True)


def test_public_hybrid_nfa_search() raises:
    # These shapes select the hybrid NFA path in the public generic search.
    comptime broad_suffix = Regex(".+[A-Z]")
    assert_public_search[broad_suffix]("a" * 256, False)
    assert_public_search[broad_suffix]("a" * 255 + "Z", True)
    comptime repeated_suffix = Regex("(?:ab|cd)+!")
    assert_public_search[repeated_suffix]("ab" * 128, False)
    assert_public_search[repeated_suffix]("xx" + "ab" * 8 + "!", True)

    # Semantic-risk searches with an exact leading literal should preserve
    # ordered behavior while skipping directly to possible match starts.
    comptime lazy_delimited = Regex("<<tag.*?>>")
    assert_public_search[lazy_delimited]("x" * 256, False)
    assert_public_search[lazy_delimited]("x" * 256 + "<<tag value>>", True)
    assert_public_search[lazy_delimited]("<<tag\nvalue>>", False)
    assert_public_search[lazy_delimited](
        "<<tag\n" + "x" * 256 + "<<tag value>>", True
    )
    assert_public_search[lazy_delimited]("<<tag bad\n<<tag good>>", True)

    # A dense leading prefix must retain the linear fallback after one probe.
    comptime dense_prefix = Regex("a.*?b")
    assert_public_search[dense_prefix]("a" * 1024, False)
    assert_public_search[dense_prefix]("a" * 1024 + "b", True)

    comptime dotall_delimited = Regex("(?s)<block>.*?</block>")
    assert_public_search[dotall_delimited]("x" * 256, False)
    assert_public_search[dotall_delimited](
        "x" * 256 + "<block>line 1\nline 2</block>", True
    )
    assert_public_search[dotall_delimited]("<block>unterminated", False)


def test_large_literal_alternation_search() raises:
    comptime alternatives = Regex("foo|bar|baz|qux|quux|corge|grault|garply")
    assert_public_search[alternatives]("x" * 1024, False)
    assert_public_search[alternatives]("x" * 1024 + "garply", True)
    assert_public_search[alternatives]("x" * 63 + "grault", True)


def acceptance_test_program() -> StaticTuple[_NFAInstruction, 64]:
    var program = StaticTuple[_NFAInstruction, 64](
        _NFAInstruction(_NFA_MATCH, 0, 0, 0, 0, 0, 0, 0)
    )
    for pc in range(10):
        program[pc] = _NFAInstruction(_NFA_CLASS, 0, 0, pc, 0, 0, 0, 0)
    for pc in range(10, 20):
        program[pc] = _NFAInstruction(
            _NFA_BYTE, 0, 0, (pc * 37) & 255, 0, 0, 0, 0
        )
    for pc in range(20, 30):
        var mask = UInt64(1) << UInt64(pc)
        program[pc] = _NFAInstruction(
            _NFA_BRACKET, 0, 0, 0, mask, ~mask, 0, ~UInt64(0)
        )
    program[30] = _NFAInstruction(_NFA_BYTE, 0, 0, 0, 0, 0, 0, 0)
    program[31] = _NFAInstruction(_NFA_BYTE, 0, 0, 255, 0, 0, 0, 0)
    program[63] = _NFAInstruction(
        _NFA_BRACKET, 0, 0, 0, ~UInt64(0), 0, 1, UInt64(1) << 63
    )
    return program


def test_acceptance_masks_match_scalar_predicates() raises:
    comptime program = acceptance_test_program()
    comptime table = _static_accept_masks[64, program]()
    var native_table = _static_accept_masks[64, program]()
    for value in range(256):
        var expected = UInt64(0)
        for pc in range(64):
            var instruction = program[pc]
            if (
                instruction.kind == _NFA_BYTE
                or instruction.kind == _NFA_CLASS
                or instruction.kind == _NFA_BRACKET
            ):
                if _instruction_accepts[64, program](pc, value):
                    expected |= UInt64(1) << UInt64(pc)
        assert_equal(table[value], expected)
        assert_equal(native_table[value], expected)


def test_large_alternating_capture_threads_reset_unmatched_groups() raises:
    comptime regex = Regex("(a{41})|(b{42})")
    var text = "!" + "a" * 41 + "b" * 42 + "?" + "a" * 41 + "_" + "b" * 42
    var span = text[byte = 0 : text.byte_length()]
    var starts: Array[Int, 4] = [1, 42, 85, 127]
    var lengths: Array[Int, 4] = [41, 42, 41, 42]
    var offset = 0
    for index in range(4):
        var result = _nfa_find_captures[regex](span, offset)
        assert_true(result)
        var found = result.unsafe_value()
        var start = starts[index]
        var end = start + lengths[index]
        assert_equal(found.starts[0], start)
        assert_equal(found.ends[0], end)
        var active = 1 + index % 2
        for group in range(1, 3):
            assert_equal(found.starts[group], start if group == active else -1)
            assert_equal(found.ends[group], end if group == active else -1)
        offset = end
    assert_equal(Bool(_nfa_find_captures[regex](span, offset)), False)


@inline(.never)
def byte_range_masks_match_scalar_ranges() -> Bool:
    var lows: Array[Int, 8] = [0, 0, 63, 127, 191, 255, 32, 128]
    var highs: Array[Int, 8] = [127, 255, 64, 128, 192, 255, 31, 254]
    var exclusions: Array[Int, 8] = [10, -1, 63, 128, 191, -1, -1, 200]
    for index in range(8):
        var program = List[_NFAInstruction]()
        var pc = _emit_byte_range_instruction(
            program, 17, lows[index], highs[index], exclusions[index]
        )
        var instruction = program[pc]
        if instruction.kind != _NFA_BRACKET or instruction.out1 != 17:
            return False
        for value in range(256):
            var expected = (
                lows[index] <= value <= highs[index]
                and value != exclusions[index]
            )
            if _runtime_instruction_accepts(instruction, value) != expected:
                return False
    return True


def test_byte_range_instruction_initializes_every_mask_word() raises:
    comptime valid = byte_range_masks_match_scalar_ranges()
    assert_true(valid)
    assert_true(byte_range_masks_match_scalar_ranges())


def test_shared_executor_keeps_programs_distinct() raises:
    # These patterns share a state count and capture layout. Alternate them
    # so a shared executor must read the program supplied on every call.
    comptime first = Regex("(a)?(x)")
    comptime second = Regex("(b)?(y)")
    for iteration in range(4):
        var present = iteration % 2 == 0
        var text = "by ax" if present else "y x"
        var span = text[byte = 0 : text.byte_length()]
        var left = _nfa_find_captures[first](span, 0).unsafe_value()
        var right = _nfa_find_captures[second](span, 0).unsafe_value()
        var left_start = 3 if present else 2
        var width = 2 if present else 1
        assert_equal(left.starts[0], left_start)
        assert_equal(left.ends[0], left_start + width)
        assert_equal(right.starts[0], 0)
        assert_equal(right.ends[0], width)
        assert_equal(left.starts[1], left_start if present else -1)
        assert_equal(left.ends[1], left_start + 1 if present else -1)
        assert_equal(right.starts[1], 0 if present else -1)
        assert_equal(right.ends[1], 1 if present else -1)
        assert_equal(left.starts[2], left_start + width - 1)
        assert_equal(left.ends[2], left_start + width)
        assert_equal(right.starts[2], width - 1)
        assert_equal(right.ends[2], width)


def test_shared_bit_executor_uses_each_program_and_search_offset() raises:
    comptime first = Regex("(?:ab|cd){6}")
    comptime second = Regex("(?:ef|gh){6}")
    var left = "abcdabcdabcd"
    var right = "efghefghefgh"
    for iteration in range(4):
        var text = left if iteration % 2 == 0 else right
        var span = text[byte = 0 : text.byte_length()]
        assert_equal(_nfa_search[first](span), iteration % 2 == 0)
        assert_equal(_nfa_full_match[first](span), iteration % 2 == 0)
        assert_equal(_nfa_search[second](span), iteration % 2 != 0)
        assert_equal(_nfa_full_match[second](span), iteration % 2 != 0)
        var prefixed = "!" + text + "?"
        var input = prefixed[byte = 0 : prefixed.byte_length()]
        assert_equal(_nfa_search[first](input), iteration % 2 == 0)
        assert_equal(_nfa_search[second](input), iteration % 2 != 0)
        assert_equal(_nfa_search_from[first](input, 1), iteration % 2 == 0)
        assert_equal(_nfa_search_from[second](input, 1), iteration % 2 != 0)
        assert_equal(_nfa_search_from[first](input, 2), False)
        assert_equal(_nfa_search_from[second](input, 2), False)
        assert_equal(_nfa_full_match[first](input), False)
        assert_equal(_nfa_full_match[second](input), False)
