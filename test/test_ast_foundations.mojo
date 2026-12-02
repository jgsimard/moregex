"""Focused tests for shared AST analysis primitives."""

comptime TEST_FUNCTIONS = __functions_in_module()

from std.testing import assert_equal, assert_false, assert_true

from moregex import Regex, count, matches
from moregex._normalization import _append_range
from moregex._parser import _Parser
from moregex._syntax import _plain_literal
from moregex._program_size import _uses_table
from moregex._analysis import (
    _byte_node_coverage,
    _one_byte_node_coverage,
    _required_literal_index,
    _required_one_byte_node_index,
    _fixed_prefilter_plan,
    _start_filter_is_selective,
    _has_generic_backtracking_risk,
)
from moregex._prefix import _prefix_prefilter, _PrefixPrefilter
from moregex._ast import SequenceNode
from moregex._ast import (
    CaptureNode,
    LiteralNode,
    RegexNode,
    BracketClassNode,
    CharClassNode,
)
from moregex._byte_predicates import (
    _build_bracket_masks,
    _runtime_bracket_accepts,
)
from std.utils import StaticTuple
from moregex._ast_equal import _same_ast_node, _same_bracket_class
from moregex._width import (
    _semantic_fixed_width,
    _semantic_maximum_width,
    _semantic_minimum_width,
)


def test_native_union_payload_access() raises:
    comptime literal = RegexNode.Literal(LiteralNode("ab"))
    comptime assert literal.isa[LiteralNode]()
    comptime assert literal[LiteralNode].value == "ab"

    var node = literal
    match node:
        case .Literal(ref payload):
            payload.value += "c"
        case _:
            assert_true(False, "expected a literal node")
    assert_equal(node[LiteralNode].value, "abc")

    var copied = node.copy()
    node[LiteralNode].value += "d"
    assert_equal(node[LiteralNode].value, "abcd")
    assert_equal(copied[LiteralNode].value, "abc")

    node = .Capture(CaptureNode(3, 1))
    assert_true(node.isa[CaptureNode]())
    assert_false(node.isa[LiteralNode]())
    assert_equal(node[CaptureNode].child, 3)
    assert_equal(node[CaptureNode].index, 1)


def parser_move_preserves_state() -> Bool:
    var parser = _Parser("(s)ks", True, True)
    parser.dot_all = True
    parser.multi_line = True
    try:
        var capture = parser.parse_primary()
        var node_count = len(parser.nodes)
        var moved = parser^
        if (
            moved.pattern != "(s)ks"
            or not moved.case_insensitive
            or not moved.unicode
            or not moved.dot_all
            or not moved.multi_line
            or moved.pos != 3
            or moved.capture_count != 1
            or len(moved.nodes) != node_count
            or not moved.nodes[capture].isa[CaptureNode]()
        ):
            return False
        _ = moved.parse_sequence()
        return moved.pos == moved.pattern.byte_length()
    except:
        return False


def test_parser_move_preserves_partial_parse_and_flags() raises:
    comptime valid = parser_move_preserves_state()
    assert_true(valid)
    assert_true(parser_move_preserves_state())


def test_shared_width_analysis() raises:
    var fixed = Regex("(?:ab|cd){2}")
    assert_equal(_semantic_minimum_width(fixed.nodes, fixed.root), 4)
    assert_equal(_semantic_fixed_width(fixed.nodes, fixed.root), 4)
    assert_equal(_semantic_maximum_width(fixed.nodes, fixed.root), 4)

    var variable = Regex("a(?:bc)?d+")
    assert_equal(_semantic_minimum_width(variable.nodes, variable.root), 2)
    assert_equal(_semantic_fixed_width(variable.nodes, variable.root), -1)
    assert_equal(_semantic_maximum_width(variable.nodes, variable.root), -1)

    var unicode_dot = Regex(".", unicode=True)
    assert_equal(
        _semantic_minimum_width(unicode_dot.nodes, unicode_dot.root), 1
    )
    assert_equal(_semantic_fixed_width(unicode_dot.nodes, unicode_dot.root), -1)
    assert_equal(
        _semantic_maximum_width(unicode_dot.nodes, unicode_dot.root), 4
    )


def test_required_atom_and_prefilter_selection_ties() raises:
    comptime regex = Regex("aa[bc]zz[de]")
    comptime literal = _required_literal_index[regex.nodes, regex.root]()
    comptime byte = _required_one_byte_node_index[regex.nodes, regex.root]()
    comptime selected_literal = regex.nodes[literal][LiteralNode].value
    comptime selected_byte = regex.nodes[byte][BracketClassNode].lows[0]
    assert_equal(selected_literal, "aa")
    assert_equal(selected_byte, ord("b"))
    comptime plan = _fixed_prefilter_plan[regex.nodes, regex.root, 6]()
    assert_equal(plan.first, 0)
    assert_equal(plan.second, 1)
    assert_equal(plan.third, 3)
    assert_equal(plan.fourth, 4)
    assert_equal(plan.fifth, 2)

    comptime optional = Regex("(a)?[bc]+zz")
    comptime required = _required_literal_index[optional.nodes, optional.root]()
    comptime value = optional.nodes[required][LiteralNode].value
    assert_equal(value, "zz")


@inline(.never)
def check_scanner_analysis_flags[
    regex: Regex, selective_start: Bool, backtracking_risk: Bool
]() raises:
    comptime selective = _start_filter_is_selective[regex.nodes, regex.root]()
    comptime risk = _has_generic_backtracking_risk[regex.nodes, regex.root]()
    assert_equal(selective, selective_start)
    assert_equal(risk, backtracking_risk)


def test_scanner_analysis_repeat_context_and_selectivity() raises:
    check_scanner_analysis_flags[Regex(""), False, False]()
    check_scanner_analysis_flags[Regex("a+"), True, False]()
    check_scanner_analysis_flags[Regex("a+b"), True, True]()
    check_scanner_analysis_flags[Regex("a?"), False, False]()
    check_scanner_analysis_flags[Regex("a?b"), False, True]()
    check_scanner_analysis_flags[Regex("a{2}b"), True, False]()
    check_scanner_analysis_flags[Regex("a{2,3}"), True, False]()
    check_scanner_analysis_flags[Regex("(?:a{2,3})b"), True, True]()
    check_scanner_analysis_flags[Regex("[a-z]"), True, False]()
    check_scanner_analysis_flags[Regex("[^a-z]"), False, False]()
    check_scanner_analysis_flags[Regex("[^\\x00-\\xEF]"), True, False]()
    check_scanner_analysis_flags[Regex("(?:a|.)"), False, False]()
    check_scanner_analysis_flags[Regex("^a"), False, False]()


def coverage_union_fixture() -> List[RegexNode]:
    var lows = StaticTuple[Int, 32](fill=0)
    var highs = StaticTuple[Int, 32](fill=0)
    lows[0] = -7
    highs[0] = 64
    lows[1] = 63
    highs[1] = 130
    lows[2] = 300
    highs[2] = 400
    var nodes: List[RegexNode] = [
        RegexNode.BracketClass(BracketClassNode(lows, highs, 3, False)),
        RegexNode.BracketClass(BracketClassNode(lows, highs, 3, True)),
        RegexNode.CharClass(CharClassNode(2)),
        RegexNode.CharClass(CharClassNode(5)),
        RegexNode.CharClass(CharClassNode(16)),
    ]
    return nodes^


def test_byte_coverage_union_clipping_and_scalar_classes() raises:
    comptime nodes = coverage_union_fixture()
    comptime expected = [131, 125, 10, 257, 256]
    var runtime_nodes = coverage_union_fixture()
    comptime for index in range(len(nodes)):
        comptime coverage = _one_byte_node_coverage[nodes, index]()
        comptime wanted = expected[index]
        assert_equal(coverage, wanted)
        assert_equal(_byte_node_coverage(runtime_nodes, index), wanted)


def test_structural_ast_equality() raises:
    var left = Regex("(ab|cd)+")
    var same = Regex("(ab|cd)+")
    var different = Regex("(ab|ce)+")
    assert_true(
        _same_ast_node(
            left.nodes,
            left.capture_root,
            same.nodes,
            same.capture_root,
        )
    )
    assert_false(
        _same_ast_node(
            left.nodes,
            left.capture_root,
            different.nodes,
            different.capture_root,
        )
    )


def test_bracket_ranges_are_canonical() raises:
    var bridged = Regex("[a-bd-ec]")
    var canonical = Regex("[a-e]")
    assert_true(
        _same_ast_node(
            bridged.nodes,
            bridged.root,
            canonical.nodes,
            canonical.root,
        )
    )


def test_structural_equality_across_node_cases() raises:
    # Exercise all nine AST cases, including every mismatched case pair.
    var patterns: List[String] = [
        "",
        "a",
        "\\d",
        "[a-z]",
        "^",
        "a|bc",
        "a+",
        "a\\d",
        "(a)",
    ]
    for i in range(len(patterns)):
        var left = Regex(patterns[i])
        for j in range(len(patterns)):
            var right = Regex(patterns[j])
            assert_equal(
                _same_ast_node(
                    left.nodes,
                    left.capture_root,
                    right.nodes,
                    right.capture_root,
                ),
                i == j,
            )


def test_range_append_sorted_reversed_and_bridging() raises:
    var begins: List[Int] = [10, 20, 11, 8, 30, 15, 9, 99]
    var ends: List[Int] = [12, 23, 14, 9, 32, 29, 9, 98]
    for order in range(3):
        var lows = List[Int]()
        var highs = List[Int]()
        for i in range(8):
            var index = i if order == 0 else (
                7 - i if order == 1 else (i * 3) % 8
            )
            _append_range(lows, highs, begins[index], ends[index])
        assert_equal(len(lows), 1)
        assert_equal(len(highs), 1)
        assert_equal(lows[0], 8)
        assert_equal(highs[0], 32)


def test_bracket_masks_word_edges_negation_and_overlaps() raises:
    var bounds: List[Int] = [
        -1,
        0,
        1,
        63,
        64,
        65,
        127,
        128,
        129,
        191,
        192,
        193,
        254,
        255,
        256,
        65536,
    ]
    var checked = 0
    for low in bounds:
        for high in bounds:
            for negated in range(2):
                var lows = StaticTuple[Int, 32](fill=0)
                var highs = StaticTuple[Int, 32](fill=0)
                lows[0] = low
                highs[0] = high
                var node = BracketClassNode(lows, highs, 1, negated != 0)
                var masks = _build_bracket_masks(node)
                for value in range(256):
                    assert_equal(
                        (masks[value // 64] & (UInt64(1) << UInt64(value % 64)))
                        != 0,
                        _runtime_bracket_accepts(node, value),
                    )
                    checked += 1
    for seed in range(64):
        var lows = StaticTuple[Int, 32](fill=0)
        var highs = StaticTuple[Int, 32](fill=0)
        var count = seed % 9
        for i in range(count):
            lows[i] = ((seed * 37 + i * 19) % 300) - 20
            highs[i] = lows[i] + ((seed + i * 7) % 90)
        var node = BracketClassNode(lows, highs, count, seed % 2 != 0)
        var masks = _build_bracket_masks(node)
        for value in range(256):
            assert_equal(
                (masks[value // 64] & (UInt64(1) << UInt64(value % 64))) != 0,
                _runtime_bracket_accepts(node, value),
            )
            checked += 1
    assert_equal(checked, 147456)


def test_bulk_literal_parsing_quantifier_and_flag_boundaries() raises:
    comptime unicode = Regex("abcé猫🙂+")
    assert_true(matches[unicode]("abcé猫🙂🙂"))
    assert_false(matches[unicode]("abcé猫"))
    assert_equal(count[unicode]("!abcé猫🙂🙂 abcé猫🙂!"), 2)
    comptime escaped = Regex("abc\\+def+")
    assert_true(matches[escaped]("abc+defff"))
    assert_false(matches[escaped]("abc+de"))
    comptime quantified = Regex("猫{2}é?")
    assert_true(matches[quantified]("猫猫"))
    assert_true(matches[quantified]("猫猫é"))
    assert_false(matches[quantified]("猫é"))
    comptime scoped = Regex("ab(?i:cd)EF")
    assert_true(matches[scoped]("abcDEF"))
    assert_false(matches[scoped]("abcdef"))
    comptime zero = Regex("ab\x00cd+")
    assert_true(matches[zero]("ab\x00cddd"))


def plain_literal_parser_compatibility() raises -> Bool:
    var syntax = "$()*+.?[\\]^{|}"
    for byte in range(128):
        var value = chr(byte)
        var expected = syntax.find(value).or_else(-1) < 0
        if _plain_literal(value) != expected:
            return False
        if expected:
            for unicode_mode in List[Bool](False, True, __list_literal__=None):
                var parser = _Parser(value, False, unicode_mode)
                var root = parser.parse()
                var actual = Regex(value, unicode=unicode_mode)
                if not _same_ast_node(
                    parser.nodes, root, actual.nodes, actual.root
                ):
                    return False
    for value in List[String](
        "",
        "abc",
        "é猫😀",
        "\x00literal",
        "punctuation-'_:/@!#%&=,;<>`~",
        "abc" * 128,
        "a+b",
        "a|b",
        "ab|ac",
        "(?:foo)|(?:bar)",
        "foo|(?:bar)|é猫",
        "a|",
        "|a",
        "(?:foo)+|bar",
        "(?:foo|bar)",
        "(?:foo)",
        "(?i)foo|bar",
        "(?:ab|cd)",
        "\\.",
        "(?i)abc",
        __list_literal__=None,
    ):
        for unicode_mode in List[Bool](False, True, __list_literal__=None):
            var parser = _Parser(value, False, unicode_mode)
            var root = parser.parse()
            var actual = Regex(value, unicode=unicode_mode)
            if not _same_ast_node(
                parser.nodes, root, actual.nodes, actual.root
            ):
                return False
            if (
                parser.capture_count != actual.capture_count
                or _uses_table(parser.nodes, parser.capture_count)
                != actual.uses_table
            ):
                return False
    return True


def test_plain_literal_construction_preserves_parser_ast() raises:
    assert_true(plain_literal_parser_compatibility())


def test_large_literal_alternation_construction_preserves_parser_ast() raises:
    var pattern = String()
    for i in range(300):
        if i > 0:
            pattern += "|"
        pattern += "(?:token" + String(i) + ")"
    var parser = _Parser(pattern, False, False)
    var root = parser.parse()
    var regex = Regex(pattern)
    assert_true(_same_ast_node(parser.nodes, root, regex.nodes, regex.root))
    assert_equal(len(regex.nodes), len(parser.nodes))
    assert_true(regex.uses_table)
    assert_equal(regex.capture_count, parser.capture_count)
    assert_equal(regex.uses_table, _uses_table(parser.nodes, 0))


def prefix_mask_scoring_fixture() -> _PrefixPrefilter:
    var lows: Array[Int, 8] = [0, 0xC2, 0xF4, 0xF5, 97, 0xC1, 0, 0]
    var highs: Array[Int, 8] = [16, 0xC2, 0xF4, 0xF5, 98, 0xC1, 0, 15]
    var nodes = List[RegexNode]()
    var items = StaticTuple[Int, 32](fill=0)
    for i in range(8):
        var low = StaticTuple[Int, 32](fill=0)
        var high = StaticTuple[Int, 32](fill=0)
        low[0] = lows[i]
        high[0] = highs[i]
        items[i] = i
        nodes.append(
            RegexNode.BracketClass(
                BracketClassNode(low, high, 0 if i == 6 else 1, False)
            )
        )
    nodes.append(RegexNode.Sequence(SequenceNode(items, 8)))
    return _prefix_prefilter(nodes, 8)


@inline(.never)
def check_prefix_mask_scoring(plan: _PrefixPrefilter) -> Bool:
    # C2..F4 receives a penalty; C1/F5 are ordinary singleton byte sets.
    # Empty and >16-member sets are excluded; equal scores retain byte order.
    return (
        plan.count == 3
        and plan.offsets[0] == 3
        and plan.offsets[1] == 5
        and plan.offsets[2] == 4
        and plan.classes[0].count == 1
        and plan.classes[0].lows[0] == 0xF5
        and plan.classes[1].lows[0] == 0xC1
        and plan.classes[2].count == 2
        and plan.classes[2].lows[0] == 97
        and plan.classes[2].lows[1] == 98
    )


def test_prefix_mask_scoring_and_ordering() raises:
    comptime valid = check_prefix_mask_scoring(prefix_mask_scoring_fixture())
    assert_true(valid)
    assert_true(check_prefix_mask_scoring(prefix_mask_scoring_fixture()))
