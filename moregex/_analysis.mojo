"""Regex shape analysis evaluated as data during compilation.

Parameterized entry points retain static dispatch for runtime kernels. Their
ordinary analysis functions avoid specializing an analyzer body for each AST.
"""

from ._ast import (
    ASSERT_INPUT_END,
    ASSERT_INPUT_START,
    ASSERT_LINE_END,
    ASSERT_LINE_START,
    CHAR_ASCII_DIGIT,
    CHAR_ASCII_WHITESPACE,
    CHAR_BYTE_DOT,
    CHAR_BYTE_DOTALL,
    CHAR_UNICODE_DOT,
    CHAR_UNICODE_DOTALL,
    BracketClassNode,
    CharClassNode,
    EmptyNode,
    LiteralNode,
    OrNode,
    RegexNode,
    RepeatNode,
    SequenceNode,
    ZeroWidthNode,
)
from std.bit import pop_count
from ._byte_predicates import _build_bracket_masks, _runtime_bracket_accepts
from ._common import _runtime_class_accepts
from std.algorithm.functional import vectorize
from std.math import iota
from std.sys.intrinsics import masked_load

from ._common import (
    CLASS_SIMD_WIDTH,
    _accepts_class,
    _bracket_accepts,
    _byte_range_mask,
    _class_mask,
)
from ._ast_equal import _same_bracket_ranges
from ._width import (
    _fixed_node_width,
    _semantic_fixed_width,
    _semantic_minimum_width,
    _minimum_node_width,
)


@fieldwise_init
struct _LinePrefixRunLiteralPlan(TrivialRegisterPassable):
    var repeat_index: Int
    var literal_index: Int


@fieldwise_init
struct _AnchoredLazyLiteralPlan(TrivialRegisterPassable):
    var prefix_repeat_index: Int
    var prefix_literal_index: Int
    var search_literal_index: Int
    var suffix_item: Int


def _analyze_anchored_lazy_literal_plan(
    nodes: List[RegexNode], node_index: Int
) -> Optional[_AnchoredLazyLiteralPlan]:
    """Recognize `^class*LITERAL.*?LITERAL...` on bounded line spans."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return None
    var sequence = node[SequenceNode]
    if not (sequence.count >= 5):
        return None
    var prefix_node = nodes[sequence.items[1]]
    var prefix_literal_node = nodes[sequence.items[2]]
    var lazy_node = nodes[sequence.items[3]]
    var search_literal_node = nodes[sequence.items[4]]
    if not (
        (
            _analyze_is_start_assertion_node(nodes, sequence.items[0])
            and prefix_node.isa[RepeatNode]()
            and prefix_literal_node.isa[LiteralNode]()
            and lazy_node.isa[RepeatNode]()
            and search_literal_node.isa[LiteralNode]()
        )
    ):
        return None
    var prefix = prefix_node[RepeatNode]
    var prefix_literal = prefix_literal_node[LiteralNode]
    var lazy = lazy_node[RepeatNode]
    var lazy_child = nodes[lazy.child]
    var search_literal = search_literal_node[LiteralNode]
    if (
        prefix.minimum == 0
        and prefix.maximum == -1
        and _analyze_is_one_byte_class_node(nodes, prefix.child)
        and prefix_literal.value.byte_length() > 0
        and not _analyze_node_start_accepts(
            nodes, prefix.child, Int(prefix_literal.value.as_bytes()[0])
        )
        and lazy.minimum == 0
        and lazy.maximum == -1
        and not lazy.greedy
        and lazy_child.isa[CharClassNode]()
        and (
            lazy_child[CharClassNode].kind == CHAR_BYTE_DOT
            or lazy_child[CharClassNode].kind == CHAR_UNICODE_DOT
        )
        and search_literal.value.byte_length() > 0
    ):
        return _AnchoredLazyLiteralPlan(
            sequence.items[1],
            sequence.items[2],
            sequence.items[4],
            5,
        )
    return None


def _anchored_lazy_literal_plan[
    nodes: List[RegexNode], node_index: Int
]() -> Optional[_AnchoredLazyLiteralPlan]:
    return comptime (_analyze_anchored_lazy_literal_plan(nodes, node_index))


def _analyze_line_prefix_run_literal_plan(
    nodes: List[RegexNode], node_index: Int
) -> Optional[_LinePrefixRunLiteralPlan]:
    """Recognize `^class*LITERAL.*` for line-oriented execution."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return None
    var sequence = node[SequenceNode]
    if not (sequence.count == 4):
        return None
    var prefix_node = nodes[sequence.items[1]]
    var literal_node = nodes[sequence.items[2]]
    var tail_node = nodes[sequence.items[3]]
    if not (
        (
            _analyze_is_start_assertion_node(nodes, sequence.items[0])
            and prefix_node.isa[RepeatNode]()
            and literal_node.isa[LiteralNode]()
            and tail_node.isa[RepeatNode]()
        )
    ):
        return None
    var prefix = prefix_node[RepeatNode]
    var literal = literal_node[LiteralNode]
    var tail = tail_node[RepeatNode]
    var tail_child = nodes[tail.child]
    if (
        prefix.minimum == 0
        and prefix.maximum == -1
        and literal.value.byte_length() > 0
        and not _analyze_node_start_accepts(
            nodes, prefix.child, Int(literal.value.as_bytes()[0])
        )
        and tail.minimum == 0
        and tail.maximum == -1
        and tail_child.isa[CharClassNode]()
        and (
            tail_child[CharClassNode].kind == CHAR_BYTE_DOT
            or tail_child[CharClassNode].kind == CHAR_UNICODE_DOT
        )
    ):
        return _LinePrefixRunLiteralPlan(sequence.items[1], sequence.items[2])
    return None


def _line_prefix_run_literal_plan[
    nodes: List[RegexNode], node_index: Int
]() -> Optional[_LinePrefixRunLiteralPlan]:
    return comptime (_analyze_line_prefix_run_literal_plan(nodes, node_index))


def _analyze_all_literal_options(
    nodes: List[RegexNode], alternation: OrNode, minimum: Int = 0
) -> Bool:
    """Return at compile time whether every alternative is one literal."""
    for i in range(alternation.count):
        var option = nodes[alternation.options[i]]
        if not (option.isa[LiteralNode]()):
            return False
        if option[LiteralNode].value.byte_length() < minimum:
            return False
    return True


def _all_literal_options[
    nodes: List[RegexNode], alternation: OrNode, minimum: Int = 0
]() -> Bool:
    return comptime (_analyze_all_literal_options(nodes, alternation, minimum))


def _analyze_literal_alternation_same_first_byte(
    nodes: List[RegexNode], alternation: OrNode
) -> Bool:
    if alternation.count == 0:
        return False
    var first_literal = nodes[alternation.options[0]][LiteralNode]
    if first_literal.value.byte_length() == 0:
        return False
    var first = first_literal.value.as_bytes()[0]
    for i in range(1, alternation.count):
        var literal = nodes[alternation.options[i]][LiteralNode]
        if (
            literal.value.byte_length() == 0
            or literal.value.as_bytes()[0] != first
        ):
            return False
    return True


def _literal_alternation_same_first_byte[
    nodes: List[RegexNode], alternation: OrNode
]() -> Bool:
    return comptime (
        _analyze_literal_alternation_same_first_byte(nodes, alternation)
    )


@inline(.always)
def _bracket_mask[
    node: BracketClassNode, width: Int
](values: SIMD[.uint8, width]) -> SIMD[.bool, width]:
    comptime if _is_ascii_fold_pair[node]():
        # ASCII letter case folding is one bit operation plus one comparison;
        # treating the two cases as independent ranges costs four comparisons.
        comptime folded = UInt8(node.lows[0] | 0x20)
        return (values | 0x20).eq(folded)
    var accepted = SIMD[.bool, width](fill=False)
    comptime for i in range(node.count):
        accepted |= _byte_range_mask[node.lows[i], node.highs[i], width](values)
    comptime if node.negated:
        return accepted ^ SIMD[.bool, width](fill=True)
    return accepted


def _required_literal(nodes: List[RegexNode], node_index: Int) -> Int:
    """Select a required literal by interpreting the AST as data."""
    ref node = nodes[node_index]
    match node:
        case .Literal(ref literal):
            return node_index if literal.value.byte_length() > 0 else -1
        case .Repeat(ref repeat):
            return (
                _required_literal(nodes, repeat.child) if repeat.minimum
                > 0 else -1
            )
        case .Capture(ref capture):
            return _required_literal(nodes, capture.child)
        case .Sequence(ref sequence):
            var best = -1
            var best_length = 0
            for i in range(sequence.count):
                var child = _required_literal(nodes, sequence.items[i])
                if child >= 0:
                    var length = nodes[child][LiteralNode].value.byte_length()
                    if length > best_length:
                        best = child
                        best_length = length
            return best
        case _:
            return -1


def _analyze_required_literal_index(
    nodes: List[RegexNode], node_index: Int
) -> Int:
    """Return a longest literal required by every match, or `-1`."""
    return _required_literal(nodes, node_index)


def _required_literal_index[nodes: List[RegexNode], node_index: Int]() -> Int:
    return comptime (_analyze_required_literal_index(nodes, node_index))


def _byte_node_coverage(nodes: List[RegexNode], node_index: Int) -> Int:
    """Count the union of accepted bytes without a specialized evaluator."""
    ref node = nodes[node_index]
    match node:
        case .CharClass(ref char_class):
            if (
                char_class.kind == CHAR_UNICODE_DOT
                or char_class.kind == CHAR_UNICODE_DOTALL
            ):
                return 257
            if char_class.kind >= 10:
                # Preserve the byte prefilter's conservative scalar-class rule.
                return 256
            var coverage = 0
            for value in range(256):
                coverage += Int(_runtime_class_accepts(char_class.kind, value))
            return coverage
        case .BracketClass(ref bracket):
            var masks = _build_bracket_masks(bracket)
            return Int(
                pop_count(masks[0])
                + pop_count(masks[1])
                + pop_count(masks[2])
                + pop_count(masks[3])
            )
        case _:
            return 257


def _analyze_one_byte_node_coverage(
    nodes: List[RegexNode], node_index: Int
) -> Int:
    """Count accepted byte values, or return 257 for a non-byte node."""
    return _byte_node_coverage(nodes, node_index)


def _one_byte_node_coverage[nodes: List[RegexNode], node_index: Int]() -> Int:
    return comptime (_analyze_one_byte_node_coverage(nodes, node_index))


def _required_byte_node(nodes: List[RegexNode], node_index: Int) -> Int:
    """Keep the first narrowest mandatory byte predicate."""
    ref node = nodes[node_index]
    match node:
        case .CharClass(_) | .BracketClass(_):
            return (
                node_index if _byte_node_coverage(nodes, node_index)
                <= 256 else -1
            )
        case .Repeat(ref repeat):
            return (
                _required_byte_node(nodes, repeat.child) if repeat.minimum
                > 0 else -1
            )
        case .Capture(ref capture):
            return _required_byte_node(nodes, capture.child)
        case .Sequence(ref sequence):
            var best = -1
            var best_coverage = 257
            for i in range(sequence.count):
                var child = _required_byte_node(nodes, sequence.items[i])
                if child >= 0:
                    var coverage = _byte_node_coverage(nodes, child)
                    if coverage < best_coverage:
                        best = child
                        best_coverage = coverage
            return best
        case _:
            return -1


def _analyze_required_one_byte_node_index(
    nodes: List[RegexNode], node_index: Int
) -> Int:
    """Return the most selective byte class required by every match."""
    return _required_byte_node(nodes, node_index)


def _required_one_byte_node_index[
    nodes: List[RegexNode], node_index: Int
]() -> Int:
    return comptime (_analyze_required_one_byte_node_index(nodes, node_index))


@inline(.always)
def _sequence_start_accepts[
    nodes: List[RegexNode], sequence: SequenceNode, item: Int
](value: Int) -> Bool:
    comptime guard item != sequence.count else:
        return False
    comptime child = sequence.items[item]
    if _node_start_accepts[nodes, child](value):
        return True
    comptime if _minimum_node_width[nodes, child]() == 0:
        return _sequence_start_accepts[nodes, sequence, item + 1](value)
    return False


def _analyze_sequence_start_accepts(
    nodes: List[RegexNode], sequence: SequenceNode, item: Int, value: Int
) -> Bool:
    if not (item != sequence.count):
        return False
    var child = sequence.items[item]
    if _analyze_node_start_accepts(nodes, child, value):
        return True
    if _semantic_minimum_width(nodes, child) == 0:
        return _analyze_sequence_start_accepts(nodes, sequence, item + 1, value)
    return False


@inline(.always)
def _node_start_accepts[
    nodes: List[RegexNode], node_index: Int
](value: Int) -> Bool:
    """Return whether `value` can begin a non-empty match of a node."""
    comptime node = nodes[node_index]
    comptime match node:
        case .Empty(_) | .ZeroWidth(_):
            return False
        case .Literal(literal):
            comptime if literal.value.byte_length() == 0:
                return False
            return value == Int(literal.value.as_bytes()[0])
        case .CharClass(char_class):
            return _accepts_class[char_class.kind](value)
        case .BracketClass(bracket):
            return _bracket_accepts[bracket](value)
        case .Or(alternation):
            comptime for i in range(alternation.count):
                if _node_start_accepts[nodes, alternation.options[i]](value):
                    return True
            return False
        case .Repeat(repeat):
            comptime if repeat.maximum == 0:
                return False
            return _node_start_accepts[nodes, repeat.child](value)
        case .Sequence(sequence):
            return _sequence_start_accepts[nodes, sequence, 0](value)
        case .Capture(capture):
            return _node_start_accepts[nodes, capture.child](value)


def _analyze_node_start_accepts(
    nodes: List[RegexNode], node_index: Int, value: Int
) -> Bool:
    """Return whether `value` can begin a non-empty match of a node."""
    var node = nodes[node_index]
    match node:
        case .Empty(_) | .ZeroWidth(_):
            return False
        case .Literal(literal):
            if literal.value.byte_length() == 0:
                return False
            return value == Int(literal.value.as_bytes()[0])
        case .CharClass(char_class):
            return _analyze_accepts_class(char_class.kind, value)
        case .BracketClass(bracket):
            return _runtime_bracket_accepts(bracket, value)
        case .Or(alternation):
            for i in range(alternation.count):
                if _analyze_node_start_accepts(
                    nodes, alternation.options[i], value
                ):
                    return True
            return False
        case .Repeat(repeat):
            if repeat.maximum == 0:
                return False
            return _analyze_node_start_accepts(nodes, repeat.child, value)
        case .Sequence(sequence):
            return _analyze_sequence_start_accepts(nodes, sequence, 0, value)
        case .Capture(capture):
            return _analyze_node_start_accepts(nodes, capture.child, value)


@inline(.always)
def _sequence_start_mask[
    nodes: List[RegexNode], sequence: SequenceNode, item: Int, width: Int
](values: SIMD[.uint8, width]) -> SIMD[.bool, width]:
    comptime guard item != sequence.count else:
        return SIMD[.bool, width](fill=False)
    comptime child = sequence.items[item]
    var accepted = _node_start_mask[nodes, child, width](values)
    comptime if _minimum_node_width[nodes, child]() == 0:
        accepted |= _sequence_start_mask[nodes, sequence, item + 1, width](
            values
        )
    return accepted


@inline(.always)
def _node_start_mask[
    nodes: List[RegexNode], node_index: Int, width: Int
](values: SIMD[.uint8, width]) -> SIMD[.bool, width]:
    """Vector form of `_node_start_accepts` for candidate discovery."""
    comptime node = nodes[node_index]
    comptime match node:
        case .Empty(_):
            return SIMD[.bool, width](fill=False)
        case .Literal(literal):
            comptime if literal.value.byte_length() == 0:
                return SIMD[.bool, width](fill=False)
            return values.eq(literal.value.as_bytes()[0])
        case .CharClass(char_class):
            return _class_mask[char_class.kind, width](values)
        case .BracketClass(bracket):
            return _bracket_mask[bracket, width](values)
        case .ZeroWidth(_):
            return SIMD[.bool, width](fill=False)
        case .Or(alternation):
            var accepted = SIMD[.bool, width](fill=False)
            comptime for i in range(alternation.count):
                accepted |= _node_start_mask[
                    nodes, alternation.options[i], width
                ](values)
            return accepted
        case .Repeat(repeat):
            comptime if repeat.maximum == 0:
                return SIMD[.bool, width](fill=False)
            return _node_start_mask[nodes, repeat.child, width](values)
        case .Sequence(sequence):
            return _sequence_start_mask[nodes, sequence, 0, width](values)
        case .Capture(capture):
            return _node_start_mask[nodes, capture.child, width](values)


def _selective_start(nodes: List[RegexNode], node_index: Int) -> Bool:
    """Evaluate the existing start-filter heuristic from AST data."""
    ref node = nodes[node_index]
    match node:
        case .Literal(ref literal):
            return literal.value.byte_length() > 0
        case .CharClass(ref char_class):
            return (
                char_class.kind == CHAR_ASCII_DIGIT
                or char_class.kind == CHAR_ASCII_WHITESPACE
            )
        case .BracketClass(ref bracket):
            var coverage = 0
            for item in range(bracket.count):
                coverage += bracket.highs[item] - bracket.lows[item] + 1
            coverage = min(256, coverage)
            return 256 - coverage <= 32 if bracket.negated else coverage <= 32
        case .Or(ref alternation):
            if alternation.count == 0:
                return False
            for i in range(alternation.count):
                if not _selective_start(nodes, alternation.options[i]):
                    return False
            return True
        case .Repeat(ref repeat):
            return repeat.minimum > 0 and _selective_start(nodes, repeat.child)
        case .Sequence(ref sequence):
            if sequence.count == 0:
                return False
            var first = sequence.items[0]
            return _semantic_minimum_width(
                nodes, first
            ) > 0 and _selective_start(nodes, first)
        case .Capture(ref capture):
            return _selective_start(nodes, capture.child)
        case .Empty(_) | .ZeroWidth(_):
            return False


def _analyze_start_filter_is_selective(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Conservatively select roots worth SIMD filtering before matching."""
    return _selective_start(nodes, node_index)


def _start_filter_is_selective[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (_analyze_start_filter_is_selective(nodes, node_index))


def _generic_backtracking_risk(nodes: List[RegexNode], node_index: Int) -> Bool:
    """Evaluate retry-risk facts without specializing for every tree node."""
    ref node = nodes[node_index]
    match node:
        case .Or(ref alternation):
            for i in range(alternation.count):
                if _generic_backtracking_risk(nodes, alternation.options[i]):
                    return True
            return False
        case .Repeat(ref repeat):
            return _generic_backtracking_risk(nodes, repeat.child)
        case .Sequence(ref sequence):
            for i in range(sequence.count):
                var child_index = sequence.items[i]
                ref child = nodes[child_index]
                if i + 1 < sequence.count and child.isa[RepeatNode]():
                    ref repeat = child[RepeatNode]
                    if repeat.maximum < 0 or repeat.maximum != repeat.minimum:
                        return True
                if _generic_backtracking_risk(nodes, child_index):
                    return True
            return False
        case .Capture(ref capture):
            return _generic_backtracking_risk(nodes, capture.child)
        case .Empty(_) | .Literal(_) | .CharClass(_) | .BracketClass(
            _
        ) | .ZeroWidth(_):
            return False


def _analyze_has_generic_backtracking_risk(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Identify fallback shapes that can retry a variable repeat per start."""
    return _generic_backtracking_risk(nodes, node_index)


def _has_generic_backtracking_risk[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (_analyze_has_generic_backtracking_risk(nodes, node_index))


def _analyze_is_ascii_fold_pair(node: BracketClassNode) -> Bool:
    """Return whether a bracket is exactly one ASCII letter in both cases."""
    if node.negated or node.count != 2:
        return False
    if node.lows[0] != node.highs[0] or node.lows[1] != node.highs[1]:
        return False
    return (
        node.lows[0] + 32 == node.lows[1] or node.lows[1] + 32 == node.lows[0]
    )


def _is_ascii_fold_pair[node: BracketClassNode]() -> Bool:
    return comptime (_analyze_is_ascii_fold_pair(node))


def _analyze_is_ascii_letters(node: BracketClassNode) -> Bool:
    """Return whether a bracket is exactly `[A-Za-z]`."""
    if node.negated or node.count != 2:
        return False
    return (
        node.lows[0] == ord("A")
        and node.highs[0] == ord("Z")
        and node.lows[1] == ord("a")
        and node.highs[1] == ord("z")
    ) or (
        node.lows[1] == ord("A")
        and node.highs[1] == ord("Z")
        and node.lows[0] == ord("a")
        and node.highs[0] == ord("z")
    )


def _is_ascii_letters[node: BracketClassNode]() -> Bool:
    return comptime (_analyze_is_ascii_letters(node))


def _analyze_is_ascii_fold_pair_node(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    var node = nodes[node_index]
    if node.isa[BracketClassNode]():
        return _analyze_is_ascii_fold_pair(node[BracketClassNode])
    return False


def _is_ascii_fold_pair_node[nodes: List[RegexNode], node_index: Int]() -> Bool:
    return comptime (_analyze_is_ascii_fold_pair_node(nodes, node_index))


def _analyze_all_casefold_prefixed_sequence_options(
    nodes: List[RegexNode], alternation: OrNode
) -> Bool:
    for i in range(alternation.count):
        var node = nodes[alternation.options[i]]
        if not (node.isa[SequenceNode]()):
            return False
        var sequence = node[SequenceNode]
        if sequence.count < 3:
            return False
        elif (
            not _analyze_is_ascii_fold_pair_node(nodes, sequence.items[0])
            or not _analyze_is_ascii_fold_pair_node(nodes, sequence.items[1])
            or not _analyze_is_ascii_fold_pair_node(nodes, sequence.items[2])
        ):
            return False
    return alternation.count > 0


def _all_casefold_prefixed_sequence_options[
    nodes: List[RegexNode], alternation: OrNode
]() -> Bool:
    return comptime (
        _analyze_all_casefold_prefixed_sequence_options(nodes, alternation)
    )


def _analyze_sequence_prefix_literal_index(
    nodes: List[RegexNode], node_index: Int
) -> Int:
    """Return a non-empty literal prefix node, or -1 when none exists."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return -1
    var sequence = node[SequenceNode]
    if not (sequence.count > 0):
        return -1
    var prefix_index = sequence.items[0]
    var prefix = nodes[prefix_index]
    if not (prefix.isa[LiteralNode]()):
        return -1
    if prefix[LiteralNode].value.byte_length() > 0:
        return prefix_index
    return -1


def _sequence_prefix_literal_index[
    nodes: List[RegexNode], node_index: Int
]() -> Int:
    return comptime (_analyze_sequence_prefix_literal_index(nodes, node_index))


def _analyze_all_prefixed_sequence_options(
    nodes: List[RegexNode], alternation: OrNode, minimum: Int = 1
) -> Bool:
    for i in range(alternation.count):
        var prefix_index = _analyze_sequence_prefix_literal_index(
            nodes, alternation.options[i]
        )
        if not (prefix_index >= 0):
            return False
        var prefix = nodes[prefix_index][LiteralNode]
        if prefix.value.byte_length() < minimum:
            return False
    return alternation.count > 0


def _all_prefixed_sequence_options[
    nodes: List[RegexNode], alternation: OrNode, minimum: Int = 1
]() -> Bool:
    return comptime (
        _analyze_all_prefixed_sequence_options(nodes, alternation, minimum)
    )


def _analyze_is_bounded_line_gap_option(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Recognize `literal(?:\\s*.+\\s*){0,n}literal`."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return False
    var sequence = node[SequenceNode]
    if sequence.count != 3:
        return False
    var prefix = nodes[sequence.items[0]]
    var gap_node = nodes[sequence.items[1]]
    var suffix = nodes[sequence.items[2]]
    if (
        not prefix.isa[LiteralNode]()
        or prefix[LiteralNode].value.byte_length() == 0
        or not suffix.isa[LiteralNode]()
        or suffix[LiteralNode].value.byte_length() == 0
    ):
        return False
    if not (gap_node.isa[RepeatNode]()):
        return False
    var gap = gap_node[RepeatNode]
    if gap.minimum != 0 or gap.maximum <= 0 or not gap.greedy:
        return False
    var child = nodes[gap.child]
    if not (child.isa[SequenceNode]()):
        return False
    var middle = child[SequenceNode]
    if middle.count != 3:
        return False
    var leading_node = nodes[middle.items[0]]
    var dot_node = nodes[middle.items[1]]
    var trailing_node = nodes[middle.items[2]]
    if (
        not leading_node.isa[RepeatNode]()
        or not dot_node.isa[RepeatNode]()
        or not trailing_node.isa[RepeatNode]()
    ):
        return False
    var leading = leading_node[RepeatNode]
    var dot = dot_node[RepeatNode]
    var trailing = trailing_node[RepeatNode]
    if (
        leading.minimum != 0
        or leading.maximum != -1
        or not leading.greedy
        or dot.minimum != 1
        or dot.maximum != -1
        or not dot.greedy
        or trailing.minimum != 0
        or trailing.maximum != -1
        or not trailing.greedy
    ):
        return False
    var leading_child = nodes[leading.child]
    var dot_child = nodes[dot.child]
    var trailing_child = nodes[trailing.child]
    return (
        leading_child.isa[CharClassNode]()
        and leading_child[CharClassNode].kind == CHAR_ASCII_WHITESPACE
        and dot_child.isa[CharClassNode]()
        and dot_child[CharClassNode].kind == CHAR_BYTE_DOT
        and trailing_child.isa[CharClassNode]()
        and trailing_child[CharClassNode].kind == CHAR_ASCII_WHITESPACE
    )


def _is_bounded_line_gap_option[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (_analyze_is_bounded_line_gap_option(nodes, node_index))


def _analyze_is_bounded_line_gap_literal_alternation(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    var node = nodes[node_index]
    if not (node.isa[OrNode]()):
        return False
    var alternation = node[OrNode]
    if alternation.count == 0:
        return False
    for option in range(alternation.count):
        if not _analyze_is_bounded_line_gap_option(
            nodes, alternation.options[option]
        ):
            return False
    return True


def _is_bounded_line_gap_literal_alternation[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (
        _analyze_is_bounded_line_gap_literal_alternation(nodes, node_index)
    )


def _analyze_multiline_literal_edge_index(
    nodes: List[RegexNode], node_index: Int
) -> Int:
    """Return the shared literal in `(?m)^literal|literal$`, or -1."""
    var node = nodes[node_index]
    if not (node.isa[OrNode]()):
        return -1
    var alternation = node[OrNode]
    if not (alternation.count == 2):
        return -1
    var first_node = nodes[alternation.options[0]]
    var second_node = nodes[alternation.options[1]]
    if not (
        (first_node.isa[SequenceNode]() and second_node.isa[SequenceNode]())
    ):
        return -1
    var first = first_node[SequenceNode]
    var second = second_node[SequenceNode]
    if not (second.count == 2):
        return -1
    var second_literal = nodes[second.items[0]]
    var second_anchor = nodes[second.items[1]]
    if not (
        (
            second_literal.isa[LiteralNode]()
            and second_anchor.isa[ZeroWidthNode]()
        )
    ):
        return -1
    if second_anchor[ZeroWidthNode].kind != ASSERT_LINE_END:
        return -1
    if first.count == 2:
        var first_anchor = nodes[first.items[0]]
        var first_literal = nodes[first.items[1]]
        if (
            first_anchor.isa[ZeroWidthNode]()
            and first_literal.isa[LiteralNode]()
        ):
            if (
                first_anchor[ZeroWidthNode].kind == ASSERT_LINE_START
                and first_literal[LiteralNode].value
                == second_literal[LiteralNode].value
                and first_literal[LiteralNode].value.byte_length() > 0
            ):
                return first.items[1]
    if not (first.count == 3):
        return -1
    var empty = nodes[first.items[0]]
    var first_anchor = nodes[first.items[1]]
    var first_literal = nodes[first.items[2]]
    if not (
        (
            empty.isa[EmptyNode]()
            and first_anchor.isa[ZeroWidthNode]()
            and first_literal.isa[LiteralNode]()
        )
    ):
        return -1
    if (
        first_anchor[ZeroWidthNode].kind == ASSERT_LINE_START
        and first_literal[LiteralNode].value
        == second_literal[LiteralNode].value
        and first_literal[LiteralNode].value.byte_length() > 0
    ):
        return first.items[2]
    return -1


def _multiline_literal_edge_index[
    nodes: List[RegexNode], node_index: Int
]() -> Int:
    return comptime (_analyze_multiline_literal_edge_index(nodes, node_index))


def _analyze_is_multiline_literal_edge_alternation(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    return _analyze_multiline_literal_edge_index(nodes, node_index) >= 0


def _is_multiline_literal_edge_alternation[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (
        _analyze_is_multiline_literal_edge_alternation(nodes, node_index)
    )


def _analyze_is_bounded_prefix_literal_alternation(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Recognize `one-byte-class{m,n} (literal|...)`."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return False
    var sequence = node[SequenceNode]
    if not (sequence.count == 2):
        return False
    var prefix = nodes[sequence.items[0]]
    var suffix = nodes[sequence.items[1]]
    if not (prefix.isa[RepeatNode]() and suffix.isa[OrNode]()):
        return False
    var repeat = prefix[RepeatNode]
    return (
        repeat.maximum >= 0
        and _analyze_is_one_byte_class_node(nodes, repeat.child)
        and _analyze_all_literal_options(nodes, suffix[OrNode])
    )


def _is_bounded_prefix_literal_alternation[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (
        _analyze_is_bounded_prefix_literal_alternation(nodes, node_index)
    )


def _analyze_is_class_literal_alternation_with_suffix(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Recognize `([class]literal|...) [class]`."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return False
    var sequence = node[SequenceNode]
    if not (sequence.count == 2):
        return False
    var prefix = nodes[sequence.items[0]]
    if not (prefix.isa[OrNode]()):
        return False
    var alternation = prefix[OrNode]
    for i in range(alternation.count):
        var option = nodes[alternation.options[i]]
        if not (option.isa[SequenceNode]()):
            return False
        var option_sequence = option[SequenceNode]
        if not (option_sequence.count == 2):
            return False
        var literal = nodes[option_sequence.items[1]]
        if (
            not _analyze_is_one_byte_class_node(nodes, option_sequence.items[0])
            or not literal.isa[LiteralNode]()
            or literal[LiteralNode].value.byte_length() == 0
        ):
            return False
    return alternation.count > 0 and _analyze_is_one_byte_class_node(
        nodes, sequence.items[1]
    )


def _is_class_literal_alternation_with_suffix[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (
        _analyze_is_class_literal_alternation_with_suffix(nodes, node_index)
    )


def _analyze_is_one_byte_class_node(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    var node = nodes[node_index]
    if node.isa[CharClassNode]():
        return (
            node[CharClassNode].kind < CHAR_UNICODE_DOT
            or CHAR_UNICODE_DOTALL < node[CharClassNode].kind < 10
        )
    return node.isa[BracketClassNode]()


def _is_one_byte_class_node[nodes: List[RegexNode], node_index: Int]() -> Bool:
    return comptime (_analyze_is_one_byte_class_node(nodes, node_index))


def _analyze_nodes_are_disjoint(
    nodes: List[RegexNode], left_index: Int, right_index: Int
) -> Bool:
    for value in range(256):
        if not (_analyze_one_byte_atom_accepts(nodes, left_index, value)):
            continue
        if _analyze_one_byte_atom_accepts(nodes, right_index, value):
            return False
    return True


def _nodes_are_disjoint[
    nodes: List[RegexNode], left_index: Int, right_index: Int
]() -> Bool:
    return comptime (
        _analyze_nodes_are_disjoint(nodes, left_index, right_index)
    )


def _analyze_is_symmetric_bounded_delimited_sequence(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Recognize `D [^D]{m,n} C D` where `C` and `D` are disjoint."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return False
    var sequence = node[SequenceNode]
    if not (sequence.count == 4):
        return False
    var prefix_node = nodes[sequence.items[0]]
    var repeat_node = nodes[sequence.items[1]]
    var suffix_node = nodes[sequence.items[3]]
    if not (
        (
            prefix_node.isa[BracketClassNode]()
            and repeat_node.isa[RepeatNode]()
            and suffix_node.isa[BracketClassNode]()
        )
    ):
        return False
    var prefix = prefix_node[BracketClassNode]
    var repeat = repeat_node[RepeatNode]
    var repeat_child_node = nodes[repeat.child]
    var suffix = suffix_node[BracketClassNode]
    if not (repeat_child_node.isa[BracketClassNode]()):
        return False
    var repeat_child = repeat_child_node[BracketClassNode]
    return (
        not prefix.negated
        and repeat_child.negated
        and not suffix.negated
        and repeat.maximum >= 0
        and _same_bracket_ranges(prefix, repeat_child)
        and _same_bracket_ranges(prefix, suffix)
        and _analyze_is_one_byte_class_node(nodes, sequence.items[2])
        and _analyze_nodes_are_disjoint(
            nodes, sequence.items[0], sequence.items[2]
        )
    )


def _is_symmetric_bounded_delimited_sequence[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (
        _analyze_is_symmetric_bounded_delimited_sequence(nodes, node_index)
    )


def _is_exact_bracket_range[
    node: BracketClassNode
](low: Int, high: Int) -> Bool:
    return Bool(
        not node.negated
        and node.count == 1
        and node.lows[0] == low
        and node.highs[0] == high
    )


def _analyze_is_exact_bracket_range(
    node: BracketClassNode, low: Int, high: Int
) -> Bool:
    return Bool(
        not node.negated
        and node.count == 1
        and node.lows[0] == low
        and node.highs[0] == high
    )


def _analyze_is_exact_bracket_node_range(
    low: Int, high: Int, node: RegexNode
) -> Bool:
    if node.isa[BracketClassNode]():
        return _analyze_is_exact_bracket_range(
            node[BracketClassNode], low, high
        )
    return False


def _is_exact_bracket_node_range[
    low: Int, high: Int, node: RegexNode
]() -> Bool:
    return comptime (_analyze_is_exact_bracket_node_range(low, high, node))


def _analyze_is_bounded_capitalized_word_sequence(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Recognize `(?:[A-Z][a-z]+\\s*){m,n}`."""
    var node = nodes[node_index]
    if not (node.isa[RepeatNode]()):
        return False
    var outer = node[RepeatNode]
    var child_node = nodes[outer.child]
    if not (
        (
            outer.minimum > 0
            and outer.maximum >= outer.minimum
            and outer.greedy
            and child_node.isa[SequenceNode]()
        )
    ):
        return False
    var child = child_node[SequenceNode]
    if not (child.count == 3):
        return False
    var uppercase_node = nodes[child.items[0]]
    var lowercase_repeat_node = nodes[child.items[1]]
    var whitespace_repeat_node = nodes[child.items[2]]
    if not (
        (
            uppercase_node.isa[BracketClassNode]()
            and lowercase_repeat_node.isa[RepeatNode]()
            and whitespace_repeat_node.isa[RepeatNode]()
        )
    ):
        return False
    var uppercase = uppercase_node[BracketClassNode]
    var lowercase_repeat = lowercase_repeat_node[RepeatNode]
    var whitespace_repeat = whitespace_repeat_node[RepeatNode]
    var lowercase_node = nodes[lowercase_repeat.child]
    var whitespace_node = nodes[whitespace_repeat.child]
    if (
        lowercase_node.isa[BracketClassNode]()
        and whitespace_node.isa[CharClassNode]()
    ):
        return Bool(
            _analyze_is_exact_bracket_range(uppercase, ord("A"), ord("Z"))
            and _analyze_is_exact_bracket_range(
                lowercase_node[BracketClassNode], ord("a"), ord("z")
            )
            and lowercase_repeat.minimum == 1
            and lowercase_repeat.maximum == -1
            and lowercase_repeat.greedy
            and whitespace_repeat.minimum == 0
            and whitespace_repeat.maximum == -1
            and whitespace_repeat.greedy
            and whitespace_node[CharClassNode].kind == CHAR_ASCII_WHITESPACE
        )
    return False


def _is_bounded_capitalized_word_sequence[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (
        _analyze_is_bounded_capitalized_word_sequence(nodes, node_index)
    )


def _analyze_is_nested_run_then_disjoint_class(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Recognize `(byte_atom+)*class` with disjoint byte predicates."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return False
    var sequence = node[SequenceNode]
    if not (sequence.count == 2):
        return False
    var outer_node = nodes[sequence.items[0]]
    if not (outer_node.isa[RepeatNode]()):
        return False
    var outer = outer_node[RepeatNode]
    var inner_node = nodes[outer.child]
    if not (inner_node.isa[RepeatNode]()):
        return False
    var inner = inner_node[RepeatNode]
    if not (
        outer.minimum == 0
        and outer.maximum == -1
        and outer.greedy
        and inner.minimum == 1
        and inner.maximum == -1
        and inner.greedy
        and _analyze_is_one_byte_class_node(nodes, sequence.items[1])
    ):
        return False
    var atom = nodes[inner.child]
    if atom.isa[LiteralNode]():
        var literal = atom[LiteralNode]
        if literal.value.byte_length() == 1:
            return not _analyze_one_byte_atom_accepts(
                nodes, sequence.items[1], Int(literal.value.as_bytes()[0])
            )
        return False
    if _analyze_is_one_byte_class_node(nodes, inner.child):
        return _analyze_nodes_are_disjoint(
            nodes, inner.child, sequence.items[1]
        )
    return False


def _is_nested_run_then_disjoint_class[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (
        _analyze_is_nested_run_then_disjoint_class(nodes, node_index)
    )


def _analyze_is_end_assertion_node(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    var node = nodes[node_index]
    if node.isa[ZeroWidthNode]():
        return node[ZeroWidthNode].kind == ASSERT_INPUT_END
    return False


def _is_end_assertion_node[nodes: List[RegexNode], node_index: Int]() -> Bool:
    return comptime (_analyze_is_end_assertion_node(nodes, node_index))


def _analyze_is_start_assertion_node(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    var node = nodes[node_index]
    if node.isa[ZeroWidthNode]():
        return node[ZeroWidthNode].kind == ASSERT_INPUT_START
    return False


def _is_start_assertion_node[nodes: List[RegexNode], node_index: Int]() -> Bool:
    return comptime (_analyze_is_start_assertion_node(nodes, node_index))


def _analyze_simple_infix_literal_item_from(
    nodes: List[RegexNode], sequence: SequenceNode, item: Int, found: Int
) -> Int:
    if not (item != sequence.count):
        return found
    var node_index = sequence.items[item]
    var node = nodes[node_index]
    if node.isa[LiteralNode]():
        if node[LiteralNode].value.byte_length() == 0:
            return -1
        if found < 0 or (
            node[LiteralNode].value.byte_length()
            > nodes[sequence.items[found]][LiteralNode].value.byte_length()
        ):
            return _analyze_simple_infix_literal_item_from(
                nodes, sequence, item + 1, item
            )
        return _analyze_simple_infix_literal_item_from(
            nodes, sequence, item + 1, found
        )
    elif node.isa[RepeatNode]():
        if not _analyze_is_one_byte_class_node(nodes, node[RepeatNode].child):
            return -1
        var repeat_child = nodes[node[RepeatNode].child]
        if repeat_child.isa[CharClassNode]():
            if repeat_child[CharClassNode].kind == CHAR_BYTE_DOT:
                return -1
    elif not (
        node.isa[EmptyNode]()
        or node.isa[ZeroWidthNode]()
        or _analyze_is_one_byte_class_node(nodes, node_index)
    ):
        return -1
    return _analyze_simple_infix_literal_item_from(
        nodes, sequence, item + 1, found
    )


def _simple_infix_literal_item_from[
    nodes: List[RegexNode], sequence: SequenceNode, item: Int, found: Int
]() -> Int:
    return comptime (
        _analyze_simple_infix_literal_item_from(nodes, sequence, item, found)
    )


def _analyze_simple_infix_literal_item_for_root(
    nodes: List[RegexNode], node_index: Int
) -> Int:
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return -1
    var sequence = node[SequenceNode]
    var item = _analyze_simple_infix_literal_item_from(nodes, sequence, 0, -1)
    if item < 0:
        return -1
    # If a greedy prefix accepts the literal's first byte and nothing
    # follows the literal, the regex must choose the last viable literal
    # in that run. A first-candidate prefilter would change the span.
    if item == sequence.count - 1 and item > 0:
        var previous = nodes[sequence.items[item - 1]]
        if previous.isa[RepeatNode]():
            var repeat = previous[RepeatNode]
            var literal = nodes[sequence.items[item]][LiteralNode]
            var first = Int(literal.value.as_bytes()[0])
            if _analyze_one_byte_atom_accepts(nodes, repeat.child, first):
                return -1
    return item


def _simple_infix_literal_item_for_root[
    nodes: List[RegexNode], node_index: Int
]() -> Int:
    return comptime (
        _analyze_simple_infix_literal_item_for_root(nodes, node_index)
    )


def _analyze_simple_class_anchor_item_from(
    nodes: List[RegexNode], sequence: SequenceNode, item: Int, best: Int
) -> Int:
    if not (item != sequence.count):
        return best
    var node_index = sequence.items[item]
    var node = nodes[node_index]
    if _analyze_is_one_byte_class_node(nodes, node_index):
        if best < 0 or (
            _analyze_one_byte_node_coverage(nodes, node_index)
            < _analyze_one_byte_node_coverage(nodes, sequence.items[best])
        ):
            return _analyze_simple_class_anchor_item_from(
                nodes, sequence, item + 1, item
            )
    elif node.isa[RepeatNode]():
        if not _analyze_is_one_byte_class_node(nodes, node[RepeatNode].child):
            return -1
    elif node.isa[LiteralNode]():
        if node[LiteralNode].value.byte_length() == 0:
            return -1
    elif not (node.isa[EmptyNode]() or node.isa[ZeroWidthNode]()):
        return -1
    return _analyze_simple_class_anchor_item_from(
        nodes, sequence, item + 1, best
    )


def _simple_class_anchor_item_from[
    nodes: List[RegexNode], sequence: SequenceNode, item: Int, best: Int
]() -> Int:
    return comptime (
        _analyze_simple_class_anchor_item_from(nodes, sequence, item, best)
    )


def _analyze_simple_class_anchor_item_for_root(
    nodes: List[RegexNode], node_index: Int
) -> Int:
    """Select a required direct byte class in a simple byte sequence."""
    var node = nodes[node_index]
    if node.isa[SequenceNode]():
        return _analyze_simple_class_anchor_item_from(
            nodes, node[SequenceNode], 0, -1
        )
    return -1


def _simple_class_anchor_item_for_root[
    nodes: List[RegexNode], node_index: Int
]() -> Int:
    return comptime (
        _analyze_simple_class_anchor_item_for_root(nodes, node_index)
    )


def _analyze_leading_repeat_literal_item(
    nodes: List[RegexNode], node_index: Int, require_disjoint: Bool = True
) -> Int:
    """Return the mandatory literal after a leading one-byte repeat."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return -1
    var sequence = node[SequenceNode]
    if not (sequence.count >= 2):
        return -1
    var repeat_node = nodes[sequence.items[0]]
    var literal_node = nodes[sequence.items[1]]
    if not (
        (repeat_node.isa[RepeatNode]() and literal_node.isa[LiteralNode]())
    ):
        return -1
    var repeat = repeat_node[RepeatNode]
    var literal = literal_node[LiteralNode]
    if (
        repeat.minimum > 0
        and _analyze_is_one_byte_class_node(nodes, repeat.child)
        and literal.value.byte_length() > 0
        and (
            not require_disjoint
            or not _analyze_literal_bytes_all_accepted_by_node(
                nodes, repeat.child, literal.value, 0
            )
        )
    ):
        return 1
    return -1


def _leading_repeat_literal_item[
    nodes: List[RegexNode], node_index: Int, require_disjoint: Bool = True
]() -> Int:
    return comptime (
        _analyze_leading_repeat_literal_item(
            nodes, node_index, require_disjoint
        )
    )


def _analyze_literal_bytes_all_accepted_by_node(
    nodes: List[RegexNode], node_index: Int, literal: String, position: Int
) -> Bool:
    """Return whether every literal byte belongs to one byte predicate."""
    if not (position != literal.byte_length()):
        return True
    if not _analyze_one_byte_atom_accepts(
        nodes, node_index, Int(literal.as_bytes()[position])
    ):
        return False
    return _analyze_literal_bytes_all_accepted_by_node(
        nodes, node_index, literal, position + 1
    )


def _literal_bytes_all_accepted_by_node[
    nodes: List[RegexNode], node_index: Int, literal: String, position: Int
]() -> Bool:
    return comptime (
        _analyze_literal_bytes_all_accepted_by_node(
            nodes, node_index, literal, position
        )
    )


def _analyze_is_reverse_suffix_class_sequence(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Recognize `one-byte literal class* one-byte` sequences."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return False
    var sequence = node[SequenceNode]
    if not (sequence.count == 4):
        return False
    var middle = nodes[sequence.items[2]]
    var literal = nodes[sequence.items[1]]
    if not (middle.isa[RepeatNode]() and literal.isa[LiteralNode]()):
        return False
    var repeat = middle[RepeatNode]
    return (
        repeat.maximum == -1
        and _analyze_is_one_byte_class_node(nodes, sequence.items[0])
        and _analyze_is_one_byte_class_node(nodes, repeat.child)
        and _analyze_is_one_byte_class_node(nodes, sequence.items[3])
        and literal[LiteralNode].value.byte_length() > 0
    )


def _is_reverse_suffix_class_sequence[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (
        _analyze_is_reverse_suffix_class_sequence(nodes, node_index)
    )


def _analyze_unbounded_char_repeat_kind(
    nodes: List[RegexNode], node_index: Int, minimum: Int
) -> Int:
    """Return the repeated character-class kind, or -1."""
    var node = nodes[node_index]
    if not (node.isa[RepeatNode]()):
        return -1
    var repeat = node[RepeatNode]
    if not (repeat.minimum == minimum and repeat.maximum == -1):
        return -1
    var child = nodes[repeat.child]
    if child.isa[CharClassNode]():
        return child[CharClassNode].kind
    return -1


def _unbounded_char_repeat_kind[
    nodes: List[RegexNode], node_index: Int, minimum: Int
]() -> Int:
    return comptime (
        _analyze_unbounded_char_repeat_kind(nodes, node_index, minimum)
    )


def _analyze_is_zero_or_more_dot(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    return (
        _analyze_unbounded_char_repeat_kind(nodes, node_index, 0)
        == CHAR_BYTE_DOT
    )


def _is_zero_or_more_dot[nodes: List[RegexNode], node_index: Int]() -> Bool:
    return comptime (_analyze_is_zero_or_more_dot(nodes, node_index))


def _analyze_is_zero_or_more_dotall(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    var kind = _analyze_unbounded_char_repeat_kind(nodes, node_index, 0)
    return kind == CHAR_BYTE_DOTALL or kind == CHAR_UNICODE_DOTALL


def _is_zero_or_more_dotall[nodes: List[RegexNode], node_index: Int]() -> Bool:
    return comptime (_analyze_is_zero_or_more_dotall(nodes, node_index))


def _analyze_is_whole_input_dotall_star(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Recognize a bare `(?s).*`, allowing an inline-flag empty node."""
    if _analyze_is_zero_or_more_dotall(nodes, node_index):
        return True
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return False
    var sequence = node[SequenceNode]
    if not (sequence.count == 2):
        return False
    if nodes[sequence.items[0]].isa[EmptyNode]():
        return _analyze_is_zero_or_more_dotall(nodes, sequence.items[1])
    return False


def _is_whole_input_dotall_star[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (_analyze_is_whole_input_dotall_star(nodes, node_index))


def _analyze_unicode_dot_kind(nodes: List[RegexNode], node_index: Int) -> Int:
    """Return the Unicode dot class kind, or -1 for any other atom."""
    var node = nodes[node_index]
    if node.isa[CharClassNode]():
        var kind = node[CharClassNode].kind
        if kind == CHAR_UNICODE_DOT or kind == CHAR_UNICODE_DOTALL:
            return kind
        return -1
    if not (node.isa[SequenceNode]()):
        return -1
    var sequence = node[SequenceNode]
    if not (sequence.count == 2):
        return -1
    if nodes[sequence.items[0]].isa[EmptyNode]():
        return _analyze_unicode_dot_kind(nodes, sequence.items[1])
    return -1


def _unicode_dot_kind[nodes: List[RegexNode], node_index: Int]() -> Int:
    return comptime (_analyze_unicode_dot_kind(nodes, node_index))


def _analyze_is_unicode_dotall_plus(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    var node = nodes[node_index]
    var kind = _analyze_unbounded_char_repeat_kind(nodes, node_index, 1)
    if kind >= 0:
        return kind == CHAR_UNICODE_DOTALL
    if not (node.isa[SequenceNode]()):
        return False
    var sequence = node[SequenceNode]
    if not (sequence.count == 2):
        return False
    if nodes[sequence.items[0]].isa[EmptyNode]():
        return _analyze_is_unicode_dotall_plus(nodes, sequence.items[1])
    return False


def _is_unicode_dotall_plus[nodes: List[RegexNode], node_index: Int]() -> Bool:
    return comptime (_analyze_is_unicode_dotall_plus(nodes, node_index))


@inline(.always)
def _count_unicode_dot[
    exclude_newline: Bool, sum_spans: Bool
](text: StringSpan) -> Int:
    """Count Unicode dot matches or spans with native-width SIMD blocks."""
    var length = text.byte_length()
    var pointer = text.unsafe_ptr()
    var total = 0

    def count_block[width: Int](offset: Int, evl: Int) {mut}:
        var lanes = iota[DType.uint8, width]()
        var active = lanes.lt(UInt8(evl))
        var values: SIMD[.uint8, width]
        if evl == width:
            values = pointer.unsafe_load[width=width, alignment=1](offset)
        else:
            values = masked_load[width, alignment=1](
                pointer.unsafe_offset(offset),
                active,
                SIMD[.uint8, width](0),
            )
        comptime if sum_spans:
            comptime if exclude_newline:
                var newlines = values.eq(UInt8(ord("\n"))) & active
                total += evl - newlines.reduce_bit_count()
            else:
                total += evl
        else:
            var continuation = (values & 0xC0).eq(0x80)
            var leading = (
                continuation ^ SIMD[.bool, width](fill=True)
            ) & active
            comptime if exclude_newline:
                leading &= values.ne(UInt8(ord("\n")))
            total += leading.reduce_bit_count()

    vectorize[CLASS_SIMD_WIDTH, unroll_factor=2](length, count_block)
    return total


def _analyze_is_multiline_whole_line_sequence(
    nodes: List[RegexNode], sequence: SequenceNode, offset: Int
) -> Bool:
    var start = nodes[sequence.items[offset]]
    var repeat_node = nodes[sequence.items[offset + 1]]
    var end = nodes[sequence.items[offset + 2]]
    if not (
        (
            start.isa[ZeroWidthNode]()
            and repeat_node.isa[RepeatNode]()
            and end.isa[ZeroWidthNode]()
        )
    ):
        return False
    var repeat = repeat_node[RepeatNode]
    var child = nodes[repeat.child]
    if child.isa[CharClassNode]():
        return Bool(
            start[ZeroWidthNode].kind == ASSERT_LINE_START
            and repeat.minimum == 0
            and repeat.maximum == -1
            and child[CharClassNode].kind == CHAR_BYTE_DOT
            and end[ZeroWidthNode].kind == ASSERT_LINE_END
        )
    return False


def _is_multiline_whole_line_sequence[
    nodes: List[RegexNode], sequence: SequenceNode, offset: Int
]() -> Bool:
    return comptime (
        _analyze_is_multiline_whole_line_sequence(nodes, sequence, offset)
    )


def _analyze_is_multiline_whole_line(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Recognize `(?m)^.*$`, whose search result is always true."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return False
    var sequence = node[SequenceNode]
    if sequence.count == 3:
        return _analyze_is_multiline_whole_line_sequence(nodes, sequence, 0)
    if not (sequence.count == 4):
        return False
    if nodes[sequence.items[0]].isa[EmptyNode]():
        return _analyze_is_multiline_whole_line_sequence(nodes, sequence, 1)
    return False


def _is_multiline_whole_line[nodes: List[RegexNode], node_index: Int]() -> Bool:
    return comptime (_analyze_is_multiline_whole_line(nodes, node_index))


def _analyze_is_anchored_prefix_delimited_line_at(
    nodes: List[RegexNode], node_index: Int, offset: Int
) -> Bool:
    var sequence = nodes[node_index][SequenceNode]
    var start = nodes[sequence.items[0]]
    var prefix_node = nodes[sequence.items[1 + offset]]
    var body_node = nodes[sequence.items[3 + offset]]
    var end = nodes[sequence.items[5 + offset]]
    if not (
        (
            start.isa[ZeroWidthNode]()
            and start[ZeroWidthNode].kind == ASSERT_INPUT_START
            and prefix_node.isa[RepeatNode]()
            and body_node.isa[RepeatNode]()
            and end.isa[ZeroWidthNode]()
            and end[ZeroWidthNode].kind == ASSERT_INPUT_END
        )
    ):
        return False
    var prefix = prefix_node[RepeatNode]
    var body = body_node[RepeatNode]
    var body_child = nodes[body.child]
    return (
        prefix.minimum == 0
        and prefix.maximum < 0
        and prefix.greedy
        and _analyze_is_one_byte_class_node(nodes, prefix.child)
        and _analyze_is_one_byte_class_node(nodes, sequence.items[2 + offset])
        and _analyze_is_one_byte_class_node(nodes, sequence.items[4 + offset])
        and _analyze_nodes_are_disjoint(
            nodes, prefix.child, sequence.items[2 + offset]
        )
        and body.minimum == 0
        and body.maximum < 0
        and body.greedy
        and body_child.isa[CharClassNode]()
        and (
            body_child[CharClassNode].kind == CHAR_BYTE_DOT
            or body_child[CharClassNode].kind == CHAR_UNICODE_DOT
        )
    )


def _is_anchored_prefix_delimited_line_at[
    nodes: List[RegexNode], node_index: Int, offset: Int
]() -> Bool:
    return comptime (
        _analyze_is_anchored_prefix_delimited_line_at(nodes, node_index, offset)
    )


def _analyze_anchored_prefix_delimited_line_offset(
    nodes: List[RegexNode], node_index: Int
) -> Int:
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return -1
    var sequence = node[SequenceNode]
    if sequence.count == 6:
        return 0 if _analyze_is_anchored_prefix_delimited_line_at(
            nodes, node_index, 0
        ) else -1
    elif sequence.count == 7 and nodes[sequence.items[1]].isa[EmptyNode]():
        return 1 if _analyze_is_anchored_prefix_delimited_line_at(
            nodes, node_index, 1
        ) else -1
    return -1


def _anchored_prefix_delimited_line_offset[
    nodes: List[RegexNode], node_index: Int
]() -> Int:
    return comptime (
        _analyze_anchored_prefix_delimited_line_offset(nodes, node_index)
    )


def _analyze_is_anchored_prefix_delimited_line(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Recognize `^ prefix* open dot* close $` for grep line scans."""
    return (
        _analyze_anchored_prefix_delimited_line_offset(nodes, node_index) >= 0
    )


def _is_anchored_prefix_delimited_line[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (
        _analyze_is_anchored_prefix_delimited_line(nodes, node_index)
    )


def _analyze_is_adjacent_dot_stars_around_literal(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Recognize `.*.*literal.*` for linear line-oriented execution."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return False
    var sequence = node[SequenceNode]
    if not (sequence.count == 4):
        return False
    var literal = nodes[sequence.items[2]]
    return (
        _analyze_is_zero_or_more_dot(nodes, sequence.items[0])
        and _analyze_is_zero_or_more_dot(nodes, sequence.items[1])
        and literal.isa[LiteralNode]()
        and literal[LiteralNode].value.byte_length() > 0
        and _analyze_is_zero_or_more_dot(nodes, sequence.items[3])
    )


def _is_adjacent_dot_stars_around_literal[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (
        _analyze_is_adjacent_dot_stars_around_literal(nodes, node_index)
    )


def _analyze_is_greedy_dot_complement_alternation(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Recognize greedy `.*[^class]|[class]` byte alternations."""
    var node = nodes[node_index]
    if not (node.isa[OrNode]()):
        return False
    var alternation = node[OrNode]
    if not (alternation.count == 2):
        return False
    var first_node = nodes[alternation.options[0]]
    var fallback_node = nodes[alternation.options[1]]
    if not (
        (
            first_node.isa[SequenceNode]()
            and fallback_node.isa[BracketClassNode]()
        )
    ):
        return False
    var first = first_node[SequenceNode]
    var fallback = fallback_node[BracketClassNode]
    if not (first.count == 2):
        return False
    var repeat_node = nodes[first.items[0]]
    var terminal_node = nodes[first.items[1]]
    if not (
        (
            repeat_node.isa[RepeatNode]()
            and terminal_node.isa[BracketClassNode]()
        )
    ):
        return False
    var repeat = repeat_node[RepeatNode]
    var terminal = terminal_node[BracketClassNode]
    return Bool(
        _analyze_is_zero_or_more_dot(nodes, first.items[0])
        and repeat.greedy
        and terminal.negated
        and not fallback.negated
        and _same_bracket_ranges(terminal, fallback)
        and _runtime_bracket_accepts(terminal, ord("\n"))
    )


def _is_greedy_dot_complement_alternation[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (
        _analyze_is_greedy_dot_complement_alternation(nodes, node_index)
    )


def _analyze_prefixed_nested_dot_literal_index(
    nodes: List[RegexNode], node_index: Int
) -> Int:
    """Return `L` for `required nullable nullable (nullable .* (.*L.*))`."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return -1
    var root = node[SequenceNode]
    if not (root.count == 4):
        return -1
    var prefix_node = nodes[root.items[0]]
    var nullable_one_node = nodes[root.items[1]]
    var nullable_two_node = nodes[root.items[2]]
    var tail_node = nodes[root.items[3]]
    if not (
        (
            prefix_node.isa[RepeatNode]()
            and nullable_one_node.isa[RepeatNode]()
            and nullable_two_node.isa[RepeatNode]()
            and tail_node.isa[SequenceNode]()
        )
    ):
        return -1
    var prefix = prefix_node[RepeatNode]
    var nullable_one = nullable_one_node[RepeatNode]
    var nullable_two = nullable_two_node[RepeatNode]
    var tail = tail_node[SequenceNode]
    if not (
        (
            prefix.minimum > 0
            and nullable_one.minimum == 0
            and nullable_two.minimum == 0
            and tail.count == 3
        )
    ):
        return -1
    var decoration_node = nodes[tail.items[0]]
    var core_node = nodes[tail.items[2]]
    if not (
        (decoration_node.isa[RepeatNode]() and core_node.isa[SequenceNode]())
    ):
        return -1
    var decoration = decoration_node[RepeatNode]
    var core = core_node[SequenceNode]
    if not (decoration.minimum == 0 and core.count == 3):
        return -1
    var literal_node = nodes[core.items[1]]
    if not (literal_node.isa[LiteralNode]()):
        return -1
    var literal = literal_node[LiteralNode]
    if (
        _analyze_is_zero_or_more_dot(nodes, tail.items[1])
        and _analyze_is_zero_or_more_dot(nodes, core.items[0])
        and _analyze_is_zero_or_more_dot(nodes, core.items[2])
        and literal.value.byte_length() > 0
    ):
        return core.items[1]
    return -1


def _prefixed_nested_dot_literal_index[
    nodes: List[RegexNode], node_index: Int
]() -> Int:
    return comptime (
        _analyze_prefixed_nested_dot_literal_index(nodes, node_index)
    )


def _analyze_is_repeated_lazy_dot_delimiter_suffix(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Recognize `(.*?D){n}S` with one-byte literal `D` and `S`."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return False
    var root = node[SequenceNode]
    if not (root.count == 2):
        return False
    var repeated_node = nodes[root.items[0]]
    var suffix_node = nodes[root.items[1]]
    if not (
        (repeated_node.isa[RepeatNode]() and suffix_node.isa[LiteralNode]())
    ):
        return False
    var repeated = repeated_node[RepeatNode]
    var child_node = nodes[repeated.child]
    var suffix = suffix_node[LiteralNode]
    if not (
        (
            repeated.minimum > 0
            and repeated.minimum == repeated.maximum
            and child_node.isa[SequenceNode]()
            and suffix.value.byte_length() == 1
        )
    ):
        return False
    var child = child_node[SequenceNode]
    if not (child.count == 2):
        return False
    var dot_node = nodes[child.items[0]]
    var delimiter_node = nodes[child.items[1]]
    if not ((dot_node.isa[RepeatNode]() and delimiter_node.isa[LiteralNode]())):
        return False
    var dot = dot_node[RepeatNode]
    var delimiter = delimiter_node[LiteralNode]
    var dot_child = nodes[dot.child]
    if not dot_child.isa[CharClassNode]():
        return False
    return Bool(
        dot.minimum == 0
        and dot.maximum == -1
        and not dot.greedy
        and dot_child[CharClassNode].kind == CHAR_BYTE_DOT
        and delimiter.value.byte_length() == 1
    )


def _is_repeated_lazy_dot_delimiter_suffix[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (
        _analyze_is_repeated_lazy_dot_delimiter_suffix(nodes, node_index)
    )


@fieldwise_init
struct _TwoDelimiterBracketRunsPlan(TrivialRegisterPassable):
    var first_delimiter_index: Int
    var left_child: Int
    var middle_child: Int
    var left_minimum: Int
    var middle_minimum: Int
    var second_byte: Int


def _analyze_two_delimiter_bracket_runs_plan(
    nodes: List[RegexNode], node_index: Int
) -> Optional[_TwoDelimiterBracketRunsPlan]:
    """Extract the pieces of `A+D B+D+` when all runs are byte brackets."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return None
    var sequence = node[SequenceNode]
    if not (sequence.count == 5):
        return None
    var left_node = nodes[sequence.items[0]]
    var first_delimiter_node = nodes[sequence.items[1]]
    var middle_node = nodes[sequence.items[2]]
    var second_delimiter_node = nodes[sequence.items[3]]
    var right_node = nodes[sequence.items[4]]
    if not (
        (
            left_node.isa[RepeatNode]()
            and first_delimiter_node.isa[LiteralNode]()
            and middle_node.isa[RepeatNode]()
            and second_delimiter_node.isa[LiteralNode]()
            and right_node.isa[RepeatNode]()
        )
    ):
        return None
    var left = left_node[RepeatNode]
    var middle = middle_node[RepeatNode]
    var right = right_node[RepeatNode]
    var first_delimiter = first_delimiter_node[LiteralNode]
    var second_delimiter = second_delimiter_node[LiteralNode]
    var left_child = nodes[left.child]
    var middle_child = nodes[middle.child]
    var right_child = nodes[right.child]
    if not (
        (
            left_child.isa[BracketClassNode]()
            and middle_child.isa[BracketClassNode]()
            and right_child.isa[BracketClassNode]()
        )
    ):
        return None
    var middle_bracket = middle_child[BracketClassNode]
    var right_bracket = right_child[BracketClassNode]
    if (
        left.minimum == 1
        and left.maximum == -1
        and left.greedy
        and middle.minimum == 1
        and middle.maximum == -1
        and middle.greedy
        and right.minimum == 1
        and right.maximum == -1
        and right.greedy
        and first_delimiter.value.byte_length() == 1
        and second_delimiter.value.byte_length() == 1
        and middle_bracket.negated == right_bracket.negated
        and _same_bracket_ranges(middle_bracket, right_bracket)
    ):
        return _TwoDelimiterBracketRunsPlan(
            first_delimiter_index=sequence.items[1],
            left_child=left.child,
            middle_child=middle.child,
            left_minimum=left.minimum,
            middle_minimum=middle.minimum,
            second_byte=Int(second_delimiter.value.as_bytes()[0]),
        )
    return None


def _two_delimiter_bracket_runs_plan[
    nodes: List[RegexNode], node_index: Int
]() -> Optional[_TwoDelimiterBracketRunsPlan]:
    return comptime (
        _analyze_two_delimiter_bracket_runs_plan(nodes, node_index)
    )


def _analyze_is_leading_class_literal_search(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    """Recognize `class* literal ($|.*)` for reverse-prefix matching."""
    var node = nodes[node_index]
    if not (node.isa[SequenceNode]()):
        return False
    var sequence = node[SequenceNode]
    if not (sequence.count == 3):
        return False
    var prefix = nodes[sequence.items[0]]
    var middle = nodes[sequence.items[1]]
    if not (prefix.isa[RepeatNode]() and middle.isa[LiteralNode]()):
        return False
    var repeat = prefix[RepeatNode]
    if middle[LiteralNode].value.byte_length() > 0:
        return (
            repeat.maximum == -1
            and _analyze_is_one_byte_class_node(nodes, repeat.child)
        ) and (
            _analyze_is_end_assertion_node(nodes, sequence.items[2])
            or _analyze_is_zero_or_more_dot(nodes, sequence.items[2])
        )
    return False


def _is_leading_class_literal_search[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (
        _analyze_is_leading_class_literal_search(nodes, node_index)
    )


@inline(.always)
def _one_byte_atom_accepts[
    nodes: List[RegexNode], node_index: Int
](value: Int) -> Bool:
    comptime node = nodes[node_index]
    comptime if node.isa[LiteralNode]():
        return value == Int(node[LiteralNode].value.as_bytes()[0])
    elif node.isa[CharClassNode]():
        return _accepts_class[node[CharClassNode].kind](value)
    else:
        return _bracket_accepts[node[BracketClassNode]](value)


def _analyze_one_byte_atom_accepts(
    nodes: List[RegexNode], node_index: Int, value: Int
) -> Bool:
    var node = nodes[node_index]
    if node.isa[LiteralNode]():
        return value == Int(node[LiteralNode].value.as_bytes()[0])
    elif node.isa[CharClassNode]():
        return _analyze_accepts_class(node[CharClassNode].kind, value)
    else:
        return _runtime_bracket_accepts(node[BracketClassNode], value)


@inline(.always)
def _bounded_repeat_byte_accepts[
    nodes: List[RegexNode], node_index: Int
](value: Int) -> Bool:
    """Use a single folded range test for the common `[A-Za-z]` class."""
    comptime node = nodes[node_index]
    comptime if node.isa[BracketClassNode]():
        comptime if _is_ascii_letters[node[BracketClassNode]]():
            var folded = value | 0x20
            return ord("a") <= folded <= ord("z")
    return _one_byte_atom_accepts[nodes, node_index](value)


@inline(.always)
def _fixed_repeat_mask[
    nodes: List[RegexNode],
    repeat: RepeatNode,
    width: Int,
    repetition: Int,
    pattern_offset: Int,
](text: StringSpan, block_start: Int) -> SIMD[.bool, width]:
    comptime guard repetition != repeat.minimum else:
        return SIMD[.bool, width](fill=True)
    comptime child_width = _fixed_node_width[nodes, repeat.child]()
    return _fixed_node_mask[
        nodes,
        repeat.child,
        width,
        pattern_offset + repetition * child_width,
    ](text, block_start) & _fixed_repeat_mask[
        nodes,
        repeat,
        width,
        repetition + 1,
        pattern_offset,
    ](
        text, block_start
    )


@inline(.always)
def _fixed_sequence_mask[
    nodes: List[RegexNode],
    sequence: SequenceNode,
    width: Int,
    item: Int,
    pattern_offset: Int,
](text: StringSpan, block_start: Int) -> SIMD[.bool, width]:
    comptime guard item != sequence.count else:
        return SIMD[.bool, width](fill=True)
    comptime child = sequence.items[item]
    comptime child_width = _fixed_node_width[nodes, child]()
    return _fixed_node_mask[nodes, child, width, pattern_offset](
        text, block_start
    ) & _fixed_sequence_mask[
        nodes,
        sequence,
        width,
        item + 1,
        pattern_offset + child_width,
    ](
        text, block_start
    )


@inline(.always)
def _fixed_node_mask[
    nodes: List[RegexNode], node_index: Int, width: Int, pattern_offset: Int
](text: StringSpan, block_start: Int) -> SIMD[.bool, width]:
    """Evaluate `width` fixed-width match starts in parallel."""
    comptime node = nodes[node_index]
    comptime match node:
        case .Empty(_):
            return SIMD[.bool, width](fill=True)
        case .ZeroWidth(_):
            return SIMD[.bool, width](fill=False)
        case .Literal(literal):
            var matched = SIMD[.bool, width](fill=True)
            comptime for i in range(literal.value.byte_length()):
                var values = text.unsafe_ptr().unsafe_load[
                    width=width, alignment=1
                ](block_start + pattern_offset + i)
                comptime expected = literal.value.as_bytes()[i]
                matched &= values.eq(expected)
            return matched
        case .CharClass(char_class):
            var values = text.unsafe_ptr().unsafe_load[
                width=width, alignment=1
            ](block_start + pattern_offset)
            return _class_mask[char_class.kind, width](values)
        case .BracketClass(bracket):
            var values = text.unsafe_ptr().unsafe_load[
                width=width, alignment=1
            ](block_start + pattern_offset)
            return _bracket_mask[bracket, width](values)
        case .Or(alternation):
            var matched = SIMD[.bool, width](fill=False)
            comptime for i in range(alternation.count):
                matched |= _fixed_node_mask[
                    nodes, alternation.options[i], width, pattern_offset
                ](text, block_start)
            return matched
        case .Repeat(repeat):
            return _fixed_repeat_mask[nodes, repeat, width, 0, pattern_offset](
                text, block_start
            )
        case .Sequence(sequence):
            return _fixed_sequence_mask[
                nodes, sequence, width, 0, pattern_offset
            ](text, block_start)
        case .Capture(capture):
            return _fixed_node_mask[
                nodes, capture.child, width, pattern_offset
            ](text, block_start)


@inline(.always)
def _fixed_sequence_offset_mask[
    nodes: List[RegexNode],
    sequence: SequenceNode,
    width: Int,
    item: Int,
    target: Int,
](text: StringSpan, block_start: Int) -> SIMD[.bool, width]:
    comptime child = sequence.items[item]
    comptime child_width = _fixed_node_width[nodes, child]()
    comptime if target < child_width:
        return _fixed_offset_mask[nodes, child, width, target](
            text, block_start
        )
    return _fixed_sequence_offset_mask[
        nodes, sequence, width, item + 1, target - child_width
    ](text, block_start + child_width)


@inline(.always)
def _fixed_offset_mask[
    nodes: List[RegexNode], node_index: Int, width: Int, target: Int
](text: StringSpan, block_start: Int) -> SIMD[.bool, width]:
    """Evaluate one byte predicate at a fixed offset for many starts."""
    comptime node = nodes[node_index]
    comptime match node:
        case .Literal(literal):
            var values = text.unsafe_ptr().unsafe_load[
                width=width, alignment=1
            ](block_start + target)
            return values.eq(literal.value.as_bytes()[target])
        case .CharClass(char_class):
            var values = text.unsafe_ptr().unsafe_load[
                width=width, alignment=1
            ](block_start)
            return _class_mask[char_class.kind, width](values)
        case .BracketClass(bracket):
            var values = text.unsafe_ptr().unsafe_load[
                width=width, alignment=1
            ](block_start)
            return _bracket_mask[bracket, width](values)
        case .Or(alternation):
            var accepted = SIMD[.bool, width](fill=False)
            comptime for i in range(alternation.count):
                accepted |= _fixed_offset_mask[
                    nodes, alternation.options[i], width, target
                ](text, block_start)
            return accepted
        case .Repeat(repeat):
            comptime child_width = _fixed_node_width[nodes, repeat.child]()
            return _fixed_offset_mask[
                nodes, repeat.child, width, target % child_width
            ](text, block_start + target - target % child_width)
        case .Sequence(sequence):
            return _fixed_sequence_offset_mask[
                nodes, sequence, width, 0, target
            ](text, block_start)
        case .Capture(capture):
            return _fixed_offset_mask[nodes, capture.child, width, target](
                text, block_start
            )
        case .Empty(_) | .ZeroWidth(_):
            return SIMD[.bool, width](fill=False)


def _offset_coverage(
    nodes: List[RegexNode], node_index: Int, target: Int
) -> Int:
    """Score one fixed offset without generating a traversal per offset."""
    ref node = nodes[node_index]
    match node:
        case .Literal(_):
            return 1
        case .CharClass(_) | .BracketClass(_):
            return _byte_node_coverage(nodes, node_index)
        case .Or(ref alternation):
            var coverage = 257
            for i in range(alternation.count):
                coverage = min(
                    coverage,
                    _offset_coverage(nodes, alternation.options[i], target),
                )
            return coverage
        case .Repeat(ref repeat):
            var child_width = _semantic_fixed_width(nodes, repeat.child, False)
            return _offset_coverage(nodes, repeat.child, target % child_width)
        case .Sequence(ref sequence):
            var remaining = target
            for i in range(sequence.count):
                var child = sequence.items[i]
                var child_width = _semantic_fixed_width(nodes, child, False)
                if remaining < child_width:
                    return _offset_coverage(nodes, child, remaining)
                remaining -= child_width
            return 257
        case .Capture(ref capture):
            return _offset_coverage(nodes, capture.child, target)
        case .Empty(_) | .ZeroWidth(_):
            return 257


def _analyze_fixed_offset_coverage(
    nodes: List[RegexNode], node_index: Int, target: Int
) -> Int:
    """Return the accepted-byte count for one fixed expression offset."""
    return _offset_coverage(nodes, node_index, target)


def _fixed_offset_coverage[
    nodes: List[RegexNode], node_index: Int, target: Int
]() -> Int:
    return comptime (_analyze_fixed_offset_coverage(nodes, node_index, target))


@fieldwise_init
struct _FixedPrefilterPlan(TrivialRegisterPassable):
    var first: Int
    var second: Int
    var third: Int
    var fourth: Int
    var fifth: Int


def _analyze_fixed_node_contains_alternation(
    nodes: List[RegexNode], node_index: Int
) -> Bool:
    var node = nodes[node_index]
    match node:
        case .Empty(_) | .Literal(_) | .CharClass(_) | .BracketClass(
            _
        ) | .ZeroWidth(_):
            return False
        case .Or(_):
            return True
        case .Repeat(repeat):
            return _analyze_fixed_node_contains_alternation(nodes, repeat.child)
        case .Sequence(sequence):
            for i in range(sequence.count):
                if _analyze_fixed_node_contains_alternation(
                    nodes, sequence.items[i]
                ):
                    return True
            return False
        case .Capture(capture):
            return _analyze_fixed_node_contains_alternation(
                nodes, capture.child
            )


def _fixed_node_contains_alternation[
    nodes: List[RegexNode], node_index: Int
]() -> Bool:
    return comptime (
        _analyze_fixed_node_contains_alternation(nodes, node_index)
    )


def _choose_fixed_prefilter(
    nodes: List[RegexNode], node_index: Int, match_width: Int
) -> _FixedPrefilterPlan:
    """Choose the five narrowest byte predicates in a fixed expression."""
    var first = 0
    var second = -1
    var third = -1
    var fourth = -1
    var fifth = -1
    var first_coverage = 257
    var second_coverage = 257
    var third_coverage = 257
    var fourth_coverage = 257
    var fifth_coverage = 257
    for offset in range(match_width):
        var coverage = _offset_coverage(nodes, node_index, offset)
        if coverage < first_coverage:
            fifth = fourth
            fifth_coverage = fourth_coverage
            fourth = third
            fourth_coverage = third_coverage
            third = second
            third_coverage = second_coverage
            second = first
            second_coverage = first_coverage
            first = offset
            first_coverage = coverage
        elif coverage < second_coverage:
            fifth = fourth
            fifth_coverage = fourth_coverage
            fourth = third
            fourth_coverage = third_coverage
            third = second
            third_coverage = second_coverage
            second = offset
            second_coverage = coverage
        elif coverage < third_coverage:
            fifth = fourth
            fifth_coverage = fourth_coverage
            fourth = third
            fourth_coverage = third_coverage
            third = offset
            third_coverage = coverage
        elif coverage < fourth_coverage:
            fifth = fourth
            fifth_coverage = fourth_coverage
            fourth = offset
            fourth_coverage = coverage
        elif coverage < fifth_coverage:
            fifth = offset
            fifth_coverage = coverage
    return _FixedPrefilterPlan(first, second, third, fourth, fifth)


def _analyze_fixed_prefilter_plan(
    nodes: List[RegexNode], node_index: Int, match_width: Int
) -> _FixedPrefilterPlan:
    """Choose the five narrowest byte predicates in a fixed expression."""
    return _choose_fixed_prefilter(nodes, node_index, match_width)


def _fixed_prefilter_plan[
    nodes: List[RegexNode], node_index: Int, match_width: Int
]() -> _FixedPrefilterPlan:
    return comptime (
        _analyze_fixed_prefilter_plan(nodes, node_index, match_width)
    )


def _analyze_accepts_class(kind: Int, value: Int) -> Bool:
    if kind >= 10 or kind == CHAR_UNICODE_DOT or kind == CHAR_UNICODE_DOTALL:
        return True
    return _runtime_class_accepts(kind, value)
