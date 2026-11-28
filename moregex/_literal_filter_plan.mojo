"""Conservative branch literals and bounded byte offsets, prepared at compile time."""

from ._ast import RegexNode
from ._required import _fixed_needle, _literal_prefix, _required_literals
from ._width import _semantic_minimum_width, _semantic_maximum_width

comptime _ANCHOR_PREFIX = 64
comptime _ANCHOR_CHOICES = 32


@fieldwise_init
struct _LiteralAnchor(ImplicitlyCopyable):
    var value: String
    var minimum: Int
    var maximum: Int


def _fold_anchor(value: String) -> String:
    var result = String()
    var begin = 0
    for i in range(value.byte_length()):
        var byte = Int(value.as_bytes()[i])
        if 65 <= byte <= 90:
            result += String(value[byte=begin:i])
            result += chr(byte + 32)
            begin = i + 1
    result += String(value[byte = begin : value.byte_length()])
    return result


def _anchor_score(anchors: List[_LiteralAnchor]) -> Int:
    if len(anchors) == 0:
        return 0
    var score = 32
    for anchor in anchors:
        score = min(score, anchor.value.byte_length())
    return score


def _prefer_anchors(
    mut best: List[_LiteralAnchor], candidate: List[_LiteralAnchor]
):
    var score = _anchor_score(candidate)
    if score > _anchor_score(best) or (
        score == _anchor_score(best)
        and score > 0
        and len(candidate) < len(best)
    ):
        best = candidate.copy()


def _anchor_run(
    mut best: List[_LiteralAnchor], value: String, low: Int, high: Int
):
    if value.byte_length() > 0 and 0 <= high <= _ANCHOR_PREFIX:
        var candidate = List[_LiteralAnchor]()
        candidate.append(_LiteralAnchor(_fold_anchor(value), low, high))
        _prefer_anchors(best, candidate)


def _bounded_anchors(nodes: List[RegexNode], root: Int) -> List[_LiteralAnchor]:
    var result = List[_LiteralAnchor]()
    var fixed = _fixed_needle(nodes, root)
    if fixed and fixed.unsafe_value().value.byte_length() > 0:
        _anchor_run(result, fixed.unsafe_value().value, 0, 0)
        return result^
    ref node = nodes[root]
    match node:
        case .Literal(ref literal):
            _anchor_run(result, _literal_prefix(literal.value), 0, 0)
        case .Capture(ref capture):
            return _bounded_anchors(nodes, capture.child)
        case .Repeat(ref repeat):
            if repeat.minimum > 0:
                result = _bounded_anchors(nodes, repeat.child)
                var atom = _fixed_needle(nodes, repeat.child)
                if atom and atom.unsafe_value().value.byte_length() > 0:
                    var value = atom.unsafe_value().value
                    var copies = min(repeat.minimum, 32 // value.byte_length())
                    _anchor_run(result, value * copies, 0, 0)
        case .Or(ref choices):
            for i in range(choices.count):
                var child = _bounded_anchors(nodes, choices.options[i])
                if (
                    len(child) == 0
                    or len(result) + len(child) > _ANCHOR_CHOICES
                ):
                    return List[_LiteralAnchor]()
                for anchor in child:
                    result.append(anchor)
        case .Sequence(ref sequence):
            var low = 0
            var high = 0
            var run = String()
            var run_low = 0
            var run_high = 0
            for i in range(sequence.count):
                var child = sequence.items[i]
                if 0 <= high <= _ANCHOR_PREFIX:
                    var anchors = _bounded_anchors(nodes, child)
                    var usable = True
                    for j in range(len(anchors)):
                        anchors[j].minimum += low
                        anchors[j].maximum += high
                        usable = usable and anchors[j].maximum <= _ANCHOR_PREFIX
                    if usable:
                        _prefer_anchors(result, anchors)
                var atom = _fixed_needle(nodes, child)
                if atom:
                    var value = atom.unsafe_value().value
                    if run.byte_length() + value.byte_length() > 32:
                        _anchor_run(result, run, run_low, run_high)
                        run = ""
                    if run.byte_length() == 0:
                        run_low = low
                        run_high = high
                    run += value
                else:
                    _anchor_run(result, run, run_low, run_high)
                    run = ""
                low = min(
                    _ANCHOR_PREFIX + 1,
                    low + _semantic_minimum_width(nodes, child),
                )
                var width = _semantic_maximum_width(nodes, child)
                high = -1 if high < 0 or width < 0 else min(
                    _ANCHOR_PREFIX + 1, high + width
                )
            _anchor_run(result, run, run_low, run_high)
        case .Empty(_) | .ZeroWidth(_) | .CharClass(_) | .BracketClass(_):
            pass
    return result^


struct _LiteralFilterPlan(Copyable):
    var values: List[String]
    var branches: List[List[Int]]
    var minimum: List[Int]
    var maximum: List[Int]
    var fallback: List[Int]
    var branch_count: Int
    var disabled: Bool

    def __init__(out self):
        self.values = List[String]()
        self.branches = List[List[Int]]()
        self.minimum = List[Int]()
        self.maximum = List[Int]()
        self.fallback = List[Int]()
        self.branch_count = 0
        self.disabled = False


def _append_anchor(
    mut plan: _LiteralFilterPlan,
    value: String,
    branch: Int,
    low: Int,
    high: Int,
):
    var folded = _fold_anchor(value)
    var index = -1
    for i in range(len(plan.values)):
        if plan.values[i] == folded:
            index = i
            break
    if index < 0:
        index = len(plan.values)
        plan.values.append(folded)
        plan.branches.append(List[Int]())
        plan.minimum.append(-1)
        plan.maximum.append(-1)
    plan.branches[index].append(branch)
    if high >= 0:
        var begin = folded.byte_length() + low
        var end = folded.byte_length() + high
        if plan.minimum[index] < 0:
            plan.minimum[index] = begin
            plan.maximum[index] = end
        else:
            plan.minimum[index] = min(plan.minimum[index], begin)
            plan.maximum[index] = max(plan.maximum[index], end)


def _append_literal_branches(
    nodes: List[RegexNode], root: Int, mut plan: _LiteralFilterPlan
):
    ref node = nodes[root]
    match node:
        case .Or(ref choices):
            for i in range(choices.count):
                _append_literal_branches(nodes, choices.options[i], plan)
            return
        case .Repeat(ref repeat):
            if repeat.minimum == 1 and repeat.maximum == 1:
                _append_literal_branches(nodes, repeat.child, plan)
                return
        case _:
            pass
    var branch = plan.branch_count
    plan.branch_count += 1
    # Bound the aggregate output masks as well as the literal automaton.
    if plan.branch_count > 256:
        plan.disabled = True
    if plan.disabled:
        return
    var anchors = _bounded_anchors(nodes, root)
    if _anchor_score(anchors) >= 2:
        for anchor in anchors:
            _append_anchor(
                plan, anchor.value, branch, anchor.minimum, anchor.maximum
            )
    else:
        var required = _required_literals(nodes, root)
        var useful = len(required) > 0
        for needle in required:
            useful = useful and needle.value.byte_length() >= 2
        if not useful:
            plan.disabled = True
            return
        plan.fallback.append(branch)
        for needle in required:
            _append_anchor(plan, needle.value, branch, -1, -1)
    if len(plan.values) > 512:
        plan.disabled = True
    var bytes = 0
    for value in plan.values:
        bytes += value.byte_length()
    if bytes > 8192:
        plan.disabled = True
