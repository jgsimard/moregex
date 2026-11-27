"""Single-pass counting for Unicode property repeats and complete word runs."""

from ._ast import (
    CharClassNode,
    RegexNode,
    RepeatNode,
    SequenceNode,
    ZeroWidthNode,
)
from ._unicode_predicates import (
    ASSERT_UNICODE_BOUNDARY,
    CHAR_UNICODE_WORD,
    CHAR_UNICODE_NON_LETTER,
    _scalar_at,
    _unicode_accepts,
)


@fieldwise_init
struct _UnicodeRunPlan(TrivialRegisterPassable):
    var kind: Int
    var minimum: Int
    var maximum: Int
    var greedy: Bool
    var whole_word: Bool


def _unicode_run_plan(
    nodes: List[RegexNode], root: Int
) -> Optional[_UnicodeRunPlan]:
    var child = root
    var whole_word = False
    if nodes[child].isa[SequenceNode]():
        var sequence = nodes[child][SequenceNode]
        if sequence.count != 3:
            return None
        for index in range(0, 3, 2):
            ref edge = nodes[sequence.items[index]]
            if not edge.isa[ZeroWidthNode]():
                return None
            if edge[ZeroWidthNode].kind != ASSERT_UNICODE_BOUNDARY:
                return None
        child = sequence.items[1]
        whole_word = True
    if not nodes[child].isa[RepeatNode]():
        return None
    var repeat = nodes[child][RepeatNode]
    if repeat.minimum <= 0 or not nodes[repeat.child].isa[CharClassNode]():
        return None
    var kind = nodes[repeat.child][CharClassNode].kind
    if kind < CHAR_UNICODE_WORD or kind > CHAR_UNICODE_NON_LETTER:
        return None
    # Only the word class guarantees that both assertions delimit the entire
    # run. Other classes may contain a mixture of word and non-word scalars.
    if whole_word and kind != CHAR_UNICODE_WORD:
        return None
    return _UnicodeRunPlan(
        kind, repeat.minimum, repeat.maximum, repeat.greedy, whole_word
    )


@inline(.always)
def _count_unicode_runs[
    plan: _UnicodeRunPlan, spans: Bool
](text: StringSpan) -> Int:
    var total = 0
    var position = 0
    var characters = 0
    var byte_count = 0
    comptime chunk = plan.maximum if plan.greedy else plan.minimum
    while position < text.byte_length():
        var scalar = _scalar_at(text, position)
        var width = 1
        if scalar >= 128:
            width = 2 if scalar < 0x800 else (3 if scalar < 0x10000 else 4)
        if _unicode_accepts(plan.kind, scalar):
            characters += 1
            byte_count += width
            comptime if not plan.whole_word and chunk > 0:
                if characters == chunk:
                    total += byte_count if spans else 1
                    characters = 0
                    byte_count = 0
        else:
            var complete = characters >= plan.minimum
            comptime if plan.whole_word:
                comptime if plan.maximum >= 0:
                    complete = complete and characters <= plan.maximum
                # A Unicode boundary cannot occur inside a UTF-8 encoding.
                complete = complete and (
                    Int(text.as_bytes()[position]) & 0xC0 != 0x80
                )
            if complete:
                total += byte_count if spans else 1
            characters = 0
            byte_count = 0
        position += width
    var complete = characters >= plan.minimum
    comptime if plan.whole_word and plan.maximum >= 0:
        complete = complete and characters <= plan.maximum
    if complete:
        total += byte_count if spans else 1
    return total
