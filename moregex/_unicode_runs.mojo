"""Single-pass counting for Unicode property repeats and complete word runs."""

from ._count_runs import _bounded_class_run_checksum
from ._common import _class_mask
from ._simd import CLASS_SIMD_WIDTH
from std.memory import pack_bits
from std.bit import count_trailing_zeros, pop_count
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
    comptime guard spans or plan.whole_word else:
        return _count_unicode_members[plan](text)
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


def _uniform_unicode_leads(kind: Int) -> SIMD[DType.uint8, 16]:
    # Classify a two-byte prefix only if all 64 scalar values agree.
    var result = SIMD[DType.uint8, 16](0)
    for lead in range(0xC2, 0xE0):
        var all_members = True
        var no_members = True
        for tail in range(64):
            var scalar = ((lead & 31) << 6) | tail
            var member = _unicode_accepts(kind, scalar)
            all_members = all_members and member
            no_members = no_members and not member
        var shift = Int(lead >= 0xD0)
        if all_members:
            result[lead & 15] |= UInt8(1 << shift)
        elif no_members:
            result[lead & 15] |= UInt8(4 << shift)
    return result


@inline(.always)
def _unicode_member_block[
    plan: _UnicodeRunPlan, table: SIMD[DType.uint8, 16]
](text: StringSpan, mut position: Int, mut run: Int, mut total: Int,) -> Bool:
    comptime width = CLASS_SIMD_WIDTH
    comptime guard 2 <= width <= 64 else:
        return False
    var first = Int(text.as_bytes()[position])
    if first >= 128:
        if first < 0xC2 or first >= 0xE0:
            return False
        var flags = Int(table[first & 15])
        if flags & (5 if first < 0xD0 else 10) == 0:
            return False
    var values = text.unsafe_ptr().unsafe_load[width=width, alignment=1](
        position
    )
    var ascii = values.lt(UInt8(128))
    var flags = table._dynamic_shuffle(values & UInt8(15))
    var c = values.lt(UInt8(0xD0))
    var d = values.ge(UInt8(0xD0))
    var leads = values.ge(UInt8(0xC2)) & values.lt(UInt8(0xE0))
    var known = leads & (
        (c & (flags & UInt8(5)).ne(UInt8(0)))
        | (d & (flags & UInt8(10)).ne(UInt8(0)))
    )
    var leading_members = leads & (
        (c & (flags & UInt8(1)).ne(UInt8(0)))
        | (d & (flags & UInt8(2)).ne(UInt8(0)))
    )
    var continuation = (values & UInt8(0xC0)).eq(UInt8(0x80))
    # Validate complete two-byte pairs. End a block before unsupported
    # scalars or an incomplete pair, then let the scalar path continue.
    var lead_bits = UInt64(pack_bits(known))
    var continuation_bits = UInt64(pack_bits(continuation))
    var supported = UInt64(pack_bits(ascii | known | continuation))
    comptime width_mask = ~UInt64(0) >> UInt64(64 - width)
    var bad = (
        (~supported) | (continuation_bits ^ (lead_bits << UInt64(1)))
    ) & width_mask
    var consumed = Int(count_trailing_zeros(bad)) if bad != 0 else width
    if consumed > 0 and ((lead_bits >> UInt64(consumed - 1)) & UInt64(1)) != 0:
        consumed -= 1
    if consumed == 0:
        return False
    var mask = ~UInt64(0) >> UInt64(64 - consumed)
    var ascii_members: SIMD[DType.bool, width]
    comptime if plan.kind >= 16:
        var letters = (values | UInt8(32)).ge(UInt8(97)) & (
            values | UInt8(32)
        ).le(UInt8(122))
        ascii_members = letters if plan.kind == 16 else letters ^ SIMD[
            DType.bool, width
        ](fill=True)
    else:
        comptime kind = plan.kind - 9 if plan.kind <= 12 else plan.kind - 6
        ascii_members = _class_mask[kind, width](values)
    var members = (ascii & ascii_members) | leading_members
    # Mark character starts, not continuation bytes, so each scalar counts
    # once. Chunk complete runs only at rejected characters.
    var remaining = UInt64(pack_bits(members)) & mask
    var rejected = (
        UInt64(
            pack_bits(
                (ascii | known) & (members ^ SIMD[DType.bool, width](fill=True))
            )
        )
        & mask
    )
    if remaining == 0:
        total += _bounded_class_run_checksum[
            plan.minimum, plan.maximum, plan.greedy, False
        ](run)
        run = 0
    else:
        while rejected != 0:
            var lane = Int(count_trailing_zeros(rejected))
            rejected &= rejected - 1
            var before = remaining & ((UInt64(1) << UInt64(lane)) - UInt64(1))
            remaining ^= before
            run += Int(pop_count(before))
            total += _bounded_class_run_checksum[
                plan.minimum, plan.maximum, plan.greedy, False
            ](run)
            run = 0
        run += Int(pop_count(remaining))
    position += consumed
    return True


@inline(.always)
def _count_unicode_members[plan: _UnicodeRunPlan](text: StringSpan) -> Int:
    """Aggregate character counts over maximal Unicode-class runs."""
    comptime table = _uniform_unicode_leads(plan.kind)
    var total = 0
    var position = 0
    var run = 0
    while position < text.byte_length():
        if position + CLASS_SIMD_WIDTH <= text.byte_length():
            if _unicode_member_block[plan, table](text, position, run, total):
                continue
        var scalar = _scalar_at(text, position)
        var width = 1
        if scalar >= 128:
            width = 2 if scalar < 0x800 else (3 if scalar < 0x10000 else 4)
        if _unicode_accepts(plan.kind, scalar):
            run += 1
        else:
            total += _bounded_class_run_checksum[
                plan.minimum, plan.maximum, plan.greedy, False
            ](run)
            run = 0
        position += width
    return total + _bounded_class_run_checksum[
        plan.minimum, plan.maximum, plan.greedy, False
    ](run)
