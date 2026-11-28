"""Conservative required-literal sets used only to reject impossible inputs.

A nonempty set proves that every match contains at least one of its needles.
An unknown/nullable branch disables the proof. This never supplies a match
start: captures, assertions and alternative priority remain the verifier's job.
"""
from std.bit import count_trailing_zeros
from std.memory import pack_bits
from ._ast import RegexNode
from ._simd import _consume_simd_width_ladder, CLASS_SIMD_WIDTH
from ._syntax import Regex

comptime _MAX_NEEDLES = 8
comptime _MAX_NEEDLE_BYTES = 32


@fieldwise_init
struct _RequiredNeedle(ImplicitlyCopyable):
    var value: String
    var folded: Bool


def _needle_score(needles: List[_RequiredNeedle]) -> Int:
    if len(needles) == 0:
        return 0
    var shortest = _MAX_NEEDLE_BYTES
    for needle in needles:
        shortest = min(shortest, needle.value.byte_length())
    return shortest


def _literal_prefix(value: String) -> String:
    var end = min(_MAX_NEEDLE_BYTES, value.byte_length())
    # String slices must remain on UTF-8 boundaries.
    while (
        end < value.byte_length()
        and end > 0
        and Int(value.as_bytes()[end]) & 0xC0 == 0x80
    ):
        end -= 1
    return String(value[byte=0:end])


def _fixed_needle(
    nodes: List[RegexNode], root: Int
) -> Optional[_RequiredNeedle]:
    """Describe a fixed byte string, allowing ASCII case-pair predicates.

    Folding the whole string when any atom is folded only admits extra
    candidates. Assertions consume no bytes and remain with the verifier.
    """
    ref node = nodes[root]
    match node:
        case .Empty(_) | .ZeroWidth(_):
            return _RequiredNeedle("", False)
        case .Literal(ref literal):
            if literal.value.byte_length() <= _MAX_NEEDLE_BYTES:
                return _RequiredNeedle(literal.value, False)
        case .BracketClass(ref bracket):
            if not bracket.negated:
                if (
                    bracket.count == 1
                    and bracket.lows[0] == bracket.highs[0]
                    and 0 <= bracket.lows[0] < 128
                ):
                    return _RequiredNeedle(chr(bracket.lows[0]), False)
                if (
                    bracket.count == 2
                    and bracket.lows[0] == bracket.highs[0]
                    and bracket.lows[1] == bracket.highs[1]
                ):
                    var first = bracket.lows[0]
                    var second = bracket.lows[1]
                    if (
                        (65 <= first <= 90 or 97 <= first <= 122)
                        and first != second
                        and (first | 32) == (second | 32)
                    ):
                        return _RequiredNeedle(chr(first | 32), True)
        case .Capture(ref capture):
            return _fixed_needle(nodes, capture.child)
        case .Sequence(ref sequence):
            var value = String()
            var folded = False
            for i in range(sequence.count):
                var child = _fixed_needle(nodes, sequence.items[i])
                if not child:
                    return None
                ref atom = child.unsafe_value()
                if (
                    value.byte_length() + atom.value.byte_length()
                    > _MAX_NEEDLE_BYTES
                ):
                    return None
                value += atom.value
                folded = folded or atom.folded
            return _RequiredNeedle(value, folded)
        case .Repeat(ref repeat):
            if repeat.maximum == 0:
                return _RequiredNeedle("", False)
            if repeat.minimum == repeat.maximum:
                var child = _fixed_needle(nodes, repeat.child)
                if child and repeat.minimum <= _MAX_NEEDLE_BYTES:
                    ref atom = child.unsafe_value()
                    if (
                        atom.value.byte_length() * repeat.minimum
                        <= _MAX_NEEDLE_BYTES
                    ):
                        return _RequiredNeedle(
                            atom.value * repeat.minimum, atom.folded
                        )
        case .CharClass(_) | .Or(_):
            pass
    return None


def _prefer_needles(
    mut best: List[_RequiredNeedle], candidate: List[_RequiredNeedle]
):
    var score = _needle_score(candidate)
    var previous = _needle_score(best)
    if score > previous or (
        score == previous and score > 0 and len(candidate) < len(best)
    ):
        best = candidate.copy()


def _consider_run(mut best: List[_RequiredNeedle], value: String, folded: Bool):
    if value.byte_length() > 0:
        var candidate = List[_RequiredNeedle]()
        candidate.append(_RequiredNeedle(value, folded))
        _prefer_needles(best, candidate)


def _required_literals(
    nodes: List[RegexNode], root: Int
) -> List[_RequiredNeedle]:
    """Choose one necessary condition without enumerating Cartesian products."""
    var result = List[_RequiredNeedle]()
    ref node = nodes[root]
    match node:
        case .Literal(ref literal):
            if literal.value.byte_length() > 0:
                result.append(
                    _RequiredNeedle(_literal_prefix(literal.value), False)
                )
        case .Capture(ref capture):
            return _required_literals(nodes, capture.child)
        case .Repeat(ref repeat):
            if repeat.minimum > 0:
                return _required_literals(nodes, repeat.child)
        case .Or(ref alternation):
            for i in range(alternation.count):
                var child = _required_literals(nodes, alternation.options[i])
                if len(child) == 0:
                    return List[_RequiredNeedle]()
                for needle in child:
                    var duplicate = False
                    for previous in result:
                        duplicate = duplicate or (
                            needle.value == previous.value
                            and needle.folded == previous.folded
                        )
                    if not duplicate:
                        if len(result) == _MAX_NEEDLES:
                            return List[_RequiredNeedle]()
                        result.append(needle)
        case .Sequence(ref sequence):
            var run = String()
            var folded = False
            for i in range(sequence.count):
                var child = sequence.items[i]
                var required = _required_literals(nodes, child)
                _prefer_needles(result, required)
                var fixed = _fixed_needle(nodes, child)
                if fixed:
                    ref atom = fixed.unsafe_value()
                    if (
                        run.byte_length() + atom.value.byte_length()
                        > _MAX_NEEDLE_BYTES
                    ):
                        _consider_run(result, run, folded)
                        run = ""
                        folded = False
                    run += atom.value
                    folded = folded or atom.folded
                else:
                    _consider_run(result, run, folded)
                    run = ""
                    folded = False
            _consider_run(result, run, folded)
        case .Empty(_) | .ZeroWidth(_) | .CharClass(_) | .BracketClass(_):
            pass
    return result^


def _folded_anchor(value: String) -> Tuple[Int, String]:
    """Find a non-folded substring to drive an ASCII-caseless rejection scan."""
    var best = 0
    var size = 0
    var begin = 0
    for i in range(value.byte_length() + 1):
        var letter = False
        if i < value.byte_length():
            var byte = Int(value.as_bytes()[i]) | 32
            letter = 97 <= byte <= 122
        if i == value.byte_length() or letter:
            if i - begin > size:
                best = begin
                size = i - begin
            begin = i + 1
    return (best, String(value[byte = best : best + size]))


@inline(.always)
def _folded_at[value: String](text: StringSpan, start: Int) -> Bool:
    if start < 0 or start + value.byte_length() > text.byte_length():
        return False
    comptime for i in range(value.byte_length()):
        comptime expected = Int(value.as_bytes()[i])
        var actual = Int(text.as_bytes()[start + i])
        comptime if 97 <= (expected | 32) <= 122:
            if (actual | 32) != (expected | 32):
                return False
        else:
            if actual != expected:
                return False
    return True


@inline(.always)
def _contains_folded[value: String](text: StringSpan) -> Bool:
    comptime size = value.byte_length()
    if text.byte_length() < size:
        return False
    comptime anchor = _folded_anchor(value)
    comptime if anchor[1].byte_length() > 0:
        var hit = text.find(anchor[1]).or_else(-1)
        while hit >= 0:
            if _folded_at[value](text, hit - anchor[0]):
                return True
            hit = text.find(anchor[1], hit + 1).or_else(-1)
        return False
    else:
        # All-letter needles have no exact anchor. SIMD-check both edges,
        # then verify the complete folded string on surviving candidates.
        var limit = text.byte_length() - size + 1

        @inline(.always)
        def scan[width: Int](offset: Int) {imm text} -> Bool:
            var first = text.unsafe_ptr().unsafe_load[width=width, alignment=1](
                offset
            )
            var last = text.unsafe_ptr().unsafe_load[width=width, alignment=1](
                offset + size - 1
            )
            var pending = pack_bits(
                (first | 32).eq(UInt8(value.as_bytes()[0] | 32))
                & (last | 32).eq(UInt8(value.as_bytes()[size - 1] | 32))
            )
            while pending != 0:
                var lane = Int(count_trailing_zeros(pending))
                pending &= pending - 1
                if _folded_at[value](text, offset + lane):
                    return True
            return False

        var offset = 0
        if _consume_simd_width_ladder(limit, offset, scan):
            return True
        while offset < limit:
            if _folded_at[value](text, offset):
                return True
            offset += 1
        return False


def _short_literal_set(
    needles: List[_RequiredNeedle], minimum: Int = 2
) -> Bool:
    if len(needles) < minimum:
        return False
    var size = needles[0].value.byte_length()
    if size < 2 or size > 8 or size * len(needles) > 32:
        return False
    for needle in needles:
        if needle.value.byte_length() != size:
            return False
    return True


@inline(.always)
def _short_set_mask[
    needles: List[_RequiredNeedle], width: Int
](text: StringSpan, offset: Int) -> SIMD[.bool, width]:
    comptime size = needles[0].value.byte_length()
    var matched = SIMD[.bool, width](fill=False)
    comptime for i in range(len(needles)):
        var candidate = SIMD[.bool, width](fill=True)
        comptime for j in range(size):
            comptime expected = Int(needles[i].value.as_bytes()[j])
            var values = text.unsafe_ptr().unsafe_load[
                width=width, alignment=1
            ](offset + j)
            comptime if needles[i].folded and 97 <= (expected | 32) <= 122:
                candidate &= (values | 32).eq(UInt8(expected | 32))
            else:
                candidate &= values.eq(UInt8(expected))
        matched |= candidate
    return matched


@inline(.always)
def _find_short_set[
    needles: List[_RequiredNeedle]
](text: StringSpan, start: Int = 0) -> Int:
    comptime size = needles[0].value.byte_length()
    var limit = text.byte_length() - size + 1
    var offset = start
    comptime widths = [
        CLASS_SIMD_WIDTH,
        max(1, CLASS_SIMD_WIDTH // 2),
        max(1, CLASS_SIMD_WIDTH // 4),
        max(1, CLASS_SIMD_WIDTH // 8),
    ]
    comptime for width in widths:
        while offset + width <= limit:
            var matches = pack_bits(
                _short_set_mask[needles, width](text, offset)
            )
            if matches != 0:
                return offset + Int(count_trailing_zeros(matches))
            offset += width
    while offset < limit:
        if any(_short_set_mask[needles, 1](text, offset)):
            return offset
        offset += 1
    return -1


@inline(.always)
def _contains_short_set[
    needles: List[_RequiredNeedle]
](text: StringSpan) -> Bool:
    return _find_short_set[needles](text) >= 0


@inline(.always)
def _candidate_line_start[
    needles: List[_RequiredNeedle]
](text: StringSpan, start: Int) -> Int:
    var candidate = _find_short_set[needles](text, start)
    if candidate < 0:
        return -1
    while candidate > start and Int(text.as_bytes()[candidate - 1]) != 10:
        candidate -= 1
    return candidate


@inline(.always)
def _capture_candidate[regex: Regex](text: StringSpan) -> Bool:
    comptime needles = _required_literals(regex.nodes, regex.root)
    comptime guard _needle_score(needles) >= 2 else:
        return True
    comptime guard not _short_literal_set(needles) else:
        return _contains_short_set[needles](text)
    comptime for i in range(len(needles)):
        comptime needle = needles[i]
        comptime if needle.folded:
            if _contains_folded[needle.value](text):
                return True
        else:
            if text.find(needle.value).or_else(-1) >= 0:
                return True
    return False
