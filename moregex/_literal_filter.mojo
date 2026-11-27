"""Shared literal discovery with conservative candidate-start windows.

The verifier always sees the complete original input. Candidate bits only
control where branches may start; active threads and assertions are unchanged.
"""

from ._literal_filter_plan import _LiteralFilterPlan
from ._trie import (
    _TrieBuild,
    _TrieProgram,
    _build_trie,
    _trie_step,
    _trie_int,
    _pack_trie_int,
)
from ._table import _TableProgram, _freeze, _table_count
from ._dfa import _count_cached


@fieldwise_init
struct _LiteralFilterBuild(Copyable):
    var trie: _TrieBuild
    var index: String
    var events: String
    var fallback: String
    var words: Int


def _raw_int(data: String, offset: Int) -> Int:
    var result = 0
    for i in range(4):
        result |= Int(data.as_bytes()[offset + i]) << (i * 7)
    return result - 1


def _pack_mask(value: UInt64) -> String:
    var result = String()
    for i in range(8):
        result += chr(Int((value >> UInt64(i * 8)) & 127))
    return result


def _branch_bit(branch: Int) -> UInt64:
    var local = branch % 56
    return UInt64(1) << UInt64((local // 7) * 8 + local % 7)


def _build_literal_filter(plan: _LiteralFilterPlan) -> _LiteralFilterBuild:
    var trie = _build_trie(plan.values)
    var size = trie.nodes.byte_length() // 24
    var words = (plan.branch_count + 55) // 56
    var masks = List[UInt64](length=size * words, fill=0)
    var minimum = List[Int](length=size, fill=-1)
    var maximum = List[Int](length=size, fill=-1)
    for i in range(len(plan.values)):
        var state = 0
        for byte in plan.values[i].as_bytes():
            var base = _raw_int(trie.nodes, state * 24)
            var count = _raw_int(trie.nodes, state * 24 + 4)
            for j in range(count):
                var offset = base + j * 6
                var value = Int(trie.edges.as_bytes()[offset]) | (
                    Int(trie.edges.as_bytes()[offset + 1]) << 7
                )
                if value == Int(byte):
                    state = _raw_int(trie.edges, offset + 2)
                    break
        for branch in plan.branches[i]:
            masks[state * words + branch // 56] |= _branch_bit(branch)
        if plan.minimum[i] >= 0:
            minimum[state] = plan.minimum[i]
            maximum[state] = plan.maximum[i]
    # Aggregate every overlapping output, not just the ordered trie's single
    # winning output. A suffix literal can enable a different regex branch.
    var queue = List[Int]()
    queue.append(0)
    var cursor = 0
    while cursor < len(queue):
        var state = queue[cursor]
        cursor += 1
        if state != 0:
            var failure = _raw_int(trie.nodes, state * 24 + 8)
            for word in range(words):
                masks[state * words + word] |= masks[failure * words + word]
            if minimum[failure] >= 0:
                if minimum[state] < 0:
                    minimum[state] = minimum[failure]
                    maximum[state] = maximum[failure]
                else:
                    minimum[state] = min(minimum[state], minimum[failure])
                    maximum[state] = max(maximum[state], maximum[failure])
        var base = _raw_int(trie.nodes, state * 24)
        var count = _raw_int(trie.nodes, state * 24 + 4)
        for j in range(count):
            queue.append(_raw_int(trie.edges, base + j * 6 + 2))
    var index = String(capacity_bytes=size * 4)
    var events = String()
    for state in range(size):
        var any = False
        for word in range(words):
            any = any or masks[state * words + word] != 0
        if not any:
            index += _pack_trie_int(-1)
            continue
        index += _pack_trie_int(events.byte_length())
        events += _pack_trie_int(minimum[state])
        events += _pack_trie_int(maximum[state])
        for word in range(words):
            events += _pack_mask(masks[state * words + word])
    var fallback = List[UInt64](length=words, fill=0)
    for branch in plan.fallback:
        fallback[branch // 56] |= _branch_bit(branch)
    var packed_fallback = String()
    for word in fallback:
        packed_fallback += _pack_mask(word)
    return _LiteralFilterBuild(trie^, index, events, packed_fallback, words)


@fieldwise_init
struct _LiteralFilterProgram(ImplicitlyCopyable):
    var trie: _TrieProgram
    var index: StaticString
    var events: StaticString
    var fallback: StaticString
    var words: Int


def _literal_filter_program[
    plan: _LiteralFilterPlan
]() -> _LiteralFilterProgram:
    comptime built = _build_literal_filter(plan)
    return _LiteralFilterProgram(
        _TrieProgram(
            _freeze[built.trie.nodes](),
            _freeze[built.trie.edges](),
            _freeze[built.trie.dense](),
            StaticString(""),
            built.trie.maximum,
        ),
        _freeze[built.index](),
        _freeze[built.events](),
        _freeze[built.fallback](),
        built.words,
    )


struct _LiteralCandidates(Movable):
    var starts: List[UInt64]
    var present: List[UInt64]
    var fallback: List[UInt64]
    var has_fallback: Bool

    def __init__(out self, length: Int, words: Int):
        self.starts = List[UInt64](length=(length + 64) // 64, fill=0)
        self.present = List[UInt64](length=words, fill=0)
        self.fallback = List[UInt64](length=words, fill=0)
        self.has_fallback = False


@inline(.always)
def _literal_mask(data: StaticString, offset: Int) -> UInt64:
    return (
        data.unsafe_ptr()
        .unsafe_offset(offset)
        .unsafe_bitcast[UInt64]()
        .unsafe_load[alignment=1]()
    )


@inline(.always)
def _mark_literal_range(mut bits: List[UInt64], begin: Int, end: Int):
    if end < begin:
        return
    var first = begin // 64
    var last = end // 64
    for word in range(first, last + 1):
        var low = begin % 64 if word == first else 0
        var high = end % 64 if word == last else 63
        bits[word] |= (~UInt64(0) << UInt64(low)) & (
            ~UInt64(0) >> UInt64(63 - high)
        )


def _scan_literal_filter(
    program: _LiteralFilterProgram, text: StringSpan
) -> _LiteralCandidates:
    var result = _LiteralCandidates(text.byte_length(), program.words)
    var state = 0
    for i in range(text.byte_length()):
        var byte = Int(text.as_bytes()[i])
        if 65 <= byte <= 90:
            byte += 32
        state = _trie_step(program.trie, state, byte)
        var event = _trie_int(program.index, state * 4)
        if event < 0:
            continue
        for word in range(program.words):
            result.present[word] |= _literal_mask(
                program.events, event + 8 + word * 8
            )
        var minimum = _trie_int(program.events, event)
        if minimum >= 0:
            var maximum = _trie_int(program.events, event + 4)
            _mark_literal_range(
                result.starts, max(0, i + 1 - maximum), i + 1 - minimum
            )
    for word in range(program.words):
        result.fallback[word] = result.present[word] & _literal_mask(
            program.fallback, word * 8
        )
        result.has_fallback = result.has_fallback or result.fallback[word] != 0
    return result^


@inline(.always)
def _count_filtered[
    mode: Int,
    plan: _LiteralFilterPlan,
    min_branches: Int = 16,
    min_text: Int = 4096,
](program: _TableProgram, text: StringSpan, captures: Int = 0) -> Int:
    comptime if mode != 2 and not plan.disabled and plan.branch_count >= min_branches:
        if text.byte_length() >= min_text:
            var candidates = _scan_literal_filter(
                _literal_filter_program[plan](), text
            )
            return _table_count[mode, True](
                program,
                text,
                captures,
                candidates.starts,
                candidates.present,
                candidates.fallback,
                candidates.has_fallback,
            )
    return _count_cached[mode](program, text, captures)
