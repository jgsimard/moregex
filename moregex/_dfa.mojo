"""Bounded ordered DFA memoization over an already compiled NFA program.

States retain the order of NFA threads and canonical start-register indices.
Cached transitions remap those registers, preserving leftmost-first spans
without tracking captures. All mutable cache storage belongs to one call.
"""

from std.bit import count_trailing_zeros
from ._table import (
    _TableProgram,
    _TableWorkspace,
    _RECORD_BYTES,
    _read_int,
    _table_closure,
    _table_accepts,
    _table_count,
    _filter_word,
)
from ._nfa_program import (
    _NFA_MATCH,
    _NFA_UTF8_TAIL,
    _runtime_assertion_matches,
)
from ._unicode_predicates import _scalar_at
from ._unicode_properties import _unicode_property_flags

comptime _DFA_STATES = 2048
comptime _DFA_TRANSITIONS = 16384
comptime _DFA_INTS = 524288
comptime _DFA_STATE_BUCKETS = 4096
comptime _DFA_TRANSITION_BUCKETS = 32768
comptime _DFA_HASH = UInt64(0xCBF29CE484222325)


@fieldwise_init
struct _DfaState(TrivialRegisterPassable):
    var offset: Int
    var count: Int
    var registers: Int
    var hash: UInt64
    var following: Int


@fieldwise_init
struct _DfaTransition(TrivialRegisterPassable):
    var key: UInt64
    var target: Int
    var moves: Int
    # -2: no match; -1: match starts at this position; >=0: input register.
    var match_source: Int
    var match_pattern: Int
    var following: Int


@inline(.always)
def _dfa_bucket[key_count: Int](key: UInt64) -> Int:
    var hash = key * UInt64(0x9E3779B185EBCA87)
    return Int((hash ^ (hash >> 32)) & UInt64(key_count - 1))


struct _DfaCache(Movable):
    var states: List[_DfaState]
    var transitions: List[_DfaTransition]
    # Shared bounded arena for state (pc, register) pairs and register moves.
    var data: List[Int]
    var state_heads: List[Int]
    var transition_heads: List[Int]
    var work: _TableWorkspace
    var draft_moves: List[Int]
    var registers: List[Int]
    var next_registers: List[Int]
    var max_states: Int
    var max_transitions: Int
    var max_ints: Int

    def __init__(
        out self,
        size: Int,
        max_states: Int,
        max_transitions: Int,
        max_ints: Int,
    ):
        self.max_states = max_states
        self.max_transitions = max_transitions
        self.max_ints = max_ints
        self.states = List[_DfaState](capacity=max_states)
        self.transitions = List[_DfaTransition](capacity=max_transitions)
        self.data = List[Int](capacity=max_ints)
        self.state_heads = List[Int](length=_DFA_STATE_BUCKETS, fill=-1)
        self.transition_heads = List[Int](
            length=_DFA_TRANSITION_BUCKETS, fill=-1
        )
        self.work = _TableWorkspace(size, 0)
        self.draft_moves = List[Int](length=size + 1, fill=0)
        self.registers = List[Int](length=size + 1, fill=0)
        self.next_registers = List[Int](length=size + 1, fill=0)
        self.states.append(_DfaState(0, 0, 0, _DFA_HASH, -1))
        self.state_heads[_dfa_bucket[_DFA_STATE_BUCKETS](_DFA_HASH)] = 0


@inline(.always)
def _dfa_symbol(
    program: _TableProgram, text: StringSpan, position: Int
) -> UInt64:
    var value = (
        Int(text.as_bytes()[position]) if position < text.byte_length() else 256
    )
    var symbol = UInt64(value)
    if program.context & (1 << 9) != 0:
        var scalar = value if value < 128 else _scalar_at(text, position)
        if scalar >= 0:
            symbol |= UInt64(_unicode_property_flags(scalar) | 16) << 9
    comptime for bit in range(9):
        if program.context & (1 << bit) != 0:
            if _runtime_assertion_matches(
                -1 if bit == 8 else bit, text, position
            ):
                symbol |= UInt64(1) << UInt64(14 + bit)
    return symbol


@inline(.always)
def _dfa_lookup(cache: _DfaCache, key: UInt64) -> Int:
    var entry = cache.transition_heads[
        _dfa_bucket[_DFA_TRANSITION_BUCKETS](key)
    ]
    while entry >= 0:
        var transition = cache.transitions[entry]
        if transition.key == key:
            return entry
        entry = transition.following
    return -1


def _dfa_build_transition(
    program: _TableProgram,
    text: StringSpan,
    position: Int,
    state_id: Int,
    seed: Bool,
    key: UInt64,
    mut cache: _DfaCache,
) -> Int:
    if len(cache.transitions) == cache.max_transitions:
        return -1
    var state = cache.states[state_id]
    cache.work.generation += 1
    var count = 0
    # Delay epsilon expansion until its input position is known. Keeping only
    # raw targets in DFA states makes all assertion context explicit in keys.
    for i in range(state.count):
        var pc = cache.data[state.offset + 2 * i]
        var source = cache.data[state.offset + 2 * i + 1]
        _table_closure[0](
            program, text, position, pc, source, -1, cache.work, count
        )
    var value = Int(key & 511)
    if seed:
        var words = (program.branch_count + 55) // 56
        for word in range(words):
            # Only the first-byte filter is used: future bytes must not affect
            # the identity of an otherwise identical DFA transition.
            var pending = _filter_word(program, value, 0, word, words)
            while pending != 0:
                var bit = Int(count_trailing_zeros(pending))
                pending &= pending - 1
                var branch = word * 56 + (bit // 8) * 7 + bit % 8
                var pc = _read_int(program.starts, branch * 5)
                _table_closure[0](
                    program, text, position, pc, -1, -1, cache.work, count
                )
    var match_source = -2
    var match_pattern = -1
    for i in range(count):
        var pc = cache.work.following[i]
        var offset = pc * _RECORD_BYTES
        if Int(program.code.as_bytes()[offset]) == _NFA_MATCH:
            match_source = cache.work.next_starts[i]
            match_pattern = _read_int(program.code, offset + 11)
            count = i
            break

    # Canonicalize start provenance, sharing one register among threads that
    # descend from the same input register (or the newly seeded start).
    cache.work.generation += 1
    var next_count = 0
    var registers = 0
    var hash = _DFA_HASH
    if value < 256:
        for i in range(count):
            var pc = cache.work.following[i]
            if not _table_accepts(program, pc, value, text, position):
                continue
            var offset = pc * _RECORD_BYTES
            var target = pc if Int(
                program.code.as_bytes()[offset]
            ) == _NFA_UTF8_TAIL else _read_int(program.code, offset + 1)
            if cache.work.seen[target] == cache.work.generation:
                continue
            cache.work.seen[target] = cache.work.generation
            var source = cache.work.next_starts[i]
            var register = -1
            for j in range(registers):
                if cache.draft_moves[j] == source:
                    register = j
                    break
            if register < 0:
                register = registers
                cache.draft_moves[registers] = source
                registers += 1
            cache.work.current[next_count] = target
            cache.work.starts[next_count] = register
            next_count += 1
            hash = (hash ^ UInt64(target)) * UInt64(0x100000001B3)
            hash = (hash ^ UInt64(register)) * UInt64(0x100000001B3)

    var bucket = _dfa_bucket[_DFA_STATE_BUCKETS](hash)
    var target_state = cache.state_heads[bucket]
    while target_state >= 0:
        var previous = cache.states[target_state]
        var equal = previous.hash == hash and previous.count == next_count
        if equal:
            for i in range(next_count):
                if (
                    cache.data[previous.offset + 2 * i] != cache.work.current[i]
                    or cache.data[previous.offset + 2 * i + 1]
                    != cache.work.starts[i]
                ):
                    equal = False
                    break
        if equal:
            break
        target_state = previous.following
    var extra = registers + (2 * next_count if target_state < 0 else 0)
    if len(cache.data) + extra > cache.max_ints:
        return -1
    if target_state < 0:
        if len(cache.states) == cache.max_states:
            return -1
        target_state = len(cache.states)
        var offset = len(cache.data)
        for i in range(next_count):
            cache.data.append(cache.work.current[i])
            cache.data.append(cache.work.starts[i])
        cache.states.append(
            _DfaState(
                offset, next_count, registers, hash, cache.state_heads[bucket]
            )
        )
        cache.state_heads[bucket] = target_state
    var moves = len(cache.data)
    for i in range(registers):
        cache.data.append(cache.draft_moves[i])
    var transition_bucket = _dfa_bucket[_DFA_TRANSITION_BUCKETS](key)
    var entry = len(cache.transitions)
    cache.transitions.append(
        _DfaTransition(
            key,
            target_state,
            moves,
            match_source,
            match_pattern,
            cache.transition_heads[transition_bucket],
        )
    )
    cache.transition_heads[transition_bucket] = entry
    return entry


def _dfa_count[
    spans: Bool
](
    program: _TableProgram,
    text: StringSpan,
    max_states: Int = _DFA_STATES,
    max_transitions: Int = _DFA_TRANSITIONS,
    max_ints: Int = _DFA_INTS,
) -> Optional[Int]:
    """Return None on cache exhaustion, so the caller can use the NFA."""
    if (
        program.context & (1 << 10) != 0
        or max_states <= 0
        or max_transitions <= 0
        or max_ints <= 0
    ):
        return None
    var cache = _DfaCache(
        program.state_count, max_states, max_transitions, max_ints
    )
    var total = 0
    var position = 0
    var state_id = 0
    var candidate_start = -1
    var candidate_end = -1
    var last_end = -1
    while position <= text.byte_length():
        var seed = candidate_start < 0
        var key = (
            (UInt64(state_id) << 24)
            | _dfa_symbol(program, text, position)
            | (UInt64(seed) << 23)
        )
        var entry = _dfa_lookup(cache, key)
        if entry < 0:
            entry = _dfa_build_transition(
                program, text, position, state_id, seed, key, cache
            )
            if entry < 0:
                return None
        var transition = cache.transitions[entry]
        if transition.match_source != -2:
            candidate_start = (
                position if transition.match_source
                < 0 else cache.registers[transition.match_source]
            )
            candidate_end = position
        var target = cache.states[transition.target]
        if candidate_start >= 0 and (
            target.count == 0 or position == text.byte_length()
        ):
            var length = candidate_end - candidate_start
            if length == 0 and candidate_end == last_end:
                position = candidate_end + 1
            else:
                total += length if spans else 1
                last_end = candidate_end
                position = candidate_end if length > 0 else candidate_end + 1
            state_id = 0
            candidate_start = -1
            candidate_end = -1
            continue
        if position == text.byte_length():
            break
        for i in range(target.registers):
            var source = cache.data[transition.moves + i]
            cache.next_registers[i] = (
                position if source < 0 else cache.registers[source]
            )
        var previous = cache.registers^
        cache.registers = cache.next_registers^
        cache.next_registers = previous^
        state_id = transition.target
        position += 1
    return total


@inline(.always)
def _count_cached[
    mode: Int,
    max_states: Int = _DFA_STATES,
    max_transitions: Int = _DFA_TRANSITIONS,
    max_ints: Int = _DFA_INTS,
](program: _TableProgram, text: StringSpan, captures: Int = 0) -> Int:
    comptime if mode != 2:
        if text.byte_length() >= 4096 and 64 <= program.state_count <= 16384:
            var result = _dfa_count[mode == 1](
                program, text, max_states, max_transitions, max_ints
            )
            if result:
                return result.unsafe_value()
    return _table_count[mode](program, text, captures)


@inline(.always)
def _dfa_anchored_end(
    program: _TableProgram, text: StringSpan, start: Int, mut cache: _DfaCache
) -> Optional[Int]:
    """Return an anchored match end, -1 for no match, None on cache exhaustion.

    All threads start at `start`, so provenance registers need not be copied.
    The caller owns a cache for this program and may reuse its transitions.
    """
    if program.context & (1 << 10) != 0:
        return None
    if start > text.byte_length():
        return -1
    var position = start
    var state_id = 0
    var end = -1
    while True:
        var seed = position == start
        var key = (
            (UInt64(state_id) << 24)
            | _dfa_symbol(program, text, position)
            | (UInt64(seed) << 23)
        )
        var entry = _dfa_lookup(cache, key)
        if entry < 0:
            entry = _dfa_build_transition(
                program, text, position, state_id, seed, key, cache
            )
            if entry < 0:
                return None
        var transition = cache.transitions[entry]
        if transition.match_source != -2:
            end = position
        if (
            cache.states[transition.target].count == 0
            or position == text.byte_length()
        ):
            return end
        state_id = transition.target
        position += 1
