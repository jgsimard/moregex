"""Priority-preserving Thompson NFA execution with optional payloads."""

from std.utils import StaticTuple
from std.builtin.globals import global_constant
from std.collections import MutSpan
from std.memory import Pointer

from ._nfa_program import (
    _NFA_ASSERT,
    _NFA_CAPTURE_END,
    _NFA_CAPTURE_START,
    _NFAInstruction,
    _runtime_instruction_accepts,
    _runtime_assertion_matches,
    _NFA_MATCH,
    _NFA_SPLIT,
)
from ._result import (
    _CaptureOffsets,
    _CaptureParticipation,
    _MatchSpan,
)


@fieldwise_init
struct _OrderedProgramView(TrivialRegisterPassable):
    """Read compiled instructions from immutable static storage."""

    var data: ImmPointer[_NFAInstruction, ImmStaticOrigin]

    @inline(.always)
    def __getitem__(self, index: Int) -> _NFAInstruction:
        return self.data[unsafe_offset=index]


@fieldwise_init
struct _NFAOrderedResult[slot_count: Int](ImplicitlyCopyable):
    var span: _MatchSpan
    var groups: UInt64
    var slots: StaticTuple[Int, Self.slot_count]


struct _OrderedBuffer[
    T: TrivialRegisterPassable, size: Int, origin: MutOrigin, views: Bool
](TrivialRegisterPassable):
    """Keep small value buffers and swap views of large buffers."""

    comptime Storage = MutSpan[
        Self.T, Self.origin
    ] if Self.views else StaticTuple[Self.T, Self.size]
    var data: Self.Storage

    @inline(.always)
    def __init__(out self, view: MutSpan[Self.T, Self.origin]):
        comptime if Self.views:
            self.data = rebind[Self.Storage](view)
        else:
            self.data = rebind[Self.Storage](StaticTuple[Self.T, Self.size]())

    @inline(.always)
    def __getitem__(self, index: Int) -> Self.T:
        comptime if Self.views:
            return rebind[MutSpan[Self.T, Self.origin]](self.data)[index]
        else:
            return rebind[StaticTuple[Self.T, Self.size]](self.data)[index]

    @inline(.always)
    def __setitem__(mut self, index: Int, value: Self.T):
        comptime if Self.views:
            rebind[MutSpan[Self.T, Self.origin]](self.data)[index] = value
        else:
            # Refine the conditional field type without copying its payload.
            var ptr = rebind[
                Pointer[StaticTuple[Self.T, Self.size], origin_of(self.data)]
            ](Pointer(to=self.data))
            ptr[][index] = value


@inline(.always)
def _add_ordered_closure[
    state_count: Int,
    slot_count: Int,
    track_groups: Bool,
    track_offsets: Bool,
](
    program: _OrderedProgramView,
    text: StringSpan,
    position: Int,
    initial: Int,
    thread_start: Int,
    initial_groups: UInt64,
    initial_slots: StaticTuple[Int, slot_count],
    mut states: _OrderedBuffer[Int, state_count, _, state_count > 64],
    mut starts: _OrderedBuffer[Int, state_count, _, state_count > 64],
    mut groups: _OrderedBuffer[UInt64, state_count, _, state_count > 64],
    mut slots: _OrderedBuffer[
        Int, state_count * slot_count, _, state_count > 64
    ],
    mut count: Int,
    mut seen: StaticTuple[Int, state_count],
    generation: Int,
):
    """Append an ordered epsilon closure carrying selected payloads."""
    var stack = StaticTuple[Int, 2 * state_count]()
    var stack_groups = StaticTuple[UInt64, 2 * state_count]()
    var stack_slots = StaticTuple[Int, 2 * state_count * slot_count]()
    var stack_count = 1
    stack[0] = initial
    comptime if track_groups:
        stack_groups[0] = initial_groups
    comptime if track_offsets:
        comptime for slot in range(slot_count):
            stack_slots[slot] = initial_slots[slot]

    while stack_count > 0:
        stack_count -= 1
        var pc = stack[stack_count]
        if seen[pc] == generation:
            continue
        seen[pc] = generation
        var thread_groups = UInt64(0)
        comptime if track_groups:
            thread_groups = stack_groups[stack_count]
        var values = StaticTuple[Int, slot_count]()
        comptime if track_offsets:
            comptime for slot in range(slot_count):
                values[slot] = stack_slots[stack_count * slot_count + slot]

        var instruction = program[pc]
        if instruction.kind == _NFA_SPLIT:
            stack[stack_count] = instruction.out2
            comptime if track_groups:
                stack_groups[stack_count] = thread_groups
            comptime if track_offsets:
                comptime for slot in range(slot_count):
                    stack_slots[stack_count * slot_count + slot] = values[slot]
            stack_count += 1
            stack[stack_count] = instruction.out1
            comptime if track_groups:
                stack_groups[stack_count] = thread_groups
            comptime if track_offsets:
                comptime for slot in range(slot_count):
                    stack_slots[stack_count * slot_count + slot] = values[slot]
            stack_count += 1
        elif instruction.kind == _NFA_ASSERT:
            if _runtime_assertion_matches(instruction.arg, text, position):
                stack[stack_count] = instruction.out1
                comptime if track_groups:
                    stack_groups[stack_count] = thread_groups
                comptime if track_offsets:
                    comptime for slot in range(slot_count):
                        stack_slots[stack_count * slot_count + slot] = values[
                            slot
                        ]
                stack_count += 1
        elif (
            instruction.kind == _NFA_CAPTURE_START
            or instruction.kind == _NFA_CAPTURE_END
        ):
            comptime if track_groups:
                thread_groups |= UInt64(1) << UInt64(instruction.arg - 1)
            comptime if track_offsets:
                var slot = 2 * (instruction.arg - 1)
                if instruction.kind == _NFA_CAPTURE_END:
                    slot += 1
                values[slot] = position
            stack[stack_count] = instruction.out1
            comptime if track_groups:
                stack_groups[stack_count] = thread_groups
            comptime if track_offsets:
                comptime for slot in range(slot_count):
                    stack_slots[stack_count * slot_count + slot] = values[slot]
            stack_count += 1
        else:
            states[count] = pc
            starts[count] = thread_start
            comptime if track_groups:
                groups[count] = thread_groups
            comptime if track_offsets:
                comptime for slot in range(slot_count):
                    slots[count * slot_count + slot] = values[slot]
            count += 1


@inline(.always)
def _first_match_index[
    state_count: Int,
](
    program: _OrderedProgramView,
    states: _OrderedBuffer[Int, state_count, _, state_count > 64],
    count: Int,
) -> Int:
    for i in range(count):
        if program[states[i]].kind == _NFA_MATCH:
            return i
    return -1


@inline(.always)
def _ordered_result[
    slot_count: Int
](
    start: Int,
    end: Int,
    groups: UInt64,
    slots: StaticTuple[Int, slot_count],
) -> _NFAOrderedResult[slot_count]:
    return _NFAOrderedResult(_MatchSpan(start, end), groups, slots)


@inline(.never)
def _execute_ordered_program[
    state_count: Int,
    slot_count: Int,
    track_groups: Bool,
    track_offsets: Bool,
    unanchored: Bool,
](
    program: _OrderedProgramView,
    text: StringSpan,
    search_start: Int,
    start_pc: Int,
) -> Optional[_NFAOrderedResult[slot_count]]:
    """Run one prioritized executor with compile-time-selected payloads."""
    # Each pair of views has one owner and lifetime, allowing descriptor swaps.
    var states_storage = Array[Int, 2 * state_count](uninitialized=True)
    var starts_storage = Array[Int, 2 * state_count](uninitialized=True)
    var groups_storage = Array[UInt64, 2 * state_count](uninitialized=True)
    var slots_storage = Array[Int, 2 * state_count * slot_count](
        uninitialized=True
    )
    var current = _OrderedBuffer[
        Int, state_count, origin_of(states_storage), state_count > 64
    ](states_storage[:state_count])
    var following = _OrderedBuffer[
        Int, state_count, origin_of(states_storage), state_count > 64
    ](states_storage[state_count:])
    var current_starts = _OrderedBuffer[
        Int, state_count, origin_of(starts_storage), state_count > 64
    ](starts_storage[:state_count])
    var following_starts = _OrderedBuffer[
        Int, state_count, origin_of(starts_storage), state_count > 64
    ](starts_storage[state_count:])
    var current_groups = _OrderedBuffer[
        UInt64, state_count, origin_of(groups_storage), state_count > 64
    ](groups_storage[:state_count])
    var following_groups = _OrderedBuffer[
        UInt64, state_count, origin_of(groups_storage), state_count > 64
    ](groups_storage[state_count:])
    var current_slots = _OrderedBuffer[
        Int,
        state_count * slot_count,
        origin_of(slots_storage),
        state_count > 64,
    ](slots_storage[: state_count * slot_count])
    var following_slots = _OrderedBuffer[
        Int,
        state_count * slot_count,
        origin_of(slots_storage),
        state_count > 64,
    ](slots_storage[state_count * slot_count :])
    var seen = StaticTuple[Int, state_count]()
    var empty_slots = StaticTuple[Int, slot_count]()
    var candidate_slots = StaticTuple[Int, slot_count]()
    for i in range(state_count):
        seen[i] = 0
    comptime if track_offsets:
        comptime for slot in range(slot_count):
            empty_slots[slot] = -1
            candidate_slots[slot] = -1

    var current_count = 0
    var generation = 1
    _add_ordered_closure[
        state_count,
        slot_count,
        track_groups,
        track_offsets,
    ](
        program,
        text,
        search_start,
        start_pc,
        search_start,
        0,
        empty_slots,
        current,
        current_starts,
        current_groups,
        current_slots,
        current_count,
        seen,
        generation,
    )

    var candidate_start = -1
    var candidate_end = -1
    var candidate_groups = UInt64(0)
    var position = search_start
    while True:
        var match_index = _first_match_index[state_count](
            program, current, current_count
        )
        if match_index >= 0:
            candidate_start = current_starts[match_index]
            candidate_end = position
            comptime if track_groups:
                candidate_groups = current_groups[match_index]
            comptime if track_offsets:
                comptime for slot in range(slot_count):
                    candidate_slots[slot] = current_slots[
                        match_index * slot_count + slot
                    ]
            current_count = match_index
            if current_count == 0:
                return _ordered_result(
                    candidate_start,
                    candidate_end,
                    candidate_groups,
                    candidate_slots,
                )

        if position >= text.byte_length():
            if candidate_start >= 0:
                return _ordered_result(
                    candidate_start,
                    candidate_end,
                    candidate_groups,
                    candidate_slots,
                )
            return None

        generation += 1
        var following_count = 0
        var value = Int(text.as_bytes()[position])
        for i in range(current_count):
            var pc = current[i]
            if _runtime_instruction_accepts(program[pc], value):
                var thread_groups = UInt64(0)
                comptime if track_groups:
                    thread_groups = current_groups[i]
                var thread_slots = StaticTuple[Int, slot_count]()
                comptime if track_offsets:
                    comptime for slot in range(slot_count):
                        thread_slots[slot] = current_slots[
                            i * slot_count + slot
                        ]
                _add_ordered_closure[
                    state_count,
                    slot_count,
                    track_groups,
                    track_offsets,
                ](
                    program,
                    text,
                    position + 1,
                    program[pc].out1,
                    current_starts[i],
                    thread_groups,
                    thread_slots,
                    following,
                    following_starts,
                    following_groups,
                    following_slots,
                    following_count,
                    seen,
                    generation,
                )
        comptime if unanchored:
            if candidate_start < 0:
                _add_ordered_closure[
                    state_count,
                    slot_count,
                    track_groups,
                    track_offsets,
                ](
                    program,
                    text,
                    position + 1,
                    start_pc,
                    position + 1,
                    0,
                    empty_slots,
                    following,
                    following_starts,
                    following_groups,
                    following_slots,
                    following_count,
                    seen,
                    generation,
                )

        if following_count == 0:
            if candidate_start >= 0:
                return _ordered_result(
                    candidate_start,
                    candidate_end,
                    candidate_groups,
                    candidate_slots,
                )
            comptime if not unanchored:
                return None
        var temporary = current
        current = following
        following = temporary
        var temporary_starts = current_starts
        current_starts = following_starts
        following_starts = temporary_starts
        comptime if track_groups:
            var temporary_groups = current_groups
            current_groups = following_groups
            following_groups = temporary_groups
        comptime if track_offsets:
            var temporary_slots = current_slots
            current_slots = following_slots
            following_slots = temporary_slots
        current_count = following_count
        position += 1


@inline(.always)
def _nfa_ordered_execute[
    state_count: Int,
    slot_count: Int,
    track_groups: Bool,
    track_offsets: Bool,
    program: StaticTuple[_NFAInstruction, state_count],
    start_pc: Int,
    unanchored: Bool,
](text: StringSpan, search_start: Int) -> Optional[
    _NFAOrderedResult[slot_count]
]:
    # Keep program values out of executor specialization keys and stack copies.
    ref code = global_constant[program]()
    var pointer = Pointer(to=code).unsafe_bitcast[_NFAInstruction]()
    var view = _OrderedProgramView(pointer)
    return _execute_ordered_program[
        state_count,
        slot_count,
        track_groups,
        track_offsets,
        unanchored,
    ](view, text, search_start, start_pc)


@inline(.always)
def _nfa_ordered_match[
    state_count: Int,
    program: StaticTuple[_NFAInstruction, state_count],
    start_pc: Int,
    unanchored: Bool,
](text: StringSpan, search_start: Int) -> Optional[_MatchSpan]:
    var result = _nfa_ordered_execute[
        state_count, 1, False, False, program, start_pc, unanchored
    ](text, search_start)
    return result.unsafe_value().span if result else None


@inline(.always)
def _nfa_ordered_capture_participation[
    state_count: Int,
    program: StaticTuple[_NFAInstruction, state_count],
    start_pc: Int,
    unanchored: Bool,
](text: StringSpan, search_start: Int) -> Optional[_CaptureParticipation]:
    var result = _nfa_ordered_execute[
        state_count, 1, True, False, program, start_pc, unanchored
    ](text, search_start)
    if not result:
        return None
    var found = result.unsafe_value()
    return _CaptureParticipation(found.span, found.groups)


@inline(.always)
def _nfa_ordered_capture_match[
    state_count: Int,
    capture_count: Int,
    program: StaticTuple[_NFAInstruction, state_count],
    start_pc: Int,
    unanchored: Bool,
](text: StringSpan, search_start: Int) -> Optional[
    _CaptureOffsets[capture_count]
]:
    comptime assert capture_count > 0
    comptime slot_count = 2 * capture_count
    var result = _nfa_ordered_execute[
        state_count,
        slot_count,
        False,
        True,
        program,
        start_pc,
        unanchored,
    ](text, search_start)
    if not result:
        return None
    var found = result.unsafe_value()
    var starts = StaticTuple[Int, capture_count + 1]()
    var ends = StaticTuple[Int, capture_count + 1]()
    starts[0] = found.span.start
    ends[0] = found.span.end
    comptime for group in range(capture_count):
        starts[group + 1] = found.slots[2 * group]
        ends[group + 1] = found.slots[2 * group + 1]
    return _CaptureOffsets(starts, ends)
