"""Ordered Aho-Corasick literal search with compile-time immutable tables."""
from std.os import abort
from std.memory import pack_bits
from std.bit import byte_swap, count_trailing_zeros
from std.sys import Endian
from ._simd import CLASS_SIMD_WIDTH
from ._ast import RegexNode, LiteralNode, OrNode
from ._table import _freeze, _TableResult
from ._result import _MatchSpan

comptime _TRIE_NODE_BYTES = 24
comptime _TRIE_EDGE_BYTES = 6
# Sparse states reuse their unused dense-row field for the live prefix depth.
comptime _TRIE_SPARSE_ROW = 1 << 27
# Dense transitions mark failure edges so anchored walks can reject them
# without loading and decoding the destination state's prefix depth.
comptime _TRIE_FALLBACK_EDGE = 1 << 27
comptime _TRIE_DENSE_ROW_BYTES = 256 * 4
comptime _TRIE_MAX_DENSE_ROWS = 1024


def _packed_trie_word(value: Int) -> UInt32:
    if value < -1 or value >= (1 << 28) - 1:
        abort("literal automaton table exceeds the packed integer budget")
    var unsigned = UInt32(value + 1)
    var packed = (
        (unsigned & 0x7F)
        | ((unsigned & 0x3F80) << 1)
        | ((unsigned & 0x1FC000) << 2)
        | ((unsigned & 0xFE00000) << 3)
    )
    comptime if Endian.native() == .big:
        packed = byte_swap(packed)
    return packed


def _packed_trie_char(value: UInt8) -> UInt16:
    # Store the low seven bits followed by the high bit.
    var unsigned = UInt16(value)
    var packed = (unsigned & 127) | ((unsigned & 128) << 1)
    comptime if Endian.native() == .big:
        packed = byte_swap(packed)
    return packed


def _write_trie_int(mut buffer: String, offset: Int, value: Int):
    # Every stored byte is seven-bit ASCII. Offsets need not be aligned.
    buffer.unsafe_ptr_mut().unsafe_offset(offset).unsafe_bitcast[
        UInt32
    ]().unsafe_store[alignment=1](_packed_trie_word(value))


def _pack_trie_int(value: Int) -> String:
    var result = String(unsafe_uninit_length=4)
    _write_trie_int(result, 0, value)
    return result


@inline(.always)
def _trie_int(data: StaticString, offset: Int) -> Int:
    # Builder-owned offsets always address four complete bytes. One unaligned
    # load replaces four individual byte loads and bounds checks.
    var raw = (
        data.unsafe_ptr()
        .unsafe_offset(offset)
        .unsafe_bitcast[UInt32]()
        .unsafe_load[alignment=1]()
    )
    comptime if Endian.native() == .big:
        raw = byte_swap(raw)
    return (
        Int(
            (raw & 0x7F)
            | ((raw >> 1) & 0x3F80)
            | ((raw >> 2) & 0x1FC000)
            | ((raw >> 3) & 0xFE00000)
        )
        - 1
    )


@inline(.always)
def _trie_byte(data: StaticString, offset: Int) -> Int:
    var raw = (
        data.unsafe_ptr()
        .unsafe_offset(offset)
        .unsafe_bitcast[UInt16]()
        .unsafe_load[alignment=1]()
    )
    comptime if Endian.native() == .big:
        raw = byte_swap(raw)
    return Int((raw & 127) | ((raw >> 1) & 128))


def _literal_tree(nodes: List[RegexNode], root: Int) -> Bool:
    ref node = nodes[root]
    if node.isa[LiteralNode]():
        return True
    if node.isa[OrNode]():
        ref choices = node[OrNode]
        for i in range(choices.count):
            if not _literal_tree(nodes, choices.options[i]):
                return False
        return True
    return False


def _tree_literals(nodes: List[RegexNode], root: Int, mut result: List[String]):
    ref node = nodes[root]
    if node.isa[LiteralNode]():
        result.append(node[LiteralNode].value)
    else:
        ref choices = node[OrNode]
        for i in range(choices.count):
            _tree_literals(nodes, choices.options[i], result)


@fieldwise_init
struct _TrieBuild(Copyable):
    var nodes: String
    var edges: String
    var dense: String
    var maximum: Int


# Keep construction metadata together so node creation appends once.
@fieldwise_init
struct _TrieBuilderState(TrivialRegisterPassable):
    var row: Int
    var head: Int
    var failure: Int
    var rank: Int
    var length: Int
    var depth: Int


# Construction uses dense shallow rows and sparse siblings below them.
def _builder_transition(
    states: ImmPointer[_TrieBuilderState, _],
    dense: ImmPointer[Int, _],
    links: ImmPointer[UInt64, _],
    state: Int,
    value: Int,
) -> Int:
    # Every index comes from this builder; no storage resizes during lookup.
    ref node = states[unsafe_offset=state]
    if node.row >= 0:
        return dense[unsafe_offset=node.row + value]
    var edge = node.head
    while edge >= 0:
        var link = links[unsafe_offset=edge]
        if Int(link & 255) == value:
            return edge + 1
        edge = Int(link >> 8) - 1
    return -1


@inline(.always)
def _insert_trie_word(
    mut states: List[_TrieBuilderState],
    mut lookup_dense: List[Int],
    mut links: List[UInt64],
    bytes: Span[UInt8, _],
    rank: Int,
):
    var input = bytes.unsafe_ptr()
    var word_length = len(bytes)
    var position = 0
    var state = 0
    # The prefix walk cannot resize these arrays, so borrow storage once.
    var existing_states = states.unsafe_ptr().as_imm()
    var existing_dense = lookup_dense.unsafe_ptr().as_imm()
    var existing_links = links.unsafe_ptr().as_imm()
    while position < word_length:
        var target = _builder_transition(
            existing_states,
            existing_dense,
            existing_links,
            state,
            Int(input[unsafe_offset=position]),
        )
        if target < 0:
            break
        state = target
        position += 1
    # After the first missing edge, every remaining byte creates a node.
    if position < word_length:
        var count = word_length - position
        var first_state = len(states)
        var first_edge = len(links)
        if count > _TRIE_FALLBACK_EDGE - 1 - first_state:
            abort("literal automaton table exceeds the packed integer budget")
        var parent_row = states[state].row
        var parent_head = states[state].head
        if parent_row >= 0:
            lookup_dense[
                parent_row + Int(input[unsafe_offset=position])
            ] = first_state
        var first_row = -1
        if state == 0:
            first_row = len(lookup_dense)
            lookup_dense.resize(first_row + 256, -1)
            if count > 1:
                lookup_dense[
                    first_row + Int(input[unsafe_offset=position + 1])
                ] = (first_state + 1)
        states[state].head = first_edge
        states.resize(unsafe_uninit_length=first_state + count)
        links.resize(unsafe_uninit_length=first_edge + count)
        var new_states = states.unsafe_ptr()
        var new_links = links.unsafe_ptr()
        # Initialize every new slot before linking failures or reading it.
        for offset in range(count):
            var head = first_edge + offset + 1 if offset + 1 < count else -1
            new_states[unsafe_offset=first_state + offset] = _TrieBuilderState(
                first_row if offset == 0 else -1,
                head,
                0,
                -1,
                0,
                position + offset + 1,
            )
            var following = parent_head + 1 if offset == 0 else 0
            new_links[unsafe_offset=first_edge + offset] = UInt64(
                input[unsafe_offset=position + offset]
            ) | (UInt64(following) << 8)
        state = first_state + count - 1
    ref terminal = states[state]
    if terminal.rank < 0:
        terminal.rank = rank
        terminal.length = word_length


def _build_trie(patterns: List[String], source: String = "") -> _TrieBuild:
    var states = List[_TrieBuilderState](
        length=1, fill=_TrieBuilderState(0, -1, 0, -1, 0, 0)
    )
    var lookup_dense = List[Int](length=256, fill=-1)
    # One edge creates one state, so edge i always targets state i + 1.
    # The low byte holds the character; upper bits hold next-edge + 1.
    var links = List[UInt64]()
    var maximum = 0
    var rank = 0
    var source_position = 0
    var source_bytes = source.unsafe_ptr()
    while rank < len(patterns) or source_position < source.byte_length():
        var word_length: Int
        if source.byte_length() > 0:
            # Source was validated as nonempty literal choices. Borrow each
            # word directly; do not allocate a List[String] for a dictionary.
            var end = source_position
            while end < source.byte_length() and source_bytes[
                unsafe_offset=end
            ] != UInt8(ord("|")):
                end += 1
            var begin = source_position
            source_position = end + 1
            if source_bytes[unsafe_offset=begin] == UInt8(ord("(")):
                begin += 3
                end -= 1
            word_length = end - begin
            _insert_trie_word(
                states, lookup_dense, links, source.as_bytes()[begin:end], rank
            )
        else:
            word_length = patterns[rank].byte_length()
            _insert_trie_word(
                states, lookup_dense, links, patterns[rank].as_bytes(), rank
            )
        maximum = max(maximum, word_length)
        rank += 1
    # State and edge counts are now fixed. All indices below come from this
    # trie, so reuse their storage for failure links and serialization.
    var state_count = len(states)
    var link_count = len(links)
    var lookup_count = len(lookup_dense)
    var state_data = states.unsafe_ptr()
    var link_data = links.unsafe_ptr().as_imm()
    var dense_data = lookup_dense.unsafe_ptr().as_imm()
    var queue = List[Int]()
    var edge = state_data[unsafe_offset=0].head
    while edge >= 0:
        queue.append(edge + 1)
        edge = Int(link_data[unsafe_offset=edge] >> 8) - 1
    var index = 0
    while index < len(queue):
        var state = queue[index]
        index += 1
        # At a given end position the longest output has the earliest start.
        # The state's own terminal is longer than every failure output;
        # duplicates already retain the first pattern's rank.
        ref metadata = state_data[unsafe_offset=state]
        var failure = metadata.failure
        edge = metadata.head
        if metadata.rank < 0:
            var inherited = state_data[unsafe_offset=failure]
            metadata.rank = inherited.rank
            metadata.length = inherited.length
        while edge >= 0:
            var child = edge + 1
            var fallback = failure
            var value = Int(link_data[unsafe_offset=edge] & 255)
            var next_state = _builder_transition(
                state_data.as_imm(), dense_data, link_data, fallback, value
            )
            while fallback != 0 and next_state < 0:
                fallback = state_data[unsafe_offset=fallback].failure
                next_state = _builder_transition(
                    state_data.as_imm(), dense_data, link_data, fallback, value
                )
            state_data[unsafe_offset=child].failure = max(0, next_state)
            queue.append(child)
            edge = Int(link_data[unsafe_offset=edge] >> 8) - 1
    # Dense transitions avoid sibling searches in frequently visited shallow
    # states. Bound their total storage and retain sparse rows deeper down.
    var rows = lookup_count // 256
    var expanded = List[Int]()
    for state in range(state_count):
        ref metadata = state_data[unsafe_offset=state]
        if metadata.row >= 0 or metadata.depth > 3:
            continue
        var count = 0
        edge = metadata.head
        while edge >= 0:
            count += 1
            edge = Int(link_data[unsafe_offset=edge] >> 8) - 1
        if count >= 8 and rows < _TRIE_MAX_DENSE_ROWS:
            expanded.append(state)
            rows += 1
    var nodes = String(unsafe_uninit_length=state_count * _TRIE_NODE_BYTES)
    var edges = String(unsafe_uninit_length=link_count * _TRIE_EDGE_BYTES)
    var dense = String(unsafe_uninit_length=rows * 256 * 4)
    # The buffers never resize after allocation. Acquire unique writable
    # storage once instead of repeating String's mutability checks per field.
    var node_words = nodes.unsafe_ptr_mut().unsafe_bitcast[UInt32]()
    var edge_bytes = edges.unsafe_ptr_mut()
    var dense_words = dense.unsafe_ptr_mut().unsafe_bitcast[UInt32]()
    var edge_offset = 0
    var dense_offset = 0
    var expanded_index = 0
    # Distinct outgoing bytes bound fanout by 256. Reuse sorting storage
    # across states; only the written prefix participates in sorting/output.
    var ordered = Array[Int, 256](uninitialized=True)
    for state in range(state_count):
        ref metadata = state_data[unsafe_offset=state]
        var ordered_count = 0
        edge = metadata.head
        while edge >= 0:
            ordered[ordered_count] = edge
            ordered_count += 1
            var item = ordered_count - 1
            while item > 0 and (
                link_data[unsafe_offset=ordered[item]] & 255
            ) < (link_data[unsafe_offset=ordered[item - 1]] & 255):
                var previous = ordered[item - 1]
                ordered[item - 1] = ordered[item]
                ordered[item] = previous
                item -= 1
            edge = Int(link_data[unsafe_offset=edge] >> 8) - 1
        var row = _TRIE_SPARSE_ROW + metadata.depth
        var source_row = metadata.row
        var expand = (
            expanded_index < len(expanded) and expanded[expanded_index] == state
        )
        if expand:
            expanded_index += 1
        if source_row >= 0:
            row = dense_offset + metadata.depth
            # A shallow non-root state always fails directly to the root.
            for value in range(256):
                var next_state = dense_data[unsafe_offset=source_row + value]
                var inherited = next_state < 0
                if next_state < 0 and state != 0:
                    next_state = dense_data[unsafe_offset=value]
                dense_words[
                    unsafe_offset=dense_offset // 4
                ] = _packed_trie_word(
                    max(0, next_state)
                    | (_TRIE_FALLBACK_EDGE if inherited else 0)
                )
                dense_offset += 4
        elif expand:
            row = dense_offset + metadata.depth
            for value in range(256):
                var fallback = state
                var next_state = _builder_transition(
                    state_data.as_imm(), dense_data, link_data, fallback, value
                )
                var inherited = next_state < 0
                while next_state < 0 and fallback != 0:
                    fallback = state_data[unsafe_offset=fallback].failure
                    next_state = _builder_transition(
                        state_data.as_imm(),
                        dense_data,
                        link_data,
                        fallback,
                        value,
                    )
                dense_words[
                    unsafe_offset=dense_offset // 4
                ] = _packed_trie_word(
                    max(0, next_state)
                    | (_TRIE_FALLBACK_EDGE if inherited else 0)
                )
                dense_offset += 4
        var node_offset = state * 6
        node_words[unsafe_offset=node_offset] = _packed_trie_word(edge_offset)
        node_words[unsafe_offset=node_offset + 1] = _packed_trie_word(
            ordered_count
        )
        node_words[unsafe_offset=node_offset + 2] = _packed_trie_word(
            metadata.failure
        )
        node_words[unsafe_offset=node_offset + 3] = _packed_trie_word(row)
        node_words[unsafe_offset=node_offset + 4] = _packed_trie_word(
            metadata.rank
        )
        node_words[unsafe_offset=node_offset + 5] = _packed_trie_word(
            metadata.length
        )
        for position in range(ordered_count):
            var item = ordered[position]
            edge_bytes.unsafe_offset(edge_offset).unsafe_bitcast[
                UInt16
            ]().unsafe_store[alignment=1](
                _packed_trie_char(UInt8(link_data[unsafe_offset=item] & 255))
            )
            edge_bytes.unsafe_offset(edge_offset + 2).unsafe_bitcast[
                UInt32
            ]().unsafe_store[alignment=1](_packed_trie_word(item + 1))
            edge_offset += _TRIE_EDGE_BYTES
    return _TrieBuild(nodes, edges, dense, maximum)


def _trie_tags(ids: List[Int]) -> String:
    var result = String(unsafe_uninit_length=len(ids) * 4)
    var words = result.unsafe_ptr_mut().unsafe_bitcast[UInt32]()
    var word_index = 0
    for tag in ids:
        words.unsafe_offset(word_index).unsafe_store[alignment=1](
            _packed_trie_word(tag)
        )
        word_index += 1
    return result


@fieldwise_init
struct _TrieProgram(ImplicitlyCopyable):
    var nodes: StaticString
    var edges: StaticString
    var dense: StaticString
    var tags: StaticString
    var maximum: Int


def _trie_key(patterns: List[String]) -> String:
    # A static byte key shares tables even when callers construct separate
    # lists. Length prefixes preserve empty patterns, NULs and pattern order.
    var size = 4 * len(patterns)
    for pattern in patterns:
        size += pattern.byte_length()
    var key = String(unsafe_uninit_length=size)
    var offset = 0
    for pattern in patterns:
        _write_trie_int(key, offset, pattern.byte_length())
        offset += 4
        var bytes = key.unsafe_as_bytes_mut()
        bytes[offset : offset + pattern.byte_length()].copy_from(
            pattern.as_bytes()
        )
        offset += pattern.byte_length()
    return key


def _trie_key_values(key: StaticString) -> List[String]:
    var values = List[String]()
    var offset = 0
    while offset < key.byte_length():
        var length = _trie_int(key, offset)
        offset += 4
        values.append(String(key[byte = offset : offset + length]))
        offset += length
    return values^


@inline(.always)
def _trie_core[key: StaticString]() -> _TrieProgram:
    # Share the expensive tables across tags, count and span operations.
    comptime built = _build_trie(_trie_key_values(key))
    return _TrieProgram(
        _freeze[built.nodes](),
        _freeze[built.edges](),
        _freeze[built.dense](),
        StaticString(""),
        built.maximum,
    )


def _run_profile(patterns: List[String]) -> Array[Int, 3]:
    # This cheap scan must not rebuild the automaton to select the SIMD path.
    var minimum = CLASS_SIMD_WIDTH // 2
    var low = 255
    var high = 0
    for pattern in patterns:
        minimum = min(minimum, pattern.byte_length())
        if minimum < 8:
            return [0, 0, 255]
        for byte in pattern.as_bytes():
            low = min(low, Int(byte))
            high = max(high, Int(byte))
    # A broad byte range still rejects word separators when it excludes ASCII
    # whitespace. UTF-8 dictionary entries must not disable that useful scan.
    if (
        len(patterns) > 0
        and CLASS_SIMD_WIDTH <= 64
        and (high - low < 128 or low > 32)
    ):
        return [minimum, low, high]
    return [0, 0, 255]


@inline(.always)
def _trie_program[patterns: List[String], ids: List[Int]]() -> _TrieProgram:
    comptime tags = _trie_tags(ids)
    comptime key = _freeze[_trie_key(patterns)]()
    var program = _trie_core[key]()
    program.tags = _freeze[tags]()
    return program


@inline(.always)
def _trie_transition(program: _TrieProgram, state: Int, value: Int) -> Int:
    var count = _trie_int(program.nodes, state * _TRIE_NODE_BYTES + 4)
    if count == 0:
        return -1
    var base = _trie_int(program.nodes, state * _TRIE_NODE_BYTES)
    if count <= 4:
        for i in range(count):
            var offset = base + i * _TRIE_EDGE_BYTES
            if _trie_byte(program.edges, offset) == value:
                return _trie_int(program.edges, offset + 2)
        return -1
    var low = 0
    var high = count
    while low < high:
        var middle = (low + high) // 2
        var offset = base + middle * _TRIE_EDGE_BYTES
        var byte = _trie_byte(program.edges, offset)
        if byte == value:
            return _trie_int(program.edges, offset + 2)
        if byte < value:
            low = middle + 1
        else:
            high = middle
    return -1


@inline(.always)
def _trie_step(program: _TrieProgram, initial: Int, value: Int) -> Int:
    var state = initial
    while True:
        var offset = state * _TRIE_NODE_BYTES
        var row = _trie_int(program.nodes, offset + 12)
        if row < _TRIE_SPARSE_ROW:
            return _trie_int(
                program.dense, (row & ~(_TRIE_DENSE_ROW_BYTES - 1)) + value * 4
            ) & (_TRIE_FALLBACK_EDGE - 1)
        var next = _trie_transition(program, state, value)
        if next >= 0:
            return next
        # The root always has a complete dense row, so this loop terminates.
        state = _trie_int(program.nodes, offset + 8)


def _run_shifts(minimum: Int) -> List[Int]:
    var shifts = List[Int]()
    var length = 1
    while length < minimum:
        var shift = min(length, minimum - length)
        shifts.append(shift)
        length += shift
    return shifts^


def _trie_prefixes(patterns: List[String]) -> List[Int]:
    """Bounded, folded prefix fingerprints; the trie verifies original bytes."""
    var result = List[Int]()
    if len(patterns) == 0 or len(patterns) > 64:
        return result^
    var width = 3
    for pattern in patterns:
        width = min(width, pattern.byte_length())
    if width < 2:
        return result^
    # The first entry records the number of bytes in each fingerprint.
    result.append(width)
    for pattern in patterns:
        var prefix = 0
        for position in range(width):
            prefix |= (Int(pattern.as_bytes()[position]) | 32) << (position * 8)
        var seen = False
        for i in range(1, len(result)):
            seen = seen or result[i] == prefix
        if not seen:
            result.append(prefix)
    return result^


def _trie_prefix_tables(prefixes: List[Int]) -> Array[SIMD[.uint8, 16], 6]:
    """Eight conservative buckets correlate the low and high prefix nibbles."""
    var tables = Array[SIMD[.uint8, 16], 6](fill=SIMD[.uint8, 16](0))
    for i in range(1, len(prefixes)):
        var flag = UInt8(1 << ((prefixes[i] & 255) % 8))
        for position in range(prefixes[0]):
            var byte = (prefixes[i] >> (position * 8)) & 255
            tables[position * 2][byte & 15] |= flag
            tables[position * 2 + 1][byte >> 4] |= flag
    return tables^


@inline(.always)
def _trie_prefix_mask[
    prefixes: List[Int]
](text: StringSpan, offset: Int) -> UInt64:
    comptime width = CLASS_SIMD_WIDTH
    var matched = SIMD[.bool, width](fill=False)
    comptime if len(prefixes) <= 9:
        # Deduplication collapses enumerated case variants to a handful of
        # exact fingerprints, avoiding a compare for every original pattern.
        comptime for i in range(1, len(prefixes)):
            var branch = SIMD[.bool, width](fill=True)
            comptime for position in range(prefixes[0]):
                var values = text.unsafe_ptr().unsafe_load[
                    width=width, alignment=1
                ](offset + position) | UInt8(32)
                comptime expected = UInt8((prefixes[i] >> (position * 8)) & 255)
                branch &= values.eq(expected)
            matched |= branch
    else:
        comptime tables = _trie_prefix_tables(prefixes)
        var accepted = SIMD[.uint8, width](255)
        comptime for position in range(prefixes[0]):
            var values = text.unsafe_ptr().unsafe_load[
                width=width, alignment=1
            ](offset + position) | UInt8(32)
            comptime lows = tables[position * 2]
            comptime highs = tables[position * 2 + 1]
            accepted &= lows._dynamic_shuffle(
                values & UInt8(15)
            ) & highs._dynamic_shuffle(values >> 4)
        matched = accepted.ne(UInt8(0))
    return UInt64(pack_bits(matched))


@inline(.always)
def _next_trie_prefix[
    prefixes: List[Int]
](text: StringSpan, var start: Int, mut base: Int, mut mask: UInt64) -> Int:
    comptime width = CLASS_SIMD_WIDTH
    comptime prefix_width = prefixes[0]
    while True:
        if start >= base + width:
            if start + width + prefix_width - 1 > text.byte_length():
                return start
            base = start
            mask = _trie_prefix_mask[prefixes](text, base)
        var hits = mask >> UInt64(start - base)
        if hits != 0:
            return start + Int(count_trailing_zeros(hits))
        start = base + width


@fieldwise_init
struct _TrieHit(TrivialRegisterPassable):
    var end: Int
    var rank: Int


@inline(.always)
def _trie_match_at[
    dense: Bool = True
](program: _TrieProgram, text: StringSpan, start: Int) -> _TrieHit:
    """Verify one candidate without failure links or later-starting outputs."""
    # Callers exclude empty patterns. Peel the root transition so the hot
    # loop never reloads its known-empty terminal or dense-row metadata.
    if start >= text.byte_length():
        return _TrieHit(-1, -1)
    var state = _trie_int(program.dense, Int(text.as_bytes()[start]) * 4)
    if state >= _TRIE_FALLBACK_EDGE:
        return _TrieHit(-1, -1)
    var position = start + 1
    var best_rank = -1
    var best_end = -1
    while True:
        var offset = state * _TRIE_NODE_BYTES
        var rank = _trie_int(program.nodes, offset + 16)
        if (
            rank >= 0
            and _trie_int(program.nodes, offset + 20) == position - start
        ):
            if best_rank < 0 or rank < best_rank:
                best_rank = rank
                best_end = position
                if rank == 0:
                    break
        if position == text.byte_length():
            break
        var value = Int(text.as_bytes()[position])
        comptime if dense:
            var row = _trie_int(program.nodes, offset + 12)
            if row < _TRIE_SPARSE_ROW:
                state = _trie_int(
                    program.dense,
                    (row & ~(_TRIE_DENSE_ROW_BYTES - 1)) + value * 4,
                )
                if state >= _TRIE_FALLBACK_EDGE:
                    break
            else:
                state = _trie_transition(program, state, value)
                if state < 0:
                    break
        else:
            state = _trie_transition(program, state, value)
            if state < 0:
                break
        position += 1
    return _TrieHit(best_end, best_rank)


@inline(.always)
def _trie_prefix_find[
    prefixes: List[Int]
](
    program: _TrieProgram,
    text: StringSpan,
    var start: Int,
    mut base: Int,
    mut mask: UInt64,
) -> Optional[_TableResult]:
    var rejected = 0
    var batch_start = start
    while start < text.byte_length():
        start = _next_trie_prefix[prefixes](text, start, base, mask)
        var found = _trie_match_at[len(prefixes) > 9](program, text, start)
        if found.end >= 0:
            return _TableResult(
                _MatchSpan(start, found.end),
                _trie_int(program.tags, found.rank * 4),
                List[Int](),
            )
        start += 1
        if program.maximum >= 16:
            rejected += 1
            if rejected == 8:
                # Long shared prefixes can make dense candidate verification
                # expensive. Short verifiers stay on the vector path.
                if start - batch_start <= CLASS_SIMD_WIDTH:
                    return _trie_find(program, text, start)
                rejected = 0
                batch_start = start
    return None


@inline(.always)
def _next_literal_run[
    minimum: Int, low: Int, high: Int
](text: StringSpan, start: Int) -> Int:
    """Find a necessary literal prefix; overlapping blocks cover boundary starts.
    """
    var position = start
    comptime width = CLASS_SIMD_WIDTH
    while position + width <= text.byte_length():
        var values = text.unsafe_ptr().unsafe_load[width=width, alignment=1](
            position
        )
        var matching = UInt64(
            pack_bits(values.ge(UInt8(low)) & values.le(UInt8(high)))
        )
        comptime shifts = _run_shifts(minimum)
        comptime for i in range(len(shifts)):
            comptime shift = shifts[i]
            matching &= matching << UInt64(shift)
        if matching != 0:
            return position + Int(count_trailing_zeros(matching)) - minimum + 1
        position += width - minimum + 1
    var length = 0
    while position < text.byte_length():
        var value = Int(text.as_bytes()[position])
        length = length + 1 if low <= value <= high else 0
        if length >= minimum:
            return position - minimum + 1
        position += 1
    return -1


@inline(.never)
def _trie_find[
    run_minimum: Int = 0,
    run_low: Int = 0,
    run_high: Int = 255,
    single_pattern: Bool = False,
    prefixes: List[Int] = List[Int](),
](program: _TrieProgram, text: StringSpan, start: Int) -> Optional[
    _TableResult
]:
    if start > text.byte_length():
        return None
    comptime if len(prefixes) > 0 and CLASS_SIMD_WIDTH <= 64:
        var base = -CLASS_SIMD_WIDTH
        var mask = UInt64(0)
        return _trie_prefix_find[prefixes](program, text, start, base, mask)
    var state = 0
    var best_start = -1
    var best_end = -1
    var best_rank = -1
    var best_tag = -1
    var position = start
    while True:
        comptime if run_minimum > 0:
            # Skip only with no live prefix and no pending ordered match.
            if state == 0 and best_start < 0:
                position = _next_literal_run[run_minimum, run_low, run_high](
                    text, position
                )
                if position < 0:
                    return None
        var offset = state * _TRIE_NODE_BYTES
        var rank = _trie_int(program.nodes, offset + 16)
        if rank >= 0:
            var match_start = position - _trie_int(program.nodes, offset + 20)
            if (
                best_start < 0
                or match_start < best_start
                or (match_start == best_start and rank < best_rank)
            ):
                best_start = match_start
                best_end = position
                best_rank = rank
                comptime if single_pattern:
                    best_tag = 0
                else:
                    best_tag = _trie_int(program.tags, rank * 4)
        if best_start >= 0:
            var row = _trie_int(program.nodes, offset + 12)
            # Dense-row offsets are aligned; their low bits hold the depth.
            # Failure prefixes are shorter than this longest live prefix.
            var depth = (
                row - _TRIE_SPARSE_ROW if row
                >= _TRIE_SPARSE_ROW else row & (_TRIE_DENSE_ROW_BYTES - 1)
            )
            if (
                position >= best_start + program.maximum
                or position == text.byte_length()
                or position - depth > best_start
            ):
                return _TableResult(
                    _MatchSpan(best_start, best_end), best_tag, List[Int]()
                )
        if position == text.byte_length():
            return None
        var value = Int(text.as_bytes()[position])
        state = _trie_step(program, state, value)
        position += 1


def _trie_count[
    spans: Bool,
    run_minimum: Int = 0,
    run_low: Int = 0,
    run_high: Int = 255,
    single_pattern: Bool = False,
    prefixes: List[Int] = List[Int](),
](program: _TrieProgram, text: StringSpan) -> Int:
    var total = 0
    var offset = 0
    var last_end = -1
    comptime if single_pattern and run_minimum == 0 and len(prefixes) == 0:
        if _trie_int(program.nodes, 16) < 0:
            # Dense dictionaries usually match at the next non-separator.
            # Walk each candidate directly; switch back to Aho-Corasick after
            # consecutive misses so sparse/shared-prefix inputs stay bounded.
            var rejected = 0
            while offset < text.byte_length():
                var hit = _trie_match_at(program, text, offset)
                var match_start = offset
                if hit.end < 0:
                    offset += 1
                    rejected += 1
                    if rejected < 8:
                        continue
                    var result = _trie_find[0, 0, 255, True](
                        program, text, offset
                    )
                    if not result:
                        return total
                    ref found = result.unsafe_value()
                    match_start = found.span.start
                    hit.end = found.span.end
                var size = hit.end - match_start
                total += size if spans else 1
                offset = hit.end
                rejected = 0
            return total
    # A single vector can contain several non-overlapping matches. Keep its
    # candidate mask across searches instead of loading the same bytes again.
    var prefix_base = -CLASS_SIMD_WIDTH
    var prefix_mask = UInt64(0)
    while offset <= text.byte_length():
        var result: Optional[_TableResult]
        comptime if len(prefixes) > 0 and CLASS_SIMD_WIDTH <= 64:
            result = _trie_prefix_find[prefixes](
                program, text, offset, prefix_base, prefix_mask
            )
        else:
            result = _trie_find[run_minimum, run_low, run_high, single_pattern](
                program, text, offset
            )
        if not result:
            break
        ref found = result.unsafe_value()
        var size = found.span.end - found.span.start
        if size == 0 and found.span.end == last_end:
            offset = found.span.end + 1
            continue
        total += size if spans else 1
        last_end = found.span.end
        offset = found.span.end if size > 0 else found.span.end + 1
    return total


@inline(.always)
def _trie_prepared_count[
    patterns: List[String], ids: List[Int], spans: Bool
](text: StringSpan) -> Int:
    comptime profile = _run_profile(patterns)
    comptime prefixes = _trie_prefixes(patterns)
    return _trie_count[
        spans, profile[0], profile[1], profile[2], True, prefixes
    ](_trie_program[patterns, ids](), text)


@inline(.always)
def _trie_prepared_find[
    patterns: List[String], ids: List[Int]
](text: StringSpan, start: Int) -> Optional[_TableResult]:
    comptime profile = _run_profile(patterns)
    comptime prefixes = _trie_prefixes(patterns)
    return _trie_find[profile[0], profile[1], profile[2], False, prefixes](
        _trie_program[patterns, ids](), text, start
    )


@inline(.always)
def _trie_full(program: _TrieProgram, text: StringSpan) -> Bool:
    if text.byte_length() > program.maximum:
        return False
    var state = 0
    for value in text.as_bytes():
        state = _trie_step(program, state, Int(value))
    var offset = state * _TRIE_NODE_BYTES
    # Failure outputs are valid full matches only when they cover all input.
    return (
        _trie_int(program.nodes, offset + 16) >= 0
        and _trie_int(program.nodes, offset + 20) == text.byte_length()
    )
