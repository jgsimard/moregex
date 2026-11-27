"""Ordered Aho-Corasick literal search with compile-time immutable tables."""
from std.collections import Dict
from std.os import abort
from ._ast import RegexNode, LiteralNode, OrNode
from ._table import _freeze, _TableResult
from ._result import _MatchSpan

comptime _TRIE_NODE_BYTES = 24
comptime _TRIE_EDGE_BYTES = 6


def _pack_trie_int(value: Int) -> String:
    # Four seven-bit bytes cover the checked program budget. Keeping these
    # bytes ASCII lets them share the existing compile-time freezing path.
    if value < -1 or value >= (1 << 28) - 1:
        abort("literal automaton table exceeds the packed integer budget")
    var result = String()
    var unsigned = value + 1
    for _ in range(4):
        result += chr(unsigned & 127)
        unsigned >>= 7
    return result


@inline(.always)
def _trie_int(data: StaticString, offset: Int) -> Int:
    # Builder-owned offsets always address four complete bytes. One unaligned
    # load replaces four individual byte loads and bounds checks.
    var raw = data.unsafe_ptr().unsafe_load[width=4, alignment=1](offset)
    return (
        Int(raw[0])
        | (Int(raw[1]) << 7)
        | (Int(raw[2]) << 14)
        | (Int(raw[3]) << 21)
    ) - 1


@inline(.always)
def _trie_byte(data: StaticString, offset: Int) -> Int:
    var raw = data.unsafe_ptr().unsafe_load[width=2, alignment=1](offset)
    return Int(raw[0]) | (Int(raw[1]) << 7)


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


def _build_trie(patterns: List[String]) -> _TrieBuild:
    var transitions = Dict[Int, Int]()
    var heads = List[Int](length=1, fill=-1)
    var failures = List[Int](length=1, fill=0)
    var ranks = List[Int](length=1, fill=-1)
    var lengths = List[Int](length=1, fill=0)
    var depths = List[Int](length=1, fill=0)
    var chars = List[Int]()
    var targets = List[Int]()
    var following = List[Int]()
    var maximum = 0
    for rank in range(len(patterns)):
        ref pattern = patterns[rank]
        maximum = max(maximum, pattern.byte_length())
        var state = 0
        for byte in pattern.as_bytes():
            var value = Int(byte)
            var key = state * 256 + value
            if key not in transitions:
                var target = len(heads)
                transitions[key] = target
                chars.append(value)
                targets.append(target)
                following.append(heads[state])
                heads[state] = len(chars) - 1
                heads.append(-1)
                failures.append(0)
                ranks.append(-1)
                lengths.append(0)
                depths.append(depths[state] + 1)
            state = transitions.get(key, -1)
        if ranks[state] < 0:
            ranks[state] = rank
            lengths[state] = pattern.byte_length()
    var queue = List[Int]()
    var edge = heads[0]
    while edge >= 0:
        queue.append(targets[edge])
        edge = following[edge]
    var index = 0
    while index < len(queue):
        var state = queue[index]
        index += 1
        # At a given end position the longest output has the earliest start.
        # The state's own terminal is longer than every failure output;
        # duplicates already retain the first pattern's rank.
        if ranks[state] < 0:
            ranks[state] = ranks[failures[state]]
            lengths[state] = lengths[failures[state]]
        edge = heads[state]
        while edge >= 0:
            var child = targets[edge]
            var fallback = failures[state]
            var value = chars[edge]
            while fallback != 0 and fallback * 256 + value not in transitions:
                fallback = failures[fallback]
            failures[child] = transitions.get(fallback * 256 + value, 0)
            queue.append(child)
            edge = following[edge]
    var nodes = String(capacity_bytes=len(heads) * _TRIE_NODE_BYTES)
    var edges = String(capacity_bytes=len(chars) * _TRIE_EDGE_BYTES)
    var dense = String()
    for state in range(len(heads)):
        var ordered = List[Int]()
        edge = heads[state]
        while edge >= 0:
            ordered.append(edge)
            var item = len(ordered) - 1
            while item > 0 and chars[ordered[item]] < chars[ordered[item - 1]]:
                var previous = ordered[item - 1]
                ordered[item - 1] = ordered[item]
                ordered[item] = previous
                item -= 1
            edge = following[edge]
        var row = -1
        if depths[state] <= 1:
            row = dense.byte_length()
            # Complete Aho-Corasick transitions for the common shallow states.
            # The number of rows is bounded by 257, regardless of dictionary size.
            for value in range(256):
                var fallback = state
                while (
                    fallback != 0 and fallback * 256 + value not in transitions
                ):
                    fallback = failures[fallback]
                dense += _pack_trie_int(
                    transitions.get(fallback * 256 + value, 0)
                )
        nodes += _pack_trie_int(edges.byte_length())
        nodes += _pack_trie_int(len(ordered))
        nodes += _pack_trie_int(failures[state])
        nodes += _pack_trie_int(row)
        nodes += _pack_trie_int(ranks[state])
        nodes += _pack_trie_int(lengths[state])
        for item in ordered:
            edges += chr(chars[item] & 127)
            edges += chr(chars[item] >> 7)
            edges += _pack_trie_int(targets[item])
    return _TrieBuild(nodes, edges, dense, maximum)


def _trie_tags(ids: List[Int]) -> String:
    var result = String(capacity_bytes=len(ids) * 4)
    for tag in ids:
        result += _pack_trie_int(tag)
    return result


@fieldwise_init
struct _TrieProgram(ImplicitlyCopyable):
    var nodes: StaticString
    var edges: StaticString
    var dense: StaticString
    var tags: StaticString
    var maximum: Int


def _trie_program[patterns: List[String], ids: List[Int]]() -> _TrieProgram:
    comptime built = _build_trie(patterns)
    comptime tags = _trie_tags(ids)
    return _TrieProgram(
        _freeze[built.nodes](),
        _freeze[built.edges](),
        _freeze[built.dense](),
        _freeze[tags](),
        built.maximum,
    )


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
        if row >= 0:
            return _trie_int(program.dense, row + value * 4)
        var next = _trie_transition(program, state, value)
        if next >= 0:
            return next
        # The root always has a complete dense row, so this loop terminates.
        state = _trie_int(program.nodes, offset + 8)


@no_inline
def _trie_find(
    program: _TrieProgram, text: StringSpan, start: Int
) -> Optional[_TableResult]:
    if start > text.byte_length():
        return None
    var state = 0
    var best_start = -1
    var best_end = -1
    var best_rank = -1
    var best_tag = -1
    var position = start
    while True:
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
                best_tag = _trie_int(program.tags, rank * 4)
        if best_start >= 0 and (
            position >= best_start + program.maximum
            or position == text.byte_length()
        ):
            return _TableResult(
                _MatchSpan(best_start, best_end), best_tag, List[Int]()
            )
        if position == text.byte_length():
            return None
        var value = Int(text.as_bytes()[position])
        state = _trie_step(program, state, value)
        position += 1


def _trie_count[spans: Bool](program: _TrieProgram, text: StringSpan) -> Int:
    var total = 0
    var offset = 0
    var last_end = -1
    while offset <= text.byte_length():
        var result = _trie_find(program, text, offset)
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
