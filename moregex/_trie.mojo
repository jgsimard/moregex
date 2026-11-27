"""Ordered Aho-Corasick literal search with compile-time immutable tables."""
from std.collections import Dict
from ._ast import RegexNode, LiteralNode, OrNode
from ._table import _pack_int, _read_int, _freeze, _TableResult
from ._result import _MatchSpan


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
    var maximum: Int


def _build_trie(patterns: List[String], ids: List[Int]) -> _TrieBuild:
    var transitions = Dict[Int, Int]()
    var heads = List[Int](length=1, fill=-1)
    var failures = List[Int](length=1, fill=0)
    var ranks = List[Int](length=1, fill=-1)
    var lengths = List[Int](length=1, fill=0)
    var tags = List[Int](length=1, fill=-1)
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
                tags.append(-1)
            state = transitions.get(key, -1)
        if ranks[state] < 0:
            ranks[state] = rank
            lengths[state] = pattern.byte_length()
            tags[state] = ids[rank]
    var queue = List[Int]()
    var edge = heads[0]
    while edge >= 0:
        queue.append(targets[edge])
        edge = following[edge]
    var index = 0
    while index < len(queue):
        var state = queue[index]
        index += 1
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
    var nodes = String()
    for state in range(len(heads)):
        nodes += _pack_int(heads[state])
        nodes += _pack_int(failures[state])
        nodes += _pack_int(ranks[state])
        nodes += _pack_int(lengths[state])
        nodes += _pack_int(tags[state])
    var edges = String()
    for i in range(len(chars)):
        # Store bytes as two seven-bit values to preserve valid UTF-8 tables.
        edges += chr(chars[i] & 127)
        edges += chr(chars[i] >> 7)
        edges += _pack_int(targets[i])
        edges += _pack_int(following[i])
    return _TrieBuild(nodes, edges, maximum)


@fieldwise_init
struct _TrieProgram(ImplicitlyCopyable):
    var nodes: StaticString
    var edges: StaticString
    var maximum: Int


def _trie_program[patterns: List[String], ids: List[Int]]() -> _TrieProgram:
    comptime built = _build_trie(patterns, ids)
    return _TrieProgram(
        _freeze[built.nodes](), _freeze[built.edges](), built.maximum
    )


@inline(.always)
def _trie_transition(program: _TrieProgram, state: Int, value: Int) -> Int:
    var edge = _read_int(program.nodes, state * 25)
    while edge >= 0:
        var offset = edge * 12
        var byte = Int(program.edges.as_bytes()[offset]) | (
            Int(program.edges.as_bytes()[offset + 1]) << 7
        )
        if byte == value:
            return _read_int(program.edges, offset + 2)
        edge = _read_int(program.edges, offset + 7)
    return -1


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
        var terminal = state
        while True:
            var rank = _read_int(program.nodes, terminal * 25 + 10)
            if rank >= 0:
                var match_start = position - _read_int(
                    program.nodes, terminal * 25 + 15
                )
                if (
                    best_start < 0
                    or match_start < best_start
                    or (match_start == best_start and rank < best_rank)
                ):
                    best_start = match_start
                    best_end = position
                    best_rank = rank
                    best_tag = _read_int(program.nodes, terminal * 25 + 20)
            if terminal == 0:
                break
            terminal = _read_int(program.nodes, terminal * 25 + 5)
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
        var next = _trie_transition(program, state, value)
        while next < 0 and state != 0:
            state = _read_int(program.nodes, state * 25 + 5)
            next = _trie_transition(program, state, value)
        state = max(0, next)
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
    var state = 0
    for value in text.as_bytes():
        state = _trie_transition(program, state, Int(value))
        if state < 0:
            return False
    return _read_int(program.nodes, state * 25 + 10) >= 0
