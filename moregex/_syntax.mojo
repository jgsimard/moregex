"""Compile-time regex value construction."""

from std.os import abort

from ._ast import LiteralNode, RegexNode
from ._parser import _Parser
from ._normalization import (
    _append_without_captures,
    _chunk_nodes,
    _normalize_regex_ast,
)
from ._program_size import _program_states, MAX_PROGRAM_STATES, _uses_table


def _literal_syntax_mask(offset: Int) -> UInt64:
    var mask = UInt64(0)
    for byte in "$()*+.?[\\]^{|}".as_bytes():
        if offset <= Int(byte) < offset + 64:
            mask |= UInt64(1) << UInt64(Int(byte) - offset)
    return mask


comptime _LITERAL_META_LOW = _literal_syntax_mask(0)
comptime _LITERAL_META_HIGH = _literal_syntax_mask(64)


def _plain_alternation_info(pattern: String) -> Optional[Array[Int, 5]]:
    """Return choice count, state budget, minimum width and byte range.

    Recognize the same nonempty choices as _plain_alternatives without
    allocating a String or AST node per choice.
    """
    var bytes = pattern.as_bytes()
    var input = bytes.unsafe_ptr()
    var size = len(bytes)
    var position = 0
    var count = 0
    var states = -1
    var minimum = size
    var low = 255
    var high = 0
    while position < size:
        var wrapped = (
            position + 3 <= size
            and input[unsafe_offset=position] == UInt8(ord("("))
            and input[unsafe_offset=position + 1] == UInt8(ord("?"))
            and input[unsafe_offset=position + 2] == UInt8(ord(":"))
        )
        if wrapped:
            position += 3
        var begin = position
        while position < size:
            var byte = Int(input[unsafe_offset=position])
            if byte < 128:
                var mask = (
                    _LITERAL_META_LOW if byte < 64 else _LITERAL_META_HIGH
                )
                if mask & (UInt64(1) << UInt64(byte & 63)):
                    break
            low = min(low, byte)
            high = max(high, byte)
            position += 1
        if begin == position:
            return None
        var length = position - begin
        count += 1
        states += length + 1
        minimum = min(minimum, length)
        if wrapped:
            if position == size or input[unsafe_offset=position] != UInt8(
                ord(")")
            ):
                return None
            position += 1
        if position == size:
            var info: Array[Int, 5] = [count, states, minimum, low, high]
            return info^
        if input[unsafe_offset=position] != UInt8(ord("|")):
            return None
        position += 1
    return None


def _plain_literal(pattern: String) -> Bool:
    if pattern.byte_length() == 0:
        return False
    for byte in pattern.as_bytes():
        if byte < 128:
            var mask = _LITERAL_META_LOW if byte < 64 else _LITERAL_META_HIGH
            if mask & (UInt64(1) << UInt64(Int(byte) & 63)):
                return False
    return True


def _plain_alternatives(pattern: String) -> Optional[List[String]]:
    # Recognize literal alternatives, optionally enclosed in noncapturing
    # groups. Every other syntax form stays with the general parser.
    var values = List[String]()
    var position = 0
    var length = pattern.byte_length()
    while position < length:
        var wrapped = (
            position + 3 <= length
            and pattern.as_bytes()[position] == UInt8(ord("("))
            and pattern.as_bytes()[position + 1] == UInt8(ord("?"))
            and pattern.as_bytes()[position + 2] == UInt8(ord(":"))
        )
        if wrapped:
            position += 3
        var begin = position
        while position < length:
            var byte = Int(pattern.as_bytes()[position])
            if byte < 128:
                var mask = (
                    _LITERAL_META_LOW if byte < 64 else _LITERAL_META_HIGH
                )
                if mask & (UInt64(1) << UInt64(byte & 63)):
                    break
            position += 1
        if position == begin:
            return None
        var end = position
        if wrapped:
            if position == length or pattern.as_bytes()[position] != UInt8(
                ord(")")
            ):
                return None
            position += 1
        if position < length and pattern.as_bytes()[position] != UInt8(
            ord("|")
        ):
            return None
        values.append(String(pattern[byte=begin:end]))
        if position == length:
            return values^
        position += 1
    return None


struct Regex(ImplicitlyCopyable):
    """A parsed regex. Use `comptime` so parsing occurs at compile time.

    Executors build NFA programs only when needed. Keeping those programs out
    of this value also keeps them out of every regex specialization parameter.
    """

    var nodes: List[RegexNode]
    var root: Int
    var source: StaticString
    var has_static_source: Bool
    var capture_root: Int
    var capture_count: Int
    var uses_table: Bool
    var capture_names: List[String]

    def _parse(
        mut self,
        pattern: String,
        case_insensitive: Bool,
        unicode: Bool,
    ):
        # A case-sensitive literal already has its final AST representation.
        # Keep syntax, folding and empty patterns on the general parser path.
        if not case_insensitive and _plain_literal(pattern):
            if pattern.byte_length() > MAX_PROGRAM_STATES:
                abort(
                    String(
                        t"invalid regex '{pattern}': compiled regex exceeds the"
                        t" 100 MiB program budget"
                    )
                )
            self.nodes.append(RegexNode.Literal(LiteralNode(pattern)))
            self.root = 0
            self.capture_root = 0
            self.capture_count = 0
            self.uses_table = False
            return
        if not case_insensitive:
            var values = _plain_alternatives(pattern)
            if values:
                var options = List[Int]()
                for value in values.unsafe_value():
                    options.append(len(self.nodes))
                    self.nodes.append(RegexNode.Literal(LiteralNode(value)))
                var root = _chunk_nodes(self.nodes, options, True)
                # Apply the same normalization as the full parser, including
                # Cartesian alternatives and Unicode byte-class lowering.
                self.root = _normalize_regex_ast(self.nodes, root, unicode)
                self.capture_root = self.root
                self.capture_count = 0
                self.uses_table = _uses_table(self.nodes, 0)
                if _program_states(self.nodes, self.root) > MAX_PROGRAM_STATES:
                    abort(
                        String(
                            t"invalid regex '{pattern}': compiled regex exceeds"
                            t" the 100 MiB program budget"
                        )
                    )
                return
        var parser = _Parser(pattern, case_insensitive, unicode)
        try:
            var parsed_root = parser.parse()
            self.capture_count = parser.capture_count
            self.capture_names = parser.capture_names.copy()
            self.uses_table = _uses_table(parser.nodes, self.capture_count)
            if self.capture_count > 0:
                self.capture_root = parsed_root
                # Preserve capture-bearing nodes as the arena prefix and append
                # the capture-free execution tree into the same allocation.
                var nodes = parser.nodes.copy()
                self.root = _append_without_captures(
                    parser.nodes, parsed_root, nodes
                )
                self.nodes = nodes^
            else:
                self.capture_root = parsed_root
                self.root = parsed_root
                var parsed_nodes = parser.nodes^
                parser.nodes = self.nodes^
                self.nodes = parsed_nodes^
            if (
                _program_states(self.nodes, self.capture_root)
                > MAX_PROGRAM_STATES
            ):
                raise Error("compiled regex exceeds the 100 MiB program budget")
        except error:
            abort(String(t"invalid regex '{pattern}': {error}"))

    def __init__(
        out self,
        pattern: String,
        static_source: StaticString,
        has_static_source: Bool,
        case_insensitive: Bool,
        unicode: Bool,
    ):
        self.nodes = List[RegexNode]()
        self.root = 0
        self.source = static_source
        self.has_static_source = has_static_source
        self.capture_root = 0
        self.capture_count = 0
        self.uses_table = False
        self.capture_names = List[String]()
        self._parse(pattern, case_insensitive, unicode)

    def __init__(
        out self,
        pattern: StringLiteral,
        *,
        case_insensitive: Bool = False,
        unicode: Bool = False,
    ):
        self = Self(
            String(pattern),
            StaticString(pattern),
            True,
            case_insensitive,
            unicode,
        )

    def __init__(
        out self,
        pattern: StaticString,
        *,
        case_insensitive: Bool = False,
        unicode: Bool = False,
    ):
        self = Self(
            String(pattern),
            pattern,
            True,
            case_insensitive,
            unicode,
        )

    def __init__(
        out self,
        pattern: String,
        *,
        case_insensitive: Bool = False,
        unicode: Bool = False,
    ):
        self = Self(pattern, "", False, case_insensitive, unicode)

    def __init__(out self, *, copy: Self):
        self.nodes = copy.nodes.copy()
        self.root = copy.root
        self.source = copy.source
        self.has_static_source = copy.has_static_source
        self.capture_root = copy.capture_root
        self.capture_count = copy.capture_count
        self.uses_table = copy.uses_table
        self.capture_names = copy.capture_names.copy()

    def __init__(out self, *, deinit move: Self):
        self.nodes = move.nodes^
        self.root = move.root
        self.source = move.source
        self.has_static_source = move.has_static_source
        self.capture_root = move.capture_root
        self.capture_count = move.capture_count
        self.uses_table = move.uses_table
        self.capture_names = move.capture_names^


def _static_source_is_root_literal[regex: Regex]() -> Bool:
    """Return whether the original pattern is the root literal."""
    comptime if not regex.has_static_source:
        return False
    comptime root = regex.nodes[regex.root]
    comptime if not root.isa[LiteralNode]():
        return False
    comptime literal = root[LiteralNode]
    comptime if regex.source.byte_length() != literal.value.byte_length():
        return False
    comptime for i in range(literal.value.byte_length()):
        comptime if regex.source.as_bytes()[i] != literal.value.as_bytes()[i]:
            return False
    return True
