"""Compile-time regex parser."""

from std.utils import StaticTuple


from ._ast import (
    ASSERT_INPUT_END,
    ASSERT_INPUT_START,
    ASSERT_LINE_END,
    ASSERT_LINE_START,
    ASSERT_NON_WORD_BOUNDARY,
    ASSERT_WORD_BOUNDARY,
    CHAR_ASCII_DIGIT,
    CHAR_ASCII_NON_DIGIT,
    CHAR_ASCII_NON_WHITESPACE,
    CHAR_ASCII_NON_WORD,
    CHAR_ASCII_WHITESPACE,
    CHAR_ASCII_WORD,
    CHAR_BYTE_DOT,
    CHAR_BYTE_DOTALL,
    CHAR_UNICODE_DOT,
    CHAR_UNICODE_DOTALL,
    BracketClassNode,
    CaptureNode,
    CharClassNode,
    EmptyNode,
    LiteralNode,
    MAX_BRANCHES,
    MAX_CLASS_RANGES,
    MAX_SEQUENCE_ITEMS,
    OrNode,
    RegexNode,
    RepeatNode,
    SequenceNode,
    ZeroWidthNode,
)

from ._normalization import _append_range, _normalize_regex_ast, _chunk_nodes
from ._unicode_casefold import _fold_row
from ._unicode_properties import (
    _UNICODE_WORD,
    _UNICODE_DIGIT,
    _UNICODE_SPACE,
    _UNICODE_LETTER,
    _append_property_ranges,
)
from ._unicode_predicates import (
    ASSERT_UNICODE_BOUNDARY,
    ASSERT_UNICODE_NON_BOUNDARY,
)
from ._unicode_classes import (
    _close_unicode_ranges,
    _complement_unicode_ranges,
    _lower_unicode_class,
    _FoldedScalarClass,
    _prepare_folded_scalar_class,
    _append_folded_scalar_class,
)


comptime _FOLDED_CLASS_CACHE_SIZE = 8


@inline(.always)
def _is_repeat_operator(ch: Int) -> Bool:
    return ch == ord("*") or ch == ord("+") or ch == ord("?") or ch == ord("{")


@inline(.always)
def _escaped_class_kind(ch: Int) -> Int:
    if ch == ord("w"):
        return CHAR_ASCII_WORD
    if ch == ord("d"):
        return CHAR_ASCII_DIGIT
    if ch == ord("s"):
        return CHAR_ASCII_WHITESPACE
    if ch == ord("W"):
        return CHAR_ASCII_NON_WORD
    if ch == ord("D"):
        return CHAR_ASCII_NON_DIGIT
    if ch == ord("S"):
        return CHAR_ASCII_NON_WHITESPACE
    return -1


def _append_class_kind_ranges(
    mut lows: List[Int], mut highs: List[Int], kind: Int
):
    if kind == CHAR_ASCII_WORD:
        _append_range(lows, highs, ord("a"), ord("z"))
        _append_range(lows, highs, ord("A"), ord("Z"))
        _append_range(lows, highs, ord("0"), ord("9"))
        _append_range(lows, highs, ord("_"), ord("_"))
    elif kind == CHAR_ASCII_DIGIT:
        _append_range(lows, highs, ord("0"), ord("9"))
    elif kind == CHAR_ASCII_WHITESPACE:
        _append_range(lows, highs, ord(" "), ord(" "))
        _append_range(lows, highs, ord("\t"), ord("\t"))
        _append_range(lows, highs, 10, 12)
        _append_range(lows, highs, ord("\r"), ord("\r"))
    elif kind == CHAR_ASCII_NON_DIGIT:
        _append_range(lows, highs, 0, ord("0") - 1)
        _append_range(lows, highs, ord("9") + 1, 255)
    elif kind == CHAR_ASCII_NON_WORD:
        _append_range(lows, highs, 0, ord("0") - 1)
        _append_range(lows, highs, ord("9") + 1, ord("A") - 1)
        _append_range(lows, highs, ord("Z") + 1, ord("_") - 1)
        _append_range(lows, highs, ord("_") + 1, ord("a") - 1)
        _append_range(lows, highs, ord("z") + 1, 255)
    else:
        _append_range(lows, highs, 0, ord("\t") - 1)
        _append_range(lows, highs, ord("\r") + 1, ord(" ") - 1)
        _append_range(lows, highs, ord(" ") + 1, 255)


def _unicode_shorthand_ranges(
    mut lows: List[Int], mut highs: List[Int], kind: Int, folded: Bool
):
    var positive = kind
    if kind == CHAR_ASCII_NON_WORD:
        positive = CHAR_ASCII_WORD
    elif kind == CHAR_ASCII_NON_DIGIT:
        positive = CHAR_ASCII_DIGIT
    elif kind == CHAR_ASCII_NON_WHITESPACE:
        positive = CHAR_ASCII_WHITESPACE
    var class_lows = List[Int]()
    var class_highs = List[Int]()
    _append_property_ranges(
        _UNICODE_WORD if positive
        == CHAR_ASCII_WORD else (
            _UNICODE_DIGIT if positive == CHAR_ASCII_DIGIT else _UNICODE_SPACE
        ),
        class_lows,
        class_highs,
    )
    # These pinned Unicode sets are already closed under simple folding.
    # The generator checks that invariant against CaseFolding.txt.
    _ = folded
    if positive != kind:
        _complement_unicode_ranges(class_lows, class_highs)
    for index in range(len(class_lows)):
        _append_range(lows, highs, class_lows[index], class_highs[index])


@fieldwise_init
struct _ParserFlags(TrivialRegisterPassable):
    var case_insensitive: Bool
    var dot_all: Bool
    var multi_line: Bool


struct _Parser(Movable):
    var pattern: String
    var case_insensitive: Bool
    var unicode: Bool
    var dot_all: Bool
    var multi_line: Bool
    var pos: Int
    var nodes: List[RegexNode]
    var capture_count: Int
    var folded_classes: List[_FoldedScalarClass]
    var next_folded_class: Int

    def __init__(
        out self, pattern: String, case_insensitive: Bool, unicode: Bool
    ):
        self.pattern = pattern
        self.case_insensitive = case_insensitive
        self.unicode = unicode
        self.dot_all = False
        self.multi_line = False
        self.pos = 0
        self.nodes = List[RegexNode]()
        self.capture_count = 0
        self.folded_classes = List[_FoldedScalarClass]()
        self.next_folded_class = 0

    def __init__(out self, *, deinit move: Self):
        self.pattern = move.pattern^
        self.case_insensitive = move.case_insensitive
        self.unicode = move.unicode
        self.dot_all = move.dot_all
        self.multi_line = move.multi_line
        self.pos = move.pos
        self.nodes = move.nodes^
        self.capture_count = move.capture_count
        self.folded_classes = move.folded_classes^
        self.next_folded_class = move.next_folded_class

    @inline(.always)
    def peek_byte(self) -> Int:
        """Return the next pattern byte, or -1 at end of input."""
        if self.pos >= self.pattern.byte_length():
            return -1
        # The parser cursor advances from zero; the guard covers this read.
        return Int(self.pattern.unsafe_ptr()[unsafe_offset=self.pos])

    @inline(.always)
    def peek_byte_offset(self, offset: Int) -> Int:
        # Internal lookahead offsets are nonnegative.
        var index = self.pos + offset
        if index >= self.pattern.byte_length():
            return -1
        return Int(self.pattern.unsafe_ptr()[unsafe_offset=index])

    @inline(.always)
    def codepoint_width_at(self, index: Int) -> Int:
        var first = Int(self.pattern.as_bytes()[index])
        var width = 1
        if first >= 0xF0:
            width = 4
        elif first >= 0xE0:
            width = 3
        elif first >= 0xC0:
            width = 2
        return width

    def peek_codepoint(
        self,
    ) -> type_of(self.pattern[byte = self.pos : self.pos]):
        if self.pos >= self.pattern.byte_length():
            return self.pattern[byte = self.pos : self.pos]
        var width = self.codepoint_width_at(self.pos)
        return self.pattern[byte = self.pos : self.pos + width]

    def advance_codepoint(
        mut self,
    ) -> type_of(self.peek_codepoint()):
        var start = self.pos
        var width = self.codepoint_width_at(start)
        self.pos += width
        return self.pattern[byte = start : start + width]

    @inline(.always)
    def advance_byte(mut self) -> Int:
        var value = self.peek_byte()
        if value >= 0:
            self.pos += 1
        return value

    def add(mut self, var node: RegexNode) -> Int:
        self.nodes.append(node^)
        return len(self.nodes) - 1

    @inline(.always)
    def flags(self) -> _ParserFlags:
        return _ParserFlags(
            self.case_insensitive,
            self.dot_all,
            self.multi_line,
        )

    @inline(.always)
    def restore_flags(mut self, flags: _ParserFlags):
        self.case_insensitive = flags.case_insensitive
        self.dot_all = flags.dot_all
        self.multi_line = flags.multi_line

    @inline(.always)
    def finish_group(mut self) raises:
        if self.peek_byte() != ord(")"):
            raise Error("expected closing parenthesis")
        _ = self.advance_byte()

    def is_ascii_letter(self, ch: Int) -> Bool:
        var folded = ch | 0x20
        return ord("a") <= folded <= ord("z")

    def add_literal(mut self, scalar: Int) raises -> Int:
        if (
            self.unicode
            and self.case_insensitive
            and (
                scalar >= 128
                or (scalar | 32) == ord("k")
                or (scalar | 32) == ord("s")
            )
            and _fold_row(scalar) >= 0
        ):
            # Remap into the current arena even when preparation is reused.
            for prepared in self.folded_classes:
                if prepared.scalar == scalar:
                    return _append_folded_scalar_class(self.nodes, prepared)
            var prepared = _prepare_folded_scalar_class(scalar)
            var result = _append_folded_scalar_class(self.nodes, prepared)
            if len(self.folded_classes) < _FOLDED_CLASS_CACHE_SIZE:
                self.folded_classes.append(prepared^)
            else:
                self.folded_classes[self.next_folded_class] = prepared^
                self.next_folded_class = (
                    self.next_folded_class + 1
                ) % _FOLDED_CLASS_CACHE_SIZE
            return result
        if self.case_insensitive and self.is_ascii_letter(scalar):
            var value = scalar | 0x20
            var lows = StaticTuple[Int, MAX_CLASS_RANGES]()
            var highs = StaticTuple[Int, MAX_CLASS_RANGES]()
            lows[0] = value
            highs[0] = value
            lows[1] = value - (ord("a") - ord("A"))
            highs[1] = lows[1]
            return self.add(
                RegexNode.BracketClass(BracketClassNode(lows, highs, 2, False))
            )
        return self.add(RegexNode.Literal(LiteralNode(chr(scalar))))

    def parse_group(mut self) raises -> Int:
        """Parse a capturing-equivalent or inline-flag group after `(`."""
        var enclosing_flags = self.flags()
        if self.peek_byte() != ord("?"):
            self.capture_count += 1
            var capture_index = self.capture_count
            var child = self.parse_or()
            self.finish_group()
            self.restore_flags(enclosing_flags)
            return self.add(
                RegexNode.Capture(CaptureNode(child, capture_index))
            )

        _ = self.advance_byte()
        if self.peek_byte() == ord(":"):
            _ = self.advance_byte()
            var child = self.parse_or()
            self.finish_group()
            self.restore_flags(enclosing_flags)
            return child

        var old_flags = self.flags()
        var flag_count = 0
        while True:
            var flag = self.peek_byte()
            if flag == ord("i"):
                self.case_insensitive = True
            elif flag == ord("s"):
                self.dot_all = True
            elif flag == ord("m"):
                self.multi_line = True
            else:
                break
            _ = self.advance_byte()
            flag_count += 1
        if flag_count == 0:
            raise Error("unsupported group extension")

        if self.peek_byte() == ord(")"):
            _ = self.advance_byte()
            return self.add(RegexNode.Empty(EmptyNode()))
        if self.peek_byte() != ord(":"):
            raise Error("expected ':' or ')' after inline flags")
        _ = self.advance_byte()

        var child = self.parse_or()
        self.finish_group()
        self.restore_flags(old_flags)
        return child

    def parse(mut self) raises -> Int:
        var root = self.parse_or()
        if self.pos != self.pattern.byte_length():
            raise Error(String(t"unexpected '{self.peek_codepoint()}'"))
        root = _normalize_regex_ast(self.nodes, root, self.unicode)
        return root

    def parse_or(mut self) raises -> Int:
        var options = List[Int]()
        options.append(self.parse_sequence())
        while self.peek_byte() == ord("|"):
            _ = self.advance_byte()
            options.append(self.parse_sequence())

        if len(options) == 1:
            return options[0]
        return _chunk_nodes(self.nodes, options, True)

    def parse_sequence(mut self) raises -> Int:
        var items = List[Int]()
        while True:
            var ch = self.peek_byte()
            if ch < 0 or ch == ord("|") or ch == ord(")"):
                break
            items.append(self.parse_repeat())

        if len(items) == 0:
            return self.add(RegexNode.Empty(EmptyNode()))
        if len(items) == 1:
            return items[0]
        return _chunk_nodes(self.nodes, items, False)

    def parse_repeat(mut self) raises -> Int:
        var child = self.parse_primary()
        var ch = self.peek_byte()
        if _is_repeat_operator(ch) and self.nodes[child].isa[ZeroWidthNode]():
            raise Error("a zero-width assertion cannot be repeated")
        if ch == ord("*"):
            _ = self.advance_byte()
            return self.add_repeat(child, 0, -1)
        if ch == ord("+"):
            _ = self.advance_byte()
            return self.add_repeat(child, 1, -1)
        if ch == ord("?"):
            _ = self.advance_byte()
            return self.add_repeat(child, 0, 1)
        if ch == ord("{"):
            _ = self.advance_byte()
            var minimum = self.parse_number()
            var maximum = minimum
            if self.peek_byte() == ord(","):
                _ = self.advance_byte()
                if self.peek_byte() == ord("}"):
                    maximum = -1
                else:
                    maximum = self.parse_number()
            if self.peek_byte() != ord("}"):
                raise Error("expected closing brace in repetition")
            _ = self.advance_byte()
            if maximum >= 0 and minimum > maximum:
                raise Error("repetition minimum exceeds maximum")
            return self.add_repeat(child, minimum, maximum)
        return child

    def add_repeat(mut self, child: Int, minimum: Int, maximum: Int) -> Int:
        var greedy = True
        if self.peek_byte() == ord("?"):
            _ = self.advance_byte()
            greedy = False
        return self.add(
            RegexNode.Repeat(RepeatNode(child, minimum, maximum, greedy))
        )

    def parse_number(mut self) raises -> Int:
        if not (ord("0") <= self.peek_byte() <= ord("9")):
            raise Error("expected a repetition count")
        var value = 0
        while ord("0") <= self.peek_byte() <= ord("9"):
            value = value * 10 + self.advance_byte() - ord("0")
            if value > 1_000_000:
                raise Error("repetition count is too large")
        return value

    def hex_digit_value(self, ch: Int) raises -> Int:
        if ord("0") <= ch <= ord("9"):
            return ch - ord("0")
        if ord("a") <= ch <= ord("f"):
            return ch - ord("a") + 10
        if ord("A") <= ch <= ord("F"):
            return ch - ord("A") + 10
        raise Error("expected a hexadecimal digit")

    def parse_hex_byte(mut self) raises -> Int:
        var first = self.advance_byte()
        var second = self.advance_byte()
        if first < 0 or second < 0:
            raise Error("incomplete hexadecimal byte escape")
        return self.hex_digit_value(first) * 16 + self.hex_digit_value(second)

    def parse_escaped_byte(mut self, escaped: Int) raises -> Int:
        if escaped == ord("x"):
            return self.parse_hex_byte()
        if escaped == ord("n"):
            return ord("\n")
        if escaped == ord("r"):
            return ord("\r")
        if escaped == ord("t"):
            return ord("\t")
        if escaped == ord("v"):
            return 11
        if escaped == ord("f"):
            return 12
        return escaped

    def property_ranges(
        mut self, mut lows: List[Int], mut highs: List[Int], negated: Bool
    ) raises:
        if not self.unicode or self.peek_byte() != ord("{"):
            raise Error(
                "Unicode properties require unicode=True and a braced property"
                " name"
            )
        _ = self.advance_byte()
        var name = String()
        while self.peek_byte() >= 0 and self.peek_byte() != ord("}"):
            name += self.advance_codepoint()
        if self.peek_byte() != ord("}") or (name != "L" and name != "Letter"):
            raise Error("unsupported Unicode property; supported: L, Letter")
        _ = self.advance_byte()
        var term_lows = List[Int]()
        var term_highs = List[Int]()
        _append_property_ranges(_UNICODE_LETTER, term_lows, term_highs)
        if self.case_insensitive:
            _close_unicode_ranges(term_lows, term_highs)
        if negated:
            _complement_unicode_ranges(term_lows, term_highs)
        for i in range(len(term_lows)):
            _append_range(lows, highs, term_lows[i], term_highs[i])

    def parse_property(mut self, negated: Bool) raises -> Int:
        var lows = List[Int]()
        var highs = List[Int]()
        self.property_ranges(lows, highs, negated)
        if not self.case_insensitive:
            return self.add(
                RegexNode.CharClass(CharClassNode(17 if negated else 16))
            )
        return _lower_unicode_class(self.nodes, lows, highs)

    def parse_bracket_class(mut self) raises -> Int:
        # Opening '[' has already been consumed.
        var negated = False
        if self.peek_byte() == ord("^"):
            negated = True
            _ = self.advance_byte()

        if (
            self.unicode
            and self.peek_byte() == ord("\\")
            and self.peek_byte_offset(2) == ord("]")
        ):
            var shorthand = _escaped_class_kind(self.peek_byte_offset(1))
            if shorthand >= 0:
                var positive = shorthand <= 3
                var kind = (
                    10 + shorthand - 1 if positive else 13 + shorthand - 7
                )
                if negated:
                    kind += 3 if positive else -3
                for _ in range(3):
                    _ = self.advance_byte()
                return self.add(RegexNode.CharClass(CharClassNode(kind)))

        var lows = List[Int]()
        var highs = List[Int]()
        var source_lows = List[Int]()
        var source_highs = List[Int]()
        while self.peek_byte() != ord("]"):
            if self.peek_byte() < 0:
                raise Error("expected closing bracket")

            var first = self.advance_codepoint()
            var low: Int
            if first == "\\":
                if self.peek_byte() < 0:
                    raise Error("incomplete escape in bracket class")
                var escaped = ord(self.advance_codepoint())
                var class_kind = _escaped_class_kind(escaped)
                if class_kind >= 0:
                    if self.unicode:
                        _append_class_kind_ranges(
                            source_lows, source_highs, class_kind
                        )
                        _unicode_shorthand_ranges(
                            lows, highs, class_kind, self.case_insensitive
                        )
                    else:
                        _append_class_kind_ranges(lows, highs, class_kind)
                    continue
                if escaped == ord("p") or escaped == ord("P"):
                    self.property_ranges(lows, highs, escaped == ord("P"))
                    continue
                low = self.parse_escaped_byte(escaped)
            else:
                low = ord(first)

            var high = low
            if self.peek_byte() == ord("-") and self.peek_byte_offset(1) != ord(
                "]"
            ):
                _ = self.advance_byte()
                if self.peek_byte() < 0:
                    raise Error("expected range endpoint")
                var last = self.advance_codepoint()
                if last == "]":
                    raise Error("expected range endpoint")
                if last == "\\":
                    if self.peek_byte() < 0:
                        raise Error("expected range endpoint")
                    var escaped_last = ord(self.advance_codepoint())
                    if (
                        escaped_last == ord("d")
                        or escaped_last == ord("w")
                        or escaped_last == ord("s")
                    ):
                        raise Error("invalid range endpoint")
                    high = self.parse_escaped_byte(escaped_last)
                else:
                    high = ord(last)
                if low > high:
                    raise Error("descending bracket range")
            if self.unicode:
                _append_range(source_lows, source_highs, low, high)
            if self.unicode and self.case_insensitive:
                var term_lows = List[Int]()
                var term_highs = List[Int]()
                _append_range(term_lows, term_highs, low, high)
                _close_unicode_ranges(term_lows, term_highs)
                for index in range(len(term_lows)):
                    _append_range(
                        lows, highs, term_lows[index], term_highs[index]
                    )
            else:
                _append_range(lows, highs, low, high)
            if self.case_insensitive and not self.unicode:
                var upper_low = max(low, ord("A"))
                var upper_high = min(high, ord("Z"))
                if upper_low <= upper_high:
                    _append_range(
                        lows,
                        highs,
                        upper_low + ord("a") - ord("A"),
                        upper_high + ord("a") - ord("A"),
                    )
                var lower_low = max(low, ord("a"))
                var lower_high = min(high, ord("z"))
                if lower_low <= lower_high:
                    _append_range(
                        lows,
                        highs,
                        lower_low - (ord("a") - ord("A")),
                        lower_high - (ord("a") - ord("A")),
                    )

        if len(lows) == 0:
            raise Error("empty bracket class")
        _ = self.advance_byte()
        if not self.unicode and len(lows) > MAX_CLASS_RANGES:
            raise Error("too many bracket class ranges")
        if self.unicode:
            # Every term is already fold-closed, including negative shorthand
            # terms. Union preserves closure; only outer negation remains.
            if negated:
                _complement_unicode_ranges(lows, highs)
            return _lower_unicode_class(self.nodes, lows, highs)
        var static_lows = StaticTuple[Int, MAX_CLASS_RANGES]()
        var static_highs = StaticTuple[Int, MAX_CLASS_RANGES]()
        for i in range(len(lows)):
            static_lows[i] = lows[i]
            static_highs[i] = highs[i]
        return self.add(
            RegexNode.BracketClass(
                BracketClassNode(static_lows, static_highs, len(lows), negated)
            )
        )

    def parse_primary(mut self) raises -> Int:
        var first = self.peek_byte()
        if first == ord("("):
            _ = self.advance_byte()
            return self.parse_group()

        if first == ord("["):
            _ = self.advance_byte()
            return self.parse_bracket_class()

        if first == ord("."):
            _ = self.advance_byte()
            if self.unicode:
                if self.dot_all:
                    return self.add(
                        RegexNode.CharClass(CharClassNode(CHAR_UNICODE_DOTALL))
                    )
                return self.add(
                    RegexNode.CharClass(CharClassNode(CHAR_UNICODE_DOT))
                )
            if self.dot_all:
                return self.add(
                    RegexNode.CharClass(CharClassNode(CHAR_BYTE_DOTALL))
                )
            return self.add(RegexNode.CharClass(CharClassNode(CHAR_BYTE_DOT)))

        if first == ord("^"):
            _ = self.advance_byte()
            if self.multi_line:
                return self.add(
                    RegexNode.ZeroWidth(ZeroWidthNode(ASSERT_LINE_START))
                )
            return self.add(
                RegexNode.ZeroWidth(ZeroWidthNode(ASSERT_INPUT_START))
            )

        if first == ord("$"):
            _ = self.advance_byte()
            if self.multi_line:
                return self.add(
                    RegexNode.ZeroWidth(ZeroWidthNode(ASSERT_LINE_END))
                )
            return self.add(
                RegexNode.ZeroWidth(ZeroWidthNode(ASSERT_INPUT_END))
            )

        if first == ord("\\"):
            _ = self.advance_byte()
            if self.peek_byte() < 0:
                raise Error("incomplete escape")
            var escaped = self.advance_codepoint()
            var class_kind = _escaped_class_kind(ord(escaped))
            if class_kind >= 0:
                if self.unicode:
                    return self.add(
                        RegexNode.CharClass(
                            CharClassNode(
                                10 + class_kind - 1 if class_kind
                                <= 3 else 13 + class_kind - 7
                            )
                        )
                    )
                return self.add(RegexNode.CharClass(CharClassNode(class_kind)))
            if escaped == "p" or escaped == "P":
                return self.parse_property(escaped == "P")
            if escaped == "b":
                return self.add(
                    RegexNode.ZeroWidth(
                        ZeroWidthNode(
                            ASSERT_UNICODE_BOUNDARY if self.unicode else ASSERT_WORD_BOUNDARY
                        )
                    )
                )
            if escaped == "B":
                return self.add(
                    RegexNode.ZeroWidth(
                        ZeroWidthNode(
                            ASSERT_UNICODE_NON_BOUNDARY if self.unicode else ASSERT_NON_WORD_BOUNDARY
                        )
                    )
                )
            if escaped == "n":
                return self.add(RegexNode.Literal(LiteralNode("\n")))
            if escaped == "r":
                return self.add(RegexNode.Literal(LiteralNode("\r")))
            if escaped == "t":
                return self.add(RegexNode.Literal(LiteralNode("\t")))
            if escaped == "v":
                return self.add(RegexNode.Literal(LiteralNode("\x0B")))
            if escaped == "f":
                return self.add(RegexNode.Literal(LiteralNode("\x0C")))
            return self.add_literal(ord(escaped))

        if (
            first < 0
            or first == ord("|")
            or first == ord(")")
            or _is_repeat_operator(first)
            or first == ord("}")
            or first == ord("]")
        ):
            raise Error("expected a literal, group, wildcard, or class")

        if self.case_insensitive and (
            self.is_ascii_letter(first)
            or (self.unicode and _fold_row(ord(self.peek_codepoint())) >= 0)
        ):
            return self.add_literal(ord(self.advance_codepoint()))

        # Coalesce adjacent literals, except when the final literal is quantified.
        var literal_start = self.pos
        self.pos += self.codepoint_width_at(self.pos)
        if _is_repeat_operator(self.peek_byte()):
            return self.add(
                RegexNode.Literal(
                    LiteralNode(
                        String(self.pattern[byte = literal_start : self.pos])
                    )
                )
            )

        while True:
            first = self.peek_byte()
            if (
                first < 0
                or first == ord("|")
                or first == ord(")")
                or _is_repeat_operator(first)
                or first == ord("}")
                or first == ord("]")
                or first == ord("(")
                or first == ord(".")
                or first == ord("\\")
                or first == ord("[")
                or first == ord("^")
                or first == ord("$")
            ):
                break
            if self.case_insensitive and (
                self.is_ascii_letter(first)
                or (self.unicode and _fold_row(ord(self.peek_codepoint())) >= 0)
            ):
                break
            var width = self.codepoint_width_at(self.pos)
            if self.pos + width < self.pattern.byte_length():
                var after = self.peek_byte_offset(width)
                if _is_repeat_operator(after):
                    break
            self.pos += width
        return self.add(
            RegexNode.Literal(
                LiteralNode(
                    String(self.pattern[byte = literal_start : self.pos])
                )
            )
        )
