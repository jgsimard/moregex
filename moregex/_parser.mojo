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
from ._unicode_property_names import (
    _named_property_id,
    _append_named_property_ranges,
    _normalize_property_name,
    _named_property_contains,
)
from ._class_sets import (
    _ClassSet,
    _empty_class_set,
    _class_union,
    _class_intersection,
    _class_difference,
)
from ._unicode_predicates import (
    ASSERT_UNICODE_BOUNDARY,
    ASSERT_UNICODE_NON_BOUNDARY,
    _unicode_accepts,
    _scalar_at,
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
comptime _CAPTURE_ALPHABETIC = _named_property_id("Alphabetic")
comptime _CAPTURE_NUMBER = _named_property_id("N")


def _capture_name_character(scalar: Int, first: Bool) -> Bool:
    if scalar == 95 or _named_property_contains(_CAPTURE_ALPHABETIC, scalar):
        return True
    return not first and (
        scalar == 46
        or scalar == 91
        or scalar == 93
        or _named_property_contains(_CAPTURE_NUMBER, scalar)
    )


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
    var unicode: Bool
    var extended: Bool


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
    var extended: Bool
    var capture_names: List[String]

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
        self.extended = False
        self.capture_names = List[String]()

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
        self.extended = move.extended
        self.capture_names = move.capture_names^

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
            self.unicode,
            self.extended,
        )

    @inline(.always)
    def restore_flags(mut self, flags: _ParserFlags):
        self.case_insensitive = flags.case_insensitive
        self.dot_all = flags.dot_all
        self.multi_line = flags.multi_line
        self.unicode = flags.unicode
        self.extended = flags.extended

    @inline(.always)
    def finish_group(mut self) raises:
        self.skip_ignored()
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

    def skip_ignored(mut self):
        if not self.extended:
            return
        while self.pos < self.pattern.byte_length():
            var byte = self.peek_byte()
            if byte == ord("#"):
                while self.peek_byte() >= 0 and self.peek_byte() != 10:
                    _ = self.advance_byte()
            elif _unicode_accepts(12, _scalar_at(self.pattern, self.pos)):
                _ = self.advance_codepoint()
            else:
                return

    def parse_capture(
        mut self, name: String, enclosing: _ParserFlags
    ) raises -> Int:
        if name.byte_length() > 0:
            for previous in self.capture_names:
                if previous == name:
                    raise Error("duplicate capture name")
        self.capture_count += 1
        self.capture_names.append(name)
        var index = self.capture_count
        var child = self.parse_or()
        self.finish_group()
        self.restore_flags(enclosing)
        return self.add(RegexNode.Capture(CaptureNode(child, index)))

    def parse_group(mut self) raises -> Int:
        var enclosing = self.flags()
        if self.peek_byte() != ord("?"):
            return self.parse_capture("", enclosing)
        _ = self.advance_byte()
        if self.peek_byte() == ord("P") and self.peek_byte_offset(1) == ord(
            "<"
        ):
            _ = self.advance_byte()
        if self.peek_byte() == ord("<"):
            _ = self.advance_byte()
            var name = String()
            while self.peek_byte() >= 0 and self.peek_byte() != ord(">"):
                var point = self.advance_codepoint()
                if not _capture_name_character(
                    ord(point), name.byte_length() == 0
                ):
                    raise Error("invalid capture name")
                name += point
            if self.peek_byte() != ord(">") or name.byte_length() == 0:
                raise Error("expected capture name")
            _ = self.advance_byte()
            return self.parse_capture(name, enclosing)
        if self.peek_byte() == ord(":"):
            _ = self.advance_byte()
            var child = self.parse_or()
            self.finish_group()
            self.restore_flags(enclosing)
            return child
        var enabled = True
        var count = 0
        while True:
            var flag = self.peek_byte()
            if flag == ord("-"):
                enabled = False
                _ = self.advance_byte()
                continue
            if flag == ord("i"):
                self.case_insensitive = enabled
            elif flag == ord("s"):
                self.dot_all = enabled
            elif flag == ord("m"):
                self.multi_line = enabled
            elif flag == ord("u"):
                self.unicode = enabled
            elif flag == ord("x"):
                self.extended = enabled
            else:
                break
            _ = self.advance_byte()
            count += 1
        if count == 0:
            raise Error("unsupported group extension")
        if self.peek_byte() == ord(")"):
            _ = self.advance_byte()
            return self.add(RegexNode.Empty(EmptyNode()))
        if self.peek_byte() != ord(":"):
            raise Error("expected ':' or ')' after inline flags")
        _ = self.advance_byte()
        var child = self.parse_or()
        self.finish_group()
        self.restore_flags(enclosing)
        return child

    def parse(mut self) raises -> Int:
        var root = self.parse_or()
        self.skip_ignored()
        if self.pos != self.pattern.byte_length():
            raise Error(String(t"unexpected '{self.peek_codepoint()}'"))
        root = _normalize_regex_ast(self.nodes, root, self.unicode)
        return root

    def parse_or(mut self) raises -> Int:
        var options = List[Int]()
        options.append(self.parse_sequence())
        self.skip_ignored()
        while self.peek_byte() == ord("|"):
            _ = self.advance_byte()
            options.append(self.parse_sequence())

        if len(options) == 1:
            return options[0]
        return _chunk_nodes(self.nodes, options, True)

    def parse_sequence(mut self) raises -> Int:
        var items = List[Int]()
        while True:
            self.skip_ignored()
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
        self.skip_ignored()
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
            self.skip_ignored()
            if self.peek_byte() == ord(","):
                _ = self.advance_byte()
                self.skip_ignored()
                if self.peek_byte() == ord("}"):
                    maximum = -1
                else:
                    maximum = self.parse_number()
            self.skip_ignored()
            if self.peek_byte() != ord("}"):
                raise Error("expected closing brace in repetition")
            _ = self.advance_byte()
            if maximum >= 0 and minimum > maximum:
                raise Error("repetition minimum exceeds maximum")
            return self.add_repeat(child, minimum, maximum)
        return child

    def add_repeat(mut self, child: Int, minimum: Int, maximum: Int) -> Int:
        var greedy = True
        self.skip_ignored()
        if self.peek_byte() == ord("?"):
            _ = self.advance_byte()
            greedy = False
        return self.add(
            RegexNode.Repeat(RepeatNode(child, minimum, maximum, greedy))
        )

    def parse_number(mut self) raises -> Int:
        self.skip_ignored()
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
        if escaped == ord("x") or escaped == ord("u") or escaped == ord("U"):
            if self.peek_byte() == ord("{"):
                _ = self.advance_byte()
                var scalar = 0
                var digits = 0
                while self.peek_byte() >= 0 and self.peek_byte() != ord("}"):
                    scalar = scalar * 16 + self.hex_digit_value(
                        self.advance_byte()
                    )
                    digits += 1
                    if scalar > 0x10FFFF or digits > 6:
                        raise Error("Unicode escape is out of range")
                if (
                    self.peek_byte() != ord("}")
                    or digits == 0
                    or 0xD800 <= scalar <= 0xDFFF
                ):
                    raise Error("invalid Unicode escape")
                _ = self.advance_byte()
                return scalar
            if escaped == ord("x"):
                return self.parse_hex_byte()
            var scalar = 0
            for _ in range(4 if escaped == ord("u") else 8):
                scalar = scalar * 16 + self.hex_digit_value(self.advance_byte())
            if scalar > 0x10FFFF or 0xD800 <= scalar <= 0xDFFF:
                raise Error("invalid Unicode escape")
            return scalar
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

    def property_name(mut self) raises -> String:
        if not self.unicode:
            raise Error("Unicode properties require Unicode mode")
        if self.peek_byte() != ord("{"):
            if not self.is_ascii_letter(self.peek_byte()):
                raise Error("expected Unicode property name")
            return String(self.advance_codepoint())
        _ = self.advance_byte()
        var name = String()
        while self.peek_byte() >= 0 and self.peek_byte() != ord("}"):
            name += self.advance_codepoint()
        if self.peek_byte() != ord("}"):
            raise Error("unclosed Unicode property")
        _ = self.advance_byte()
        return name

    def property_set(mut self, name: String, negated: Bool) raises -> _ClassSet:
        var index = _named_property_id(name)
        if index < 0:
            raise Error("unknown Unicode property: " + name)
        var result = _empty_class_set()
        _append_named_property_ranges(index, result.lows, result.highs)
        self.fold_class(result)
        if negated:
            _complement_unicode_ranges(result.lows, result.highs)
        return result^

    def parse_property(mut self, negated: Bool) raises -> Int:
        var name = self.property_name()
        var index = _named_property_id(name)
        if index < 0:
            raise Error("unknown Unicode property: " + name)
        if not self.case_insensitive:
            var normalized = _normalize_property_name(name)
            var kind = (
                16 if normalized == "l"
                or normalized == "letter" else 18 + index * 2
            )
            return self.add(
                RegexNode.CharClass(CharClassNode(kind + Int(negated)))
            )
        var result = self.property_set(name, negated)
        return _lower_unicode_class(self.nodes, result.lows, result.highs)

    def fold_class(mut self, mut value: _ClassSet):
        if not self.case_insensitive:
            return
        if self.unicode:
            _close_unicode_ranges(value.lows, value.highs)
        else:
            var original_lows = value.lows.copy()
            var original_highs = value.highs.copy()
            for i in range(len(original_lows)):
                var low = max(65, original_lows[i])
                var high = min(90, original_highs[i])
                if low <= high:
                    _append_range(value.lows, value.highs, low + 32, high + 32)
                low = max(97, original_lows[i])
                high = min(122, original_highs[i])
                if low <= high:
                    _append_range(value.lows, value.highs, low - 32, high - 32)

    def posix_set(mut self) raises -> _ClassSet:
        _ = self.advance_byte()
        _ = self.advance_byte()
        var negated = self.peek_byte() == ord("^")
        if negated:
            _ = self.advance_byte()
        var name = String()
        while self.peek_byte() >= 0 and self.peek_byte() != ord(":"):
            name += chr(self.advance_byte())
        if self.peek_byte() != ord(":") or self.peek_byte_offset(1) != ord("]"):
            raise Error("unclosed POSIX class")
        _ = self.advance_byte()
        _ = self.advance_byte()
        var result = _empty_class_set()
        for byte in range(128):
            var lower = 97 <= byte <= 122
            var upper = 65 <= byte <= 90
            var digit = 48 <= byte <= 57
            var space = byte == 32 or 9 <= byte <= 13
            var accepted: Bool
            if name == "alpha":
                accepted = lower or upper
            elif name == "alnum":
                accepted = lower or upper or digit
            elif name == "ascii":
                accepted = True
            elif name == "blank":
                accepted = byte == 32 or byte == 9
            elif name == "cntrl":
                accepted = byte < 32 or byte == 127
            elif name == "digit":
                accepted = digit
            elif name == "graph":
                accepted = 33 <= byte <= 126
            elif name == "lower":
                accepted = lower
            elif name == "print":
                accepted = 32 <= byte <= 126
            elif name == "punct":
                accepted = 33 <= byte <= 126 and not (lower or upper or digit)
            elif name == "space":
                accepted = space
            elif name == "upper":
                accepted = upper
            elif name == "word":
                accepted = lower or upper or digit or byte == 95
            elif name == "xdigit":
                accepted = digit or 65 <= byte <= 70 or 97 <= byte <= 102
            else:
                raise Error("unknown POSIX class")
            if accepted:
                _append_range(result.lows, result.highs, byte, byte)
        self.fold_class(result)
        if negated:
            _complement_unicode_ranges(
                result.lows, result.highs, 0x10FFFF if self.unicode else 255
            )
        return result^

    def class_atom(mut self) raises -> _ClassSet:
        if self.peek_byte() == ord("["):
            if self.peek_byte_offset(1) == ord(":"):
                return self.posix_set()
            _ = self.advance_byte()
            return self.class_ranges()
        var scalar = ord(self.advance_codepoint())
        if scalar == ord("\\"):
            if self.peek_byte() < 0:
                raise Error("incomplete class escape")
            var escaped = self.advance_byte()
            if escaped == ord("p") or escaped == ord("P"):
                var name = self.property_name()
                return self.property_set(name, escaped == ord("P"))
            var kind = _escaped_class_kind(escaped)
            if kind >= 0:
                var result = _empty_class_set()
                if self.unicode:
                    _unicode_shorthand_ranges(
                        result.lows, result.highs, kind, self.case_insensitive
                    )
                else:
                    _append_class_kind_ranges(result.lows, result.highs, kind)
                return result^
            scalar = self.parse_escaped_byte(escaped)
        var result = _empty_class_set()
        result.scalar = scalar
        _append_range(result.lows, result.highs, scalar, scalar)
        return result^

    def class_operator(self) -> Bool:
        var byte = self.peek_byte()
        return (
            byte == ord("&") or byte == ord("-") or byte == ord("~")
        ) and self.peek_byte_offset(1) == byte

    def class_union(mut self) raises -> _ClassSet:
        var result = _empty_class_set()
        self.skip_ignored()
        while (
            self.peek_byte() >= 0
            and self.peek_byte() != ord("]")
            and not self.class_operator()
        ):
            var term = self.class_atom()
            self.skip_ignored()
            if (
                term.scalar >= 0
                and self.peek_byte() == ord("-")
                and self.peek_byte_offset(1) != ord("-")
                and self.peek_byte_offset(1) != ord("]")
            ):
                _ = self.advance_byte()
                self.skip_ignored()
                var end = self.class_atom()
                if end.scalar < 0 or term.scalar > end.scalar:
                    raise Error("invalid character class range")
                term.highs[0] = end.scalar
            if term.scalar >= 0:
                self.fold_class(term)
            _class_union(result, term)
            self.skip_ignored()
        return result^

    def class_ranges(mut self) raises -> _ClassSet:
        self.skip_ignored()
        var negated = self.peek_byte() == ord("^")
        if negated:
            _ = self.advance_byte()
        var result = self.class_union()
        while self.class_operator():
            var operation = self.advance_byte()
            _ = self.advance_byte()
            var right = self.class_union()
            if operation == ord("&"):
                result = _class_intersection(result, right)
            elif operation == ord("-"):
                result = _class_difference(result, right)
            else:
                var first = _class_difference(result, right)
                var second = _class_difference(right, result)
                _class_union(first, second)
                result = first^
        if self.peek_byte() != ord("]"):
            raise Error("unclosed bracket class")
        _ = self.advance_byte()
        if negated:
            _complement_unicode_ranges(
                result.lows, result.highs, 0x10FFFF if self.unicode else 255
            )
        return result^

    def parse_bracket_class(mut self) raises -> Int:
        # Keep a standalone shorthand compact, including its complement.
        # For example [^\W] is exactly \w; expanding its Unicode intervals
        # builds thousands of byte-AST nodes for the same scalar predicate.
        var negated_shorthand = self.peek_byte() == ord("^")
        var shorthand_offset = Int(negated_shorthand)
        if (
            self.unicode
            and self.peek_byte_offset(shorthand_offset) == ord("\\")
            and self.peek_byte_offset(shorthand_offset + 2) == ord("]")
        ):
            var shorthand = _escaped_class_kind(
                self.peek_byte_offset(shorthand_offset + 1)
            )
            if shorthand >= 0:
                if negated_shorthand:
                    shorthand += 6 if shorthand <= 3 else -6
                for _ in range(shorthand_offset + 3):
                    _ = self.advance_byte()
                return self.add(
                    RegexNode.CharClass(
                        CharClassNode(
                            10 + shorthand - 1 if shorthand
                            <= 3 else 13 + shorthand - 7
                        )
                    )
                )
        var value = self.class_ranges()
        if self.unicode:
            return _lower_unicode_class(self.nodes, value.lows, value.highs)
        var branches = List[Int]()
        for start in range(0, max(1, len(value.lows)), MAX_CLASS_RANGES):
            var lows = StaticTuple[Int, MAX_CLASS_RANGES]()
            var highs = StaticTuple[Int, MAX_CLASS_RANGES]()
            var count = min(MAX_CLASS_RANGES, len(value.lows) - start)
            for i in range(count):
                if value.highs[start + i] > 255:
                    raise Error("byte class endpoint exceeds 255")
                lows[i] = value.lows[start + i]
                highs[i] = value.highs[start + i]
            branches.append(
                self.add(
                    RegexNode.BracketClass(
                        BracketClassNode(lows, highs, count, False)
                    )
                )
            )
        return _chunk_nodes(self.nodes, branches, True)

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
            if escaped == "x" or escaped == "u" or escaped == "U":
                var byte_escape = escaped == "x"
                var scalar = self.parse_escaped_byte(ord(escaped))
                if not self.unicode and scalar > 127 and byte_escape:
                    if scalar > 255:
                        raise Error("byte escape exceeds 255")
                    var lows = StaticTuple[Int, MAX_CLASS_RANGES]()
                    var highs = StaticTuple[Int, MAX_CLASS_RANGES]()
                    lows[0] = scalar
                    highs[0] = scalar
                    return self.add(
                        RegexNode.BracketClass(
                            BracketClassNode(lows, highs, 1, False)
                        )
                    )
                return self.add_literal(scalar)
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
                self.extended
                and first >= 0
                and (
                    first == 35
                    or _unicode_accepts(12, ord(self.peek_codepoint()))
                )
            ):
                break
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
