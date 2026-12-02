"""Binary-safe matching of compile-time regexes over arbitrary input bytes.

The owned buffer preserves every byte, including invalid UTF-8. Unicode atoms
validate scalars in the shared bytecode matcher; byte atoms can match any byte.
"""
from ._syntax import Regex
from ._set import (
    RegexSet,
    PatternMatch,
    _analyze_set,
    _set_build,
    _set_table,
    _set_max_captures,
)
from ._table import (
    _TableProgram,
    _table_program,
    _table_find,
    _table_count,
    _TableWorkspace,
    _freeze,
)
from ._find import RegexMatch
from ._capture_names import _encode_capture_names
from std.utils import StaticTuple
from ._capture_analysis import _constant_capture_count
from ._execute import _count_impl
from ._ascii_dfa import _AsciiDfa, _ascii_dfa, _ascii_dfa_count
from ._ast import CharClassNode
from ._analysis import _is_anchored_prefix_delimited_line
from ._line_kernels import _count_anchored_prefix_delimited_lines
from ._width import _semantic_minimum_width
from ._required import (
    _required_literals,
    _short_literal_set,
    _candidate_line_start,
    _capture_candidate,
)


def _bytes_text(data: Span[UInt8, _]) -> String:
    var result = String(unsafe_uninit_length=len(data))
    result.unsafe_as_bytes_mut().copy_from(data)
    return result


def _byte_count_plan_safe(regex: Regex) -> Bool:
    # The Unicode-dot aggregation kernels assume valid input. Retain bytecode
    # validation for these shapes when consuming arbitrary bytes.
    if _semantic_minimum_width(regex.nodes, regex.root) == 0:
        return False
    for node in regex.nodes:
        if node.isa[CharClassNode]():
            var kind = node[CharClassNode].kind
            if kind == 5 or kind == 6:
                return False
    return True


def _count_bytes[regex: Regex, mode: Int](data: Span[UInt8, _]) -> Int:
    var text = _bytes_text(data)
    comptime if mode == 2 and regex.capture_count > 0 and _byte_count_plan_safe(
        regex
    ):
        comptime fixed = _constant_capture_count[regex]()
        comptime if fixed >= 0:
            return _count_impl[regex, False](text) * fixed
    return _table_count[mode](
        _table_program[regex, mode == 2](), text, regex.capture_count
    )


def count_bytes[regex: Regex](data: Span[UInt8, _]) -> Int:
    return _count_bytes[regex, 0](data)


def count_spans_bytes[regex: Regex](data: Span[UInt8, _]) -> Int:
    return _count_bytes[regex, 1](data)


def count_captures_bytes[regex: Regex](data: Span[UInt8, _]) -> Int:
    return _count_bytes[regex, 2](data)


def find_bytes[
    regex: Regex
](data: Span[UInt8, _], start: Int = 0) -> Optional[
    RegexMatch[regex.capture_count]
]:
    var text = _bytes_text(data)
    return _find_bytes_span[regex](text, start)


def _find_bytes_span[
    regex: Regex
](text: StringSpan, start: Int) -> Optional[RegexMatch[regex.capture_count]]:
    var program = _table_program[regex, True]()
    var work = _TableWorkspace(program.state_count, 2 * regex.capture_count)
    var found = _table_find[2](program, text, max(0, start), work)
    if not found:
        return None
    ref hit = found.unsafe_value()
    var starts = StaticTuple[Int, regex.capture_count + 1]()
    var ends = StaticTuple[Int, regex.capture_count + 1]()
    starts[0] = hit.span.start
    ends[0] = hit.span.end
    for group in range(regex.capture_count):
        starts[group + 1] = hit.payload[2 * group]
        ends[group + 1] = hit.payload[2 * group + 1]
    var result = RegexMatch[regex.capture_count](starts, ends)
    result._names = _freeze[_encode_capture_names(regex.capture_names)]()
    return result


def search_bytes[regex: Regex](data: Span[UInt8, _]) -> Bool:
    var text = _bytes_text(data)
    var program = _table_program[regex]()
    var work = _TableWorkspace(program.state_count, 0)
    return Bool(_table_find[0](program, text, 0, work))


def matches_bytes[regex: Regex](data: Span[UInt8, _]) -> Bool:
    var text = _bytes_text(data)
    var program = _table_program[regex]()
    var work = _TableWorkspace(program.state_count, 0)
    return Bool(_table_find[0](program, text, 0, work, True, True))


def _set_count_bytes[
    patterns: RegexSet, mode: Int
](data: Span[UInt8, _]) -> Int:
    comptime if len(patterns.patterns) == 0:
        return 0
    comptime analysis = _analyze_set(patterns)
    comptime built = _set_build(analysis, mode == 2)
    comptime maximum = _set_max_captures(analysis)
    var text = _bytes_text(data)
    return _table_count[mode](_set_table[built](), text, maximum)


def count_bytes[patterns: RegexSet](data: Span[UInt8, _]) -> Int:
    return _set_count_bytes[patterns, 0](data)


def count_spans_bytes[patterns: RegexSet](data: Span[UInt8, _]) -> Int:
    return _set_count_bytes[patterns, 1](data)


def count_captures_bytes[patterns: RegexSet](data: Span[UInt8, _]) -> Int:
    return _set_count_bytes[patterns, 2](data)


def _valid_utf8(text: StringSpan) -> Bool:
    from ._unicode_predicates import _scalar_at

    var position = 0
    while position < text.byte_length():
        var scalar = _scalar_at(text, position)
        if scalar < 0:
            return False
        position += 1 if scalar < 128 else (
            2 if scalar < 0x800 else (3 if scalar < 0x10000 else 4)
        )
    return True


def _grep_program_bytes[
    captures: Bool
](program: _TableProgram, data: Span[UInt8, _], groups: Int) -> Int:
    var text = _bytes_text(data)
    var start = 0
    var total = 0
    var work = _TableWorkspace(program.state_count, 0)
    while start < text.byte_length():
        var newline = text.find("\n", start).or_else(text.byte_length())
        var end = newline
        if end > start and text.as_bytes()[end - 1] == UInt8(13):
            end -= 1
        var line = text[byte=start:end]
        comptime if captures:
            total += _table_count[2](program, line, groups)
        else:
            total += Int(Bool(_table_find[0](program, line, 0, work)))
        start = newline + 1
    return total


def grep_bytes[regex: Regex](data: Span[UInt8, _]) -> Int:
    return _grep_regex_bytes[regex, False](data)


def grep_captures_bytes[regex: Regex](data: Span[UInt8, _]) -> Int:
    return _grep_regex_bytes[regex, True](data)


def _grep_regex_bytes[
    regex: Regex, captures: Bool
](data: Span[UInt8, _]) -> Int:
    var text = _bytes_text(data)
    comptime needles = _required_literals(regex.nodes, regex.root)
    comptime filtered = _short_literal_set(needles, 1)
    comptime fixed = _constant_capture_count[regex]()
    comptime if captures and fixed >= 0 and _is_anchored_prefix_delimited_line[
        regex.nodes, regex.root
    ]():
        return (
            _count_anchored_prefix_delimited_lines[
                regex, not _byte_count_plan_safe(regex)
            ](text)
            * fixed
        )
    var program = _table_program[regex, captures and fixed < 0]()
    var fast = Optional[_AsciiDfa]()
    comptime if captures and fixed >= 0 and not filtered and regex.uses_table:
        fast = _ascii_dfa[regex]()
    var work = _TableWorkspace(program.state_count, 0)
    var start = 0
    var total = 0
    while start < text.byte_length():
        comptime if filtered:
            start = _candidate_line_start[needles](text, start)
            if start < 0:
                break
        var newline = text.find("\n", start).or_else(text.byte_length())
        var end = newline
        if end > start and text.as_bytes()[end - 1] == UInt8(13):
            end -= 1
        var line = text[byte=start:end]
        comptime if captures:
            comptime if fixed >= 0:
                if fast:
                    var result = _ascii_dfa_count(fast.unsafe_value(), line)
                    if result:
                        total += result.unsafe_value() * fixed
                        start = newline + 1
                        continue
                comptime if _byte_count_plan_safe(regex):
                    total += _count_impl[regex, False](line) * fixed
                else:
                    total += _table_count[0](program, line) * fixed
            else:
                if _capture_candidate[regex](line):
                    total += _table_count[2](program, line, regex.capture_count)
        else:
            total += Int(Bool(_table_find[0](program, line, 0, work)))
        start = newline + 1
    return total


def grep_bytes[patterns: RegexSet](data: Span[UInt8, _]) -> Int:
    comptime analysis = _analyze_set(patterns)
    return _grep_program_bytes[False](
        _set_table[_set_build(analysis)](), data, 0
    )


def grep_captures_bytes[patterns: RegexSet](data: Span[UInt8, _]) -> Int:
    comptime analysis = _analyze_set(patterns)
    comptime maximum = _set_max_captures(analysis)
    return _grep_program_bytes[True](
        _set_table[_set_build(analysis, True)](), data, maximum
    )


def search_bytes[patterns: RegexSet](data: Span[UInt8, _]) -> Bool:
    comptime if len(patterns.patterns) == 0:
        return False
    comptime analysis = _analyze_set(patterns)
    var text = _bytes_text(data)
    var program = _set_table[_set_build(analysis)]()
    var work = _TableWorkspace(program.state_count, 0)
    return Bool(_table_find[0](program, text, 0, work))


def matches_bytes[patterns: RegexSet](data: Span[UInt8, _]) -> Bool:
    comptime if len(patterns.patterns) == 0:
        return False
    comptime analysis = _analyze_set(patterns)
    var text = _bytes_text(data)
    var program = _set_table[_set_build(analysis)]()
    var work = _TableWorkspace(program.state_count, 0)
    return Bool(_table_find[0](program, text, 0, work, True, True))


def find_bytes[
    patterns: RegexSet
](data: Span[UInt8, _], start: Int = 0) -> Optional[PatternMatch]:
    var text = _bytes_text(data)
    return _find_bytes_span[patterns](text, start)


def _find_bytes_span[
    patterns: RegexSet
](text: StringSpan, start: Int) -> Optional[PatternMatch]:
    comptime if len(patterns.patterns) == 0:
        return None
    comptime analysis = _analyze_set(patterns)
    var program = _set_table[_set_build(analysis)]()
    var work = _TableWorkspace(program.state_count, 0)
    var found = _table_find[0](program, text, max(0, start), work)
    if not found:
        return None
    ref hit = found.unsafe_value()
    return PatternMatch(hit.pattern, hit.span.start, hit.span.end)


from ._set import PatternCaptures, _set_find_captures


def find_captures_bytes[
    regex: Regex
](data: Span[UInt8, _], start: Int = 0) -> Optional[
    RegexMatch[regex.capture_count]
]:
    return find_bytes[regex](data, start)


def find_captures_bytes[
    patterns: RegexSet
](data: Span[UInt8, _], start: Int = 0) -> Optional[PatternCaptures]:
    var text = _bytes_text(data)
    return _set_find_captures[patterns](text, start)


def findall_bytes[
    regex: Regex
](data: Span[UInt8, _]) -> List[RegexMatch[regex.capture_count]]:
    var text = _bytes_text(data)
    var result = List[RegexMatch[regex.capture_count]]()
    var start = 0
    var last_end = -1
    while start <= len(data):
        var next = _find_bytes_span[regex](text, start)
        if not next:
            break
        var found = next.unsafe_value()
        var begin = found._offsets.starts[0]
        var end = found._offsets.ends[0]
        if begin == end and end == last_end:
            start = end + 1
            continue
        result.append(found)
        last_end = end
        start = end if end > begin else end + 1
    return result^


def findall_bytes[
    patterns: RegexSet
](data: Span[UInt8, _]) -> List[PatternMatch]:
    var text = _bytes_text(data)
    var result = List[PatternMatch]()
    var start = 0
    var last_end = -1
    while start <= len(data):
        var next = _find_bytes_span[patterns](text, start)
        if not next:
            break
        var found = next.unsafe_value()
        if found.start() == found.end() and found.end() == last_end:
            start = found.end() + 1
            continue
        result.append(found)
        last_end = found.end()
        start = found.end() if found.end() > found.start() else found.end() + 1
    return result^


def finditer_bytes[
    regex: Regex
](data: Span[UInt8, _]) -> List[RegexMatch[regex.capture_count]]:
    return findall_bytes[regex](data)


def finditer_bytes[
    patterns: RegexSet
](data: Span[UInt8, _]) -> List[PatternMatch]:
    return findall_bytes[patterns](data)
