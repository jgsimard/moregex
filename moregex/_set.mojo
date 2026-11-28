"""Compile-time multiple-pattern search preserving IDs and pattern priority."""
from ._syntax import Regex
from ._dfa import _count_cached
from ._literal_filter import _count_filtered
from ._literal_filter_plan import _LiteralFilterPlan, _append_literal_branches
from ._ast import LiteralNode
from ._table import (
    _TableBuild,
    _TableProgram,
    _TableWorkspace,
    _TableResult,
    _append_table_pattern,
    _pack_code,
    _pack_filters,
    _freeze,
    _table_find,
    _table_count,
    _table_context,
    _NFAInstruction,
)
from ._trie import _trie_program, _trie_find, _trie_count, _trie_prepared_count
from ._program_size import _program_states, MAX_PROGRAM_STATES
from std.utils import StaticTuple
from std.os import abort


struct RegexSet(ImplicitlyCopyable):
    """An ordered set of compile-time patterns; captures are not returned.

    Earlier patterns win ties at the same start. Each pattern is parsed in its
    own flag scope. Use as a comptime API parameter, just like Regex.
    """

    var patterns: List[String]
    var case_insensitive: Bool
    var unicode: Bool

    def __init__(
        out self,
        patterns: List[String],
        *,
        case_insensitive: Bool = False,
        unicode: Bool = False,
    ):
        self.patterns = patterns.copy()
        self.case_insensitive = case_insensitive
        self.unicode = unicode

    def __init__(out self, *, copy: Self):
        self.patterns = copy.patterns.copy()
        self.case_insensitive = copy.case_insensitive
        self.unicode = copy.unicode

    def __init__(out self, *, deinit move: Self):
        self.patterns = move.patterns^
        self.case_insensitive = move.case_insensitive
        self.unicode = move.unicode


@fieldwise_init
struct PatternMatch(TrivialRegisterPassable):
    """The matching pattern ID and half-open UTF-8 byte offsets."""

    var _pattern: Int
    var _start: Int
    var _end: Int

    @inline(.always)
    def pattern_id(self) -> Int:
        return self._pattern

    @inline(.always)
    def start(self) -> Int:
        return self._start

    @inline(.always)
    def end(self) -> Int:
        return self._end


@fieldwise_init
struct _SetAnalysis(Copyable):
    var regexes: List[Regex]
    var literals: List[String]
    var ids: List[Int]
    var all_literals: Bool


def _analyze_set(patterns: RegexSet) -> _SetAnalysis:
    var regexes = List[Regex]()
    var literals = List[String]()
    var ids = List[Int]()
    var all_literals = True
    var states = 0
    for i in range(len(patterns.patterns)):
        var regex = Regex(
            patterns.patterns[i],
            case_insensitive=patterns.case_insensitive,
            unicode=patterns.unicode,
        )
        states += _program_states(regex.nodes, regex.root)
        if states > MAX_PROGRAM_STATES:
            abort("compiled regex set exceeds the 100 MiB program budget")
        # A single literal per pattern qualifies. Alternations retain their
        # own ordering through the general program, rather than changing IDs.
        if regex.nodes[regex.root].isa[LiteralNode]():
            literals.append(regex.nodes[regex.root][LiteralNode].value)
            ids.append(i)
        else:
            all_literals = False
        regexes.append(regex)
    return _SetAnalysis(regexes^, literals^, ids^, all_literals)


def _set_build(analysis: _SetAnalysis) -> _TableBuild:
    var program = List[_NFAInstruction]()
    var starts = String()
    var prefixes = List[List[StaticTuple[UInt64, 4]]]()
    for i in range(len(analysis.regexes)):
        ref regex = analysis.regexes[i]
        _append_table_pattern(
            regex.nodes, regex.root, i, program, starts, prefixes
        )
    var literal_filter = _LiteralFilterPlan()
    if len(prefixes) >= 16:
        for regex in analysis.regexes:
            _append_literal_branches(regex.nodes, regex.root, literal_filter)
    return _TableBuild(
        _pack_code(program),
        starts,
        _pack_filters(prefixes),
        len(program),
        len(prefixes),
        _table_context(program),
        literal_filter^,
    )


def _set_table[built: _TableBuild]() -> _TableProgram:
    return _TableProgram(
        _freeze[built.code](),
        _freeze[built.starts](),
        _freeze[built.filters](),
        built.state_count,
        built.branch_count,
        built.context,
    )


@inline(.always)
def _set_count[
    patterns: RegexSet, spans: Bool = False
](text: StringSpan) -> Int:
    comptime if len(patterns.patterns) == 0:
        return 0
    else:
        comptime analysis = _analyze_set(patterns)
        comptime if analysis.all_literals:
            return _trie_prepared_count[analysis.literals, analysis.ids, spans](
                text
            )
        else:
            comptime built = _set_build(analysis)
            return _count_filtered[1 if spans else 0, built.literal_filter](
                _set_table[built](), text
            )


@inline(.always)
def _set_find[
    patterns: RegexSet
](text: StringSpan, start: Int = 0) -> Optional[PatternMatch]:
    comptime if len(patterns.patterns) == 0:
        return None
    else:
        comptime analysis = _analyze_set(patterns)
        var result: Optional[_TableResult]
        comptime if analysis.all_literals:
            result = _trie_find(
                _trie_program[analysis.literals, analysis.ids](),
                text,
                max(0, start),
            )
        else:
            var program = _set_table[_set_build(analysis)]()
            var work = _TableWorkspace(program.state_count, 0)
            result = _table_find[0](program, text, max(0, start), work)
        if not result:
            return None
        ref found = result.unsafe_value()
        return PatternMatch(found.pattern, found.span.start, found.span.end)
