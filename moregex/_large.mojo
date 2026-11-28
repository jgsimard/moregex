"""Prepared dispatch for large compile-time patterns."""
from ._syntax import Regex
from ._dfa import _count_cached
from ._literal_filter import _count_filtered
from ._table import (
    _TableResult,
    _TableWorkspace,
    _table_program,
    _table_find,
    _table_count,
    _build_table,
    _table_from,
)
from ._trie import (
    _literal_tree,
    _tree_literals,
    _trie_program,
    _trie_find,
    _trie_count,
    _trie_prepared_count,
    _trie_full,
)


def _literal_values(regex: Regex) -> List[String]:
    var values = List[String]()
    _tree_literals(regex.nodes, regex.root, values)
    return values^


def _literal_ids(values: List[String]) -> List[Int]:
    return List[Int](length=len(values), fill=0)


@inline(.always)
def _large_count[regex: Regex, mode: Int](text: StringSpan) -> Int:
    comptime if regex.capture_count == 0 and _literal_tree(
        regex.nodes, regex.root
    ):
        comptime values = _literal_values(regex)
        return _trie_prepared_count[values, _literal_ids(values), mode == 1](
            text
        )
    else:
        comptime guard mode != 2 else:
            return _count_cached[mode](
                _table_program[regex, True](), text, regex.capture_count
            )
        comptime built = _build_table(regex.nodes, regex.root)
        return _count_filtered[mode, built.literal_filter](
            _table_from[built](), text
        )


@inline(.always)
def _large_find[
    regex: Regex, offsets: Bool = False
](text: StringSpan, start: Int) -> Optional[_TableResult]:
    comptime if regex.capture_count == 0 and _literal_tree(
        regex.nodes, regex.root
    ):
        comptime values = _literal_values(regex)
        return _trie_find(
            _trie_program[values, _literal_ids(values)](), text, start
        )
    else:
        var program = _table_program[regex, offsets]()
        var work = _TableWorkspace(
            program.state_count, 2 * regex.capture_count if offsets else 0
        )
        return _table_find[2 if offsets else 0](program, text, start, work)


@inline(.always)
def _large_matches[regex: Regex](text: StringSpan) -> Bool:
    comptime if regex.capture_count == 0 and _literal_tree(
        regex.nodes, regex.root
    ):
        comptime values = _literal_values(regex)
        return _trie_full(_trie_program[values, _literal_ids(values)](), text)
    else:
        var program = _table_program[regex]()
        var work = _TableWorkspace(program.state_count, 0)
        return Bool(_table_find[0](program, text, 0, work, True, True))
