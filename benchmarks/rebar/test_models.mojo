"""Check rebar model semantics, including byte spans, captures, and CRLF."""

from std.testing import assert_equal
from moregex import Regex
from runner import execute_once


def main() raises:
    comptime branches = Regex("([a-z]+)|([0-9]+)")
    var text = String("ab12\nx\r\n34")
    assert_equal(execute_once[branches, 0](text), 4)
    assert_equal(execute_once[branches, 1](text), 7)
    assert_equal(execute_once[branches, 2](text), 8)
    assert_equal(execute_once[branches, 3](text), 3)
    assert_equal(execute_once[branches, 4](text), 8)

    comptime optional = Regex("([a-z]+)([0-9]+)?")
    assert_equal(execute_once[optional, 4]("ab12\nx\r\n"), 5)
    comptime anchored = Regex("^([a-z]+)$")
    assert_equal(execute_once[anchored, 4]("a\r\nb\n12\r\n"), 4)
    comptime empty_line = Regex("^$")
    assert_equal(execute_once[empty_line, 3]("\n\n"), 2)
    assert_equal(execute_once[empty_line, 3]("a\n"), 0)
    assert_equal(execute_once[empty_line, 3](""), 0)
    comptime utf8 = Regex("猫", unicode=True)
    assert_equal(execute_once[utf8, 1]("猫猫"), 6)
    print("Rebar matching model checks passed.")
