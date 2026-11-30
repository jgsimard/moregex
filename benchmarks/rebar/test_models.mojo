"""Check rebar model semantics, including byte spans, captures, and CRLF."""

from std.testing import assert_equal
from moregex import Regex, RegexSet
from runner import execute_once, prepared_patterns


def main() raises:
    comptime patterns = prepared_patterns("0:3:a:b5:猫\nx")
    comptime assert len(patterns) == 3
    comptime assert patterns[0] == ""
    comptime assert patterns[1] == "a:b"
    comptime assert patterns[2] == "猫\nx"
    var runtime_patterns = prepared_patterns("0:3:a:b5:猫\nx")
    assert_equal(len(runtime_patterns), 3)
    assert_equal(runtime_patterns[0], "")
    assert_equal(runtime_patterns[1], "a:b")
    assert_equal(runtime_patterns[2], "猫\nx")
    comptime packed_set = RegexSet(prepared_patterns("1:a1:b3:猫"), unicode=True)
    assert_equal(execute_once[packed_set, 0]("ab猫"), 3)
    assert_equal(execute_once[packed_set, 1]("ab猫"), 5)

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
