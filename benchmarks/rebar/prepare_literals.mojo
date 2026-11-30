"""Build immutable literal tables natively during the benchmark build."""
from moregex._syntax import _plain_alternation_info
from moregex._program_size import MAX_PROGRAM_STATES
from moregex._trie import _build_trie
from moregex._simd import CLASS_SIMD_WIDTH
from runner import read_config


def main() raises:
    var config = read_config()
    if len(config.patterns) != 1 or config.case_insensitive:
        raise Error("expected one case-sensitive literal alternation")
    var info = _plain_alternation_info(config.patterns[0])
    if not info:
        return
    if info.unsafe_value()[1] > MAX_PROGRAM_STATES:
        raise Error("compiled regex exceeds the 100 MiB program budget")
    var built = _build_trie(List[String](), config.patterns[0])
    with open("/dev/stdout", "w") as output:
        output.write(
            "nodes:"
            + String(built.nodes.byte_length())
            + ":"
            + built.nodes
            + "\n"
        )
        output.write(
            "edges:"
            + String(built.edges.byte_length())
            + ":"
            + built.edges
            + "\n"
        )
        output.write(
            "dense:"
            + String(built.dense.byte_length())
            + ":"
            + built.dense
            + "\n"
        )
        for i in range(5):
            var value = String(info.unsafe_value()[i])
            output.write(
                "info:" + String(value.byte_length()) + ":" + value + "\n"
            )
        var maximum = String(built.maximum)
        output.write(
            "maximum:" + String(maximum.byte_length()) + ":" + maximum + "\n"
        )
        var width = String(CLASS_SIMD_WIDTH)
        output.write(
            "width:" + String(width.byte_length()) + ":" + width + "\n"
        )
