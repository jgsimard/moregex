"""Build immutable literal tables natively during the benchmark build."""
from moregex._syntax import _plain_alternation_info, _plain_literal
from moregex._program_size import MAX_PROGRAM_STATES
from moregex._trie import _build_trie, _TrieBuild
from moregex._simd import CLASS_SIMD_WIDTH
from runner import read_config


def main() raises:
    var config = read_config()
    if len(config.patterns) == 0 or config.case_insensitive:
        return
    var info: Array[Int, 5]
    var built: _TrieBuild
    if len(config.patterns) == 1:
        var parsed = _plain_alternation_info(config.patterns[0])
        if not parsed:
            return
        info = parsed.unsafe_value().copy()
        if info[1] > MAX_PROGRAM_STATES:
            raise Error("compiled regex exceeds the 100 MiB program budget")
        built = _build_trie(List[String](), config.patterns[0])
    else:
        var minimum = 1 << 30
        var low = 255
        var high = 0
        var size = 0
        for pattern in config.patterns:
            if not _plain_literal(pattern):
                return
            size += pattern.byte_length()
            minimum = min(minimum, pattern.byte_length())
            for byte in pattern.as_bytes():
                low = min(low, Int(byte))
                high = max(high, Int(byte))
        if size > MAX_PROGRAM_STATES:
            raise Error("compiled regex set exceeds the 100 MiB program budget")
        info = [len(config.patterns), size, minimum, low, high]
        built = _build_trie(config.patterns)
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
            var value = String(info[i])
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
