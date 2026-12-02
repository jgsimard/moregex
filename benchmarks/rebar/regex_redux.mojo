"""The pinned rebar regex-redux model, with compile-time prepared patterns."""
from moregex import Regex, count, find


def replace_all[pattern: String](text: String, replacement: String) -> String:
    var result = String()
    var start = 0
    while start < text.byte_length():
        var next = find[Regex(pattern)](text, start)
        if not next:
            break
        ref found = next.unsafe_value()
        # All patterns in this model have nonempty matches.
        result += text[byte = start : found._offsets.starts[0]]
        result += replacement
        start = found._offsets.ends[0]
    result += text[byte = start : text.byte_length()]
    return result


@inline(.never)
def execute_regex_redux(text: String) raises -> Int:
    var initial = text.byte_length()
    var sequence = replace_all[">[^\\n]*\\n|\\n"](text, "")
    var cleaned = sequence.byte_length()
    var output = String()
    comptime variants = [
        "agggtaaa|tttaccct",
        "[cgt]gggtaaa|tttaccc[acg]",
        "a[act]ggtaaa|tttacc[agt]t",
        "ag[act]gtaaa|tttac[agt]ct",
        "agg[act]taaa|ttta[agt]cct",
        "aggg[acg]aaa|ttt[cgt]ccct",
        "agggt[cgt]aa|tt[acg]accct",
        "agggta[cgt]a|t[acg]taccct",
        "agggtaa[cgt]|[acg]ttaccct",
    ]
    comptime for index in range(len(variants)):
        comptime pattern = variants[index]
        output += pattern + " " + String(count[Regex(pattern)](sequence)) + "\n"
    sequence = replace_all["tHa[Nt]"](sequence, "<4>")
    sequence = replace_all["aND|caN|Ha[DS]|WaS"](sequence, "<3>")
    sequence = replace_all["a[NSt]|BY"](sequence, "<2>")
    sequence = replace_all["<[^>]*>"](sequence, "|")
    sequence = replace_all["\\|[^|][^|]*\\|"](sequence, "-")
    output += (
        "\n"
        + String(initial)
        + "\n"
        + String(cleaned)
        + "\n"
        + String(sequence.byte_length())
        + "\n"
    )
    comptime expected = (
        "agggtaaa|tttaccct 6\n"
        "[cgt]gggtaaa|tttaccc[acg] 26\n"
        "a[act]ggtaaa|tttacc[agt]t 86\n"
        "ag[act]gtaaa|tttac[agt]ct 58\n"
        "agg[act]taaa|ttta[agt]cct 113\n"
        "aggg[acg]aaa|ttt[cgt]ccct 31\n"
        "agggt[cgt]aa|tt[acg]accct 31\n"
        "agggta[cgt]a|t[acg]taccct 32\n"
        "agggtaa[cgt]|[acg]ttaccct 43\n"
        "\n1016745\n1000000\n547899\n"
    )
    if output != expected:
        raise Error(
            "regex-redux output did not match the pinned expected output: "
            + output
        )
    return sequence.byte_length()
