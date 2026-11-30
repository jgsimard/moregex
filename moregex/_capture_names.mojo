"""Capture-name metadata shared by the parser and result APIs."""


def _encode_capture_names(names: List[String]) -> String:
    var result = String("\n")
    for index in range(len(names)):
        if names[index].byte_length() > 0:
            result += names[index] + ":" + String(index + 1) + "\n"
    return result


def _capture_name_index(names: StringSpan, name: String) raises -> Int:
    var needle = "\n" + name + ":"
    var offset = String(names).find(needle).or_else(-1)
    if offset < 0:
        raise Error("unknown capture name: " + name)
    offset += needle.byte_length()
    var index = 0
    while offset < names.byte_length() and names.as_bytes()[offset] != UInt8(
        10
    ):
        index = index * 10 + Int(names.as_bytes()[offset]) - 48
        offset += 1
    return index
