"""Generate Unicode 16 property ranges and UCD aliases for the regex parser."""

import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path

from generate_unicode_properties import BASE, HASHES as CORE_HASHES, ROOT

HASHES = {
    **CORE_HASHES,
    "Scripts.txt": "9e88f0a677df47311106340be8ede2ecdacd9c1c931831218d2be6d5508e0039",
    "ScriptExtensions.txt": "049117ce26b9769fe2749b06eef51a50a89faef4a97764dd2d81daa715980700",
    "PropertyAliases.txt": "33a9f2266ad6b8e8de05c0ea3dfac411ac62cf8839ff1c94057471e4c5f6a2b3",
    "PropertyValueAliases.txt": "440fd3e5460b9bfe31da67b6f923992e1989d31fe2ed91e091c4b8f8e2620bf9",
    "GraphemeBreakProperty.txt": "c29360bd6f7132811d701d29069541e827eb44bfc4c8fbde8c370d6982689dc1",
    "emoji-data.txt": "f1365a5173eee18e1f98b240cdc492e84a25f1ce7e0c9d1094eb29c41a22696a",
}


def normalize(value):
    return "".join(c.lower() for c in value if c not in "_- \t\r\n\f\v").replace(":", "=")


def merged(ranges):
    result = []
    for low, high in sorted(ranges):
        if result and low <= result[-1][1] + 1:
            result[-1] = (result[-1][0], max(high, result[-1][1]))
        else:
            result.append((low, high))
    return result


def subtract(left, right):
    result = []
    cursor = 0
    for low, high in merged(left):
        while cursor < len(right) and right[cursor][1] < low:
            cursor += 1
        i = cursor
        while i < len(right) and right[i][0] <= high:
            a, b = right[i]
            if a > low:
                result.append((low, a - 1))
            low = max(low, b + 1)
            i += 1
        if low <= high:
            result.append((low, high))
    return result


def records(text):
    for line in text.splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            yield [value.strip() for value in line.split(";")]


def interval(text):
    low, _, high = text.partition("..")
    return int(low, 16), int(high or low, 16)


def generate():
    sources = {}
    for name, digest in HASHES.items():
        raw = (BASE / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"Unicode source checksum mismatch: {name}")
        sources[name] = raw.decode()

    prop_aliases = {}
    for values in records(sources["PropertyAliases.txt"]):
        for value in values:
            prop_aliases[normalize(value)] = values
    value_aliases = defaultdict(dict)
    for kind, *values in records(sources["PropertyValueAliases.txt"]):
        for value in values:
            value_aliases[normalize(kind)][normalize(value)] = values

    properties = defaultdict(list)
    pending = None
    for row in records(sources["UnicodeData.txt"]):
        scalar, name, category = int(row[0], 16), row[1], row[2]
        if name.endswith(", First>"):
            pending = scalar
            continue
        low = pending if name.endswith(", Last>") else scalar
        pending = None
        properties["gc=" + normalize(category)].append((low, scalar))
    categories = list(properties)
    for key in categories:
        properties[key[:4]].extend(properties[key])
    properties["gc=lc"] = sum((properties["gc=" + c] for c in ("lu", "ll", "lt")), [])
    assigned = merged(sum((properties[key] for key in categories), []))
    properties["gc=cn"] = subtract([(0, 0x10FFFF)], assigned)
    properties["gc=c"].extend(properties["gc=cn"])

    for filename in ("DerivedCoreProperties.txt", "PropList.txt", "emoji-data.txt"):
        for row in records(sources[filename]):
            if len(row) != 2:
                continue
            limits, prop = row
            properties[normalize(prop)].append(interval(limits))
    properties["any"] = [(0, 0x10FFFF)]
    properties["ascii"] = [(0, 127)]
    properties["assigned"] = assigned

    for limits, script in records(sources["Scripts.txt"]):
        short = value_aliases["sc"][normalize(script)][0]
        properties["sc=" + normalize(short)].append(interval(limits))
    script_keys = [key for key in properties if key.startswith("sc=")]
    properties["sc=zzzz"] = subtract([(0, 0x10FFFF)], merged(sum((properties[k] for k in script_keys), [])))
    extensions = defaultdict(list)
    overridden = []
    for limits, scripts in records(sources["ScriptExtensions.txt"]):
        limits = interval(limits)
        overridden.append(limits)
        for script in scripts.split():
            extensions[normalize(script)].append(limits)
    overridden = merged(overridden)
    for key in [key for key in properties if key.startswith("sc=")]:
        short = key[3:]
        properties["scx=" + short] = subtract(properties[key], overridden) + extensions[short]

    for limits, value in records(sources["GraphemeBreakProperty.txt"]):
        short = value_aliases["gcb"][normalize(value)][0]
        properties["gcb=" + normalize(short)].append(interval(limits))
    explicit = merged(sum((v for k, v in properties.items() if k.startswith("gcb=")), []))
    properties["gcb=xx"] = subtract([(0, 0x10FFFF)], explicit)

    properties = {key: merged(value) for key, value in sorted(properties.items())}
    aliases = {}
    for key in properties:
        if "=" not in key:
            for alias in prop_aliases.get(key, [key]):
                aliases[normalize(alias)] = key
            aliases[key] = key
            continue
        kind, value = key.split("=")
        values = value_aliases["sc" if kind == "scx" else kind].get(value, [value])
        for alias in values:
            if kind in ("gc", "sc"):
                aliases.setdefault(normalize(alias), key)
            for prefix in prop_aliases.get(kind, [kind]):
                aliases[normalize(prefix) + "=" + normalize(alias)] = key

    data, index = "", ""
    ids = {}
    for i, (key, ranges) in enumerate(properties.items()):
        ids[key] = i
        begin = len(data) // 12
        data += "".join(f"{low:06X}{high:06X}" for low, high in ranges)
        index += f"{begin:06X}{len(data) // 12:06X}"
    names = "\n" + "".join(f"{name}:{ids[key]:06X}\n" for name, key in sorted(aliases.items()))
    lines = ['"""Generated Unicode 16.0.0 properties and aliases; do not edit.',
             'Generator: scripts/generate_unicode_property_names.py.',
             'License: Unicode-3.0; see UNICODE-LICENSE.txt.', '"""', '',
             'from ._unicode_properties import _property_hex', '']
    for name, value in (("RANGES", data), ("INDEX", index), ("ALIASES", names)):
        lines.append(f"comptime _NAMED_PROPERTY_{name} = StaticString(")
        for start in range(0, len(value), 96):
            lines.append("    " + json.dumps(value[start:start + 96]))
        lines.extend((")", ""))
    lines.append('''
def _normalize_property_name(name: String) -> String:
    var result = String()
    for value in name.as_bytes():
        var byte = Int(value)
        if byte == 45 or byte == 95 or byte == 32 or 9 <= byte <= 13:
            continue
        if 65 <= byte <= 90:
            byte += 32
        if byte == 58:
            byte = 61
        result += chr(byte)
    return result


def _named_property_id(name: String) -> Int:
    var needle = "\\n" + _normalize_property_name(name) + ":"
    var found = String(_NAMED_PROPERTY_ALIASES).find(needle).or_else(-1)
    if found < 0:
        return -1
    return _property_hex(_NAMED_PROPERTY_ALIASES, found + needle.byte_length())


def _append_named_property_ranges(
    index: Int, mut lows: List[Int], mut highs: List[Int]
):
    var begin = _property_hex(_NAMED_PROPERTY_INDEX, index * 12)
    var end = _property_hex(_NAMED_PROPERTY_INDEX, index * 12 + 6)
    for row in range(begin, end):
        lows.append(_property_hex(_NAMED_PROPERTY_RANGES, row * 12))
        highs.append(_property_hex(_NAMED_PROPERTY_RANGES, row * 12 + 6))


@inline(.always)
def _named_property_contains(index: Int, scalar: Int) -> Bool:
    var low = _property_hex(_NAMED_PROPERTY_INDEX, index * 12)
    var end = _property_hex(_NAMED_PROPERTY_INDEX, index * 12 + 6)
    var high = end
    while low < high:
        var mid = (low + high) // 2
        if _property_hex(_NAMED_PROPERTY_RANGES, mid * 12 + 6) < scalar:
            low = mid + 1
        else:
            high = mid
    return (
        low < end and _property_hex(_NAMED_PROPERTY_RANGES, low * 12) <= scalar
    )
''')
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--download", action="store_true", help="download missing, checksum-pinned UCD sources from unicode.org")
    args = parser.parse_args()
    if args.download:
        from urllib.request import urlopen
        for name, digest in HASHES.items():
            path = BASE / name
            if path.exists():
                continue
            relative = {"GraphemeBreakProperty.txt": "auxiliary/GraphemeBreakProperty.txt",
                        "emoji-data.txt": "emoji/emoji-data.txt"}.get(name, name)
            raw = urlopen("https://www.unicode.org/Public/16.0.0/ucd/" + relative, timeout=60).read()
            if hashlib.sha256(raw).hexdigest() != digest:
                raise ValueError(f"Unicode source checksum mismatch: {name}")
            path.write_bytes(raw)
    target = ROOT / "moregex/_unicode_property_names.mojo"
    result = generate()
    if args.check:
        if target.read_text() != result:
            raise SystemExit("Unicode property name tables need regeneration")
    else:
        target.write_text(result)
