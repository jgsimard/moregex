"""Generate the offline Unicode 16 simple-fold equivalence table (C + S)."""

import argparse
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "scripts/unicode/16.0.0/CaseFolding.txt"
TARGET = ROOT / "moregex/_unicode_casefold.mojo"


def generate():
    raw = SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest() != "6f1f9c588eb4a5c718d9e8f93b782685e5c7fec872cf05e8e6878053599e09bb":
        raise ValueError("Unicode 16 CaseFolding source checksum mismatch")
    parents = {}

    def root(value):
        parents.setdefault(value, value)
        if parents[value] != value:
            parents[value] = root(parents[value])
        return parents[value]

    pairs = []
    for line in raw.decode().splitlines():
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        key, status, mapping, _ = map(str.strip, line.split(";"))
        if status not in {"C", "S"}:
            continue
        values = mapping.split()
        if len(values) != 1:
            raise ValueError("simple folding must map to exactly one scalar")
        key, value = int(key, 16), int(values[0], 16)
        parents[root(key)] = root(value)
        pairs.append((key, value))
    groups = {}
    for value in sorted(parents):
        groups.setdefault(root(value), []).append(value)
    members, rows = [], []
    for group in sorted(groups.values()):
        offset = len(members)
        members.extend(group)
        if len(group) >= 16:
            raise ValueError("equivalence class exceeds packed row capacity")
        for value in group:
            rows.append((value << 32) | (offset << 4) | len(group))
    rows.sort()
    # Check the complete normative relation, not only selected sample letters.
    canonical = {value: root(value) for value in parents}
    assert all(canonical[left] == canonical[right] for left, right in pairs)
    assert sum(len(group) for group in groups.values()) == len(rows)
    text = [
        '"""Generated Unicode 16.0.0 simple folding. Do not edit.',
        "",
        "Source: https://www.unicode.org/Public/16.0.0/ucd/CaseFolding.txt",
        f"SHA-256: {hashlib.sha256(raw).hexdigest()}",
        "Generator: scripts/generate_unicode_casefold.py (C/S only; no F/T).",
        'License: Unicode-3.0; see UNICODE-LICENSE.txt beside this module.',
        '"""',
        "",
        f"comptime _FOLD_COUNT = {len(rows)}",
        "",
        "# Rows: six hex digits for the scalar, four for the member offset,",
        "# one for the equivalence-class size. Strings avoid enormous tuple IR.",
        "comptime _FOLD_ROWS = StaticString(",
    ]
    encoded = "".join(f"{row >> 32:06X}{(row & 0xFFFFFFFF) >> 4:04X}{row & 15:X}" for row in rows)
    for start in range(0, len(encoded), 110):
        text.append('    "' + encoded[start:start + 110] + '"')
    text.extend([")", "", "comptime _FOLD_MEMBERS = StaticString("])
    encoded = "".join(f"{value:06X}" for value in members)
    for start in range(0, len(encoded), 108):
        text.append('    "' + encoded[start:start + 108] + '"')
    text.extend([
        ")", "", "",
        "def _fold_hex(data: StaticString, start: Int, length: Int) -> Int:",
        "    var value = 0",
        "    var bytes = data.as_bytes()",
        "    for index in range(start, start + length):",
        "        var digit = Int(bytes[index])",
        '        value = (value << 4) | (',
        '            digit - ord("0") if digit <= ord("9") else digit - ord("A") + 10',
        '        )',
        "    return value", "", "",
        "def _fold_key(index: Int) -> Int:",
        "    return _fold_hex(_FOLD_ROWS, index * 11, 6)", "", "",
        "def _fold_data(index: Int) -> UInt64:",
        "    return (UInt64(_fold_key(index)) << 32) | UInt64(",
        "        _fold_hex(_FOLD_ROWS, index * 11 + 6, 5)",
        "    )", "", "",
        "def _fold_member(index: Int) -> Int:",
        "    return _fold_hex(_FOLD_MEMBERS, index * 6, 6)", "", "",
        "def _fold_lower_bound(value: Int) -> Int:",
        "    var low = 0",
        f"    var high = {len(rows)}",
        "    while low < high:",
        "        var middle = (low + high) // 2",
        "        var key = _fold_key(middle)",
        "        if key < value:",
        "            low = middle + 1",
        "        else:",
        "            high = middle",
        "    return low", "", "",
        "def _fold_row(value: Int) -> Int:",
        "    var low = _fold_lower_bound(value)",
        f"    if low < {len(rows)} and _fold_key(low) == value:",
        "        return low",
        "    return -1", "",
    ])
    result = "\n".join(text)
    # ASCII rows and their members fit in tiny constant objects. Keeping
    # them separate avoids repeatedly importing the full Unicode constants
    # into the compile-time interpreter for large ASCII-heavy patterns.
    assert [row >> 32 for row in rows[:52]] == list(range(65, 91)) + list(range(97, 123))
    ascii_member_count = max(((row & 0xFFFFFFFF) >> 4) + (row & 15) for row in rows[:52])
    small = [f"comptime _FOLD_ASCII_MEMBER_COUNT = {ascii_member_count}"]
    for name, encoded, width in (
        ("ROWS", "".join(f"{row >> 32:06X}{(row & 0xFFFFFFFF) >> 4:04X}{row & 15:X}" for row in rows[:52]), 110),
        ("MEMBERS", "".join(f"{value:06X}" for value in members[:ascii_member_count]), 108),
    ):
        small += [f"comptime _FOLD_ASCII_{name} = StaticString("]
        small += ['    "' + encoded[i:i+width] + '"' for i in range(0, len(encoded), width)]
        small += [")", ""]
    result = result.replace("def _fold_hex", "\n".join(small) + "\n\ndef _fold_hex", 1)
    result = result.replace("    return _fold_hex(_FOLD_ROWS, index * 11, 6)",
        "    if index < 52:\n        return 65 + index if index < 26 else 97 + index - 26\n    return _fold_hex(_FOLD_ROWS, index * 11, 6)")
    result = result.replace("_fold_hex(_FOLD_ROWS, index * 11 + 6, 5)",
        "_fold_hex(\n            _FOLD_ASCII_ROWS if index < 52 else _FOLD_ROWS, index * 11 + 6, 5\n        )")
    result = result.replace("_fold_hex(_FOLD_MEMBERS, index * 6, 6)",
        "_fold_hex(\n        _FOLD_ASCII_MEMBERS if index\n        < _FOLD_ASCII_MEMBER_COUNT else _FOLD_MEMBERS,\n        index * 6,\n        6,\n    )")
    result = result.replace("    var low = 0\n", """    if value <= 65:
        return 0
    if value <= 90:
        return value - 65
    if value <= 97:
        return 26
    if value <= 122:
        return 26 + value - 97
    if value < 128:
        return 52
    var low = 52
""", 1)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    generated = generate()
    if args.check:
        if not TARGET.exists() or TARGET.read_text() != generated:
            parser.exit(1, "Unicode folding table is stale; regenerate it.\n")
    else:
        TARGET.write_text(generated)
