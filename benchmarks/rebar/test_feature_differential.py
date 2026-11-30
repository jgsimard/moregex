"""Check new Unicode properties, byte semantics, and captures against pinned Rust."""
import ast
from collections import defaultdict
import csv
import json
from pathlib import Path
import random
import re
import subprocess
import unittest

import manage


CASES = [
    ([r"\p{Greek}+", r"\p{Cyrillic}+"], True, False),
    ([r"[\w&&\p{Cyrillic}]+", r"\pL+"], True, False),
    ([r"(?x) (?P<word> a b ) (?<digit> [0-9] )?", r"(?-i:A+)"], False, True),
    ([r"(?i:[a-z--[k]])+", r"\p{Lu}+"], True, False),
    ([r"(?-u:[\x80-\xFF])+", r"\p{Any}"], True, False),
    ([r"\p{gcb=Extend}+", r"\p{Extended_Pictographic}"], True, False),
    ([r"[[:^space:]--a]+", r"\s+"], True, False),
    ([r"\xFF", r".", r""], False, False),
    ([r".", r"\p{Any}", r""], True, False),
    ([r"(?P<a>a+)(b)?", r"(c)(d)"], False, False),
]


class FeatureDifferentialTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        manage.build_oracle()
        cls.oracle = manage.BUILD / 'oracle-target/release/moregex-test-oracle'
        cls.native = manage.BUILD / 'feature-differential'
        lines = [
            'from std.sys import argv',
            'from moregex import RegexSet, find_bytes, find_captures_bytes',
                        'def nibble(byte: UInt8) -> Int:',
            '    var value = Int(byte)',
            '    return value - 48 if value <= 57 else value - 87',
            'def show[patterns: RegexSet](data: List[UInt8], captures: Bool) raises:',
            '    var start = 0',
            '    var last_end = -1',
            '    while start <= len(data):',
            '        if captures:',
            '            var next = find_captures_bytes[patterns](Span(data), start)',
            '            if not next: break',
            '            ref found = next.unsafe_value()',
            '            if found.start() == found.end() and found.end() == last_end:',
            '                start = found.end() + 1',
            '                continue',
            '            var row = String(found.pattern_id())',
            '            for group in range(found.group_count() + 1):',
            '                row += "," + String(found.start(group)) + "," + String(found.end(group))',
            '            print(row)',
            '            last_end = found.end()',
            '            start = found.end() if found.end() > found.start() else found.end() + 1',
            '        else:',
            '            var next = find_bytes[patterns](Span(data), start)',
            '            if not next: break',
            '            var found = next.unsafe_value()',
            '            if found.start() == found.end() and found.end() == last_end:',
            '                start = found.end() + 1',
            '                continue',
            '            print(String(found.pattern_id()) + "," + String(found.start()) + "," + String(found.end()))',
            '            last_end = found.end()',
            '            start = found.end() if found.end() > found.start() else found.end() + 1',
            'def main() raises:',
            '    var args = argv()',
            '    var selected = Int(args[1])',
            '    var raw = args[2]',
            '    var data = List[UInt8]()',
            '    for i in range(0, raw.byte_length(), 2):',
            '        data.append(UInt8(nibble(raw.as_bytes()[i]) * 16 + nibble(raw.as_bytes()[i + 1])))',
            '    var captures = args[3] == "true"',
        ]
        for index, (patterns, unicode, casei) in enumerate(CASES):
            lines += [f'    if selected == {index}:',
                      f'        show[RegexSet({json.dumps(patterns, ensure_ascii=False)}, unicode={unicode}, case_insensitive={casei})](data, captures)',
                      '        return']
        source = cls.native.with_suffix('.mojo')
        source.write_text('\n'.join(lines) + '\n')
        manage.call(['pixi', 'run', '-e', 'dev', 'mojo', 'build', '-O3', '-Werror', '-I', manage.ROOT, source, '-o', cls.native])

    def test_byte_spans_priority_and_capture_participation(self):
        rng = random.Random(30451)
        alphabet = ['a', 'b', 'c', 'd', 'A', 'B', '0', '1', ' ', '\n', 'δ', 'Б', 'K', '😀', '́', '猫']
        samples = ['', 'ab1 ABC aaa cd', 'δБδБ́😀猫', 'KKka\n', 'abc']
        samples += [''.join(rng.choice(alphabet) for _ in range(30)) for _ in range(8)]
        raw_samples = [sample.encode() for sample in samples]
        raw_samples += [b'\xffa\xc3\xa9\x80\xc3', b'\xc0\xaf\xed\xa0\x80', b'a\x00b\xffab1']
        for index, (patterns, unicode, casei) in enumerate(CASES):
            for raw in raw_samples:
                for captures in (False, True):
                    with self.subTest(patterns=patterns, raw=raw, captures=captures):
                        mode = 'bytes-captures' if captures else 'bytes'
                        expected = subprocess.check_output([self.oracle, mode, str(unicode).lower(), str(casei).lower(), raw.hex(), *patterns], text=True)
                        actual = subprocess.check_output([self.native, str(index), raw.hex(), str(captures).lower()], text=True)
                        self.assertEqual(actual, expected)

    def test_exact_named_unicode_property_sets(self):
        source = (manage.ROOT / 'moregex/_unicode_property_names.mojo').read_text()
        def value(name):
            body = re.search(rf'_NAMED_PROPERTY_{name} = StaticString\((.*?)\)', source, re.S)[1]
            return ast.literal_eval('(' + body + ')')
        ranges, index, aliases = value('RANGES'), value('INDEX'), value('ALIASES')
        ids = {name: int(number, 16) for name, number in (line.split(':') for line in aliases.splitlines() if line)}
        names = ['Greek', 'Cyrillic', 'Math', 'Lowercase', 'Uppercase', 'Lu', 'Ll', 'Lt', 'Lm', 'Lo', 'L', 'Z', 'Sm', 'Any', 'ASCII', 'Assigned', 'gc=Letter', 'gc:Letter', 'lEtTeR', 'scx=Grek', 'Extended_Pictographic']
        names += ['gcb=' + name for name in ('CR', 'LF', 'Control', 'Extend', 'L', 'LV', 'LVT', 'V', 'T', 'RI', 'Prepend', 'SpacingMark', 'ZWJ')]
        expected = defaultdict(list)
        for name, low, high in csv.reader(subprocess.check_output([self.oracle, 'property', *names], text=True).splitlines()):
            low, high = int(low), int(high)
            # HIR ranges may span the surrogate gap, although Rust char and
            # the UTF-8 matcher cannot represent surrogate scalar values.
            for a, b in ((0, 0xD7FF), (0xE000, 0x10FFFF)):
                if max(low, a) <= min(high, b):
                    expected[name].append((max(low, a), min(high, b)))
        for name in names:
            normalized = ''.join(c.lower() for c in name if c not in '_- \t\r\n\f\v').replace(':', '=')
            prop = ids[normalized]
            begin, end = int(index[prop * 12:prop * 12 + 6], 16), int(index[prop * 12 + 6:prop * 12 + 12], 16)
            actual = []
            for row in range(begin, end):
                low, high = int(ranges[row * 12:row * 12 + 6], 16), int(ranges[row * 12 + 6:row * 12 + 12], 16)
                for a, b in ((0, 0xD7FF), (0xE000, 0x10FFFF)):
                    if max(low, a) <= min(high, b): actual.append((max(low, a), min(high, b)))
            self.assertEqual(actual, expected[name], name)


if __name__ == '__main__':
    unittest.main()
