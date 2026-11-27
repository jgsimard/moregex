"""Compare fixed compile-time Mojo sets and Unicode tables with pinned Rust."""
import csv
import json
from pathlib import Path
import random
import re
import subprocess
import unittest

import manage

CASES = [
    (["abcd", "b", "ab", "abcd"], False, False),
    (["ab", "abcd"], False, False),
    (["", "a"], True, False),
    (["a*", "b"], False, False),
    (["a+?", "aa"], False, False),
    (["ab.*z", "b"], False, False),
    (["(?:ab|a)b", "b+"], False, False),
    (["(?i)ab+", "CD", r"\d+"], False, False),
    ([r"\b\w+\b", "😀"], True, False),
    ([r"\B"], True, False),
    ([r"\p{L}{2,4}", r"\d+"], True, False),
    ([r"(?s:a.*?z)", "A"], False, False),
    ([r"[\W]+", r"\w+"], True, False),
    (["Шерлок", "Σ"], True, True),
    ([r"\s+", r"\S+"], True, False),
]


class DifferentialTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.oracle = manage.BUILD / 'oracle-target/release/moregex-test-oracle'
        if not cls.oracle.is_file():
            raise RuntimeError('build the pinned Rust test oracle with bench-setup or bench-check')
        cls.native = manage.BUILD / 'differential'
        source = cls.native.with_suffix('.mojo')
        lines = [
            'from std.sys import argv',
            'from moregex import RegexSet, finditer',
            'def show[patterns: RegexSet](text: String):',
            '    for found in finditer[patterns](text):',
            '        print(String(found.pattern_id()) + "," + String(found.start()) + "," + String(found.end()))',
            'def main() raises:',
            '    var args = argv()',
            '    var selected = Int(args[1])',
        ]
        for index, (patterns, unicode, casei) in enumerate(CASES):
            lines += [f'    if selected == {index}:',
                      f'        show[RegexSet({json.dumps(patterns, ensure_ascii=False)}, unicode={unicode}, case_insensitive={casei})](args[2])',
                      '        return']
        source.write_text('\n'.join(lines) + '\n')
        manage.call(['pixi', 'run', '-e', 'dev', 'mojo', 'build', '-O3', '-Werror', '-I', manage.ROOT, source, '-o', cls.native])

    def test_pattern_ids_spans_priority_and_unicode(self):
        rng = random.Random(4819)
        alphabet = 'aAbBcCDz 09\n١猫😀́‌Σςш'
        samples = ['', 'abcd', 'abbbCD12', 'ab\nz', 'ab no z', 'á‿‌猫١ 😀', 'ШЕРЛОК ς', '\t\v\f\r\u0085\u00A0']
        samples += [''.join(rng.choice(alphabet) for _ in range(rng.randrange(1, 35))) for _ in range(10)]
        for index, (patterns, unicode, casei) in enumerate(CASES):
            for text in samples:
                with self.subTest(patterns=patterns, unicode=unicode, text=text):
                    expected = subprocess.check_output([self.oracle, str(unicode).lower(), str(casei).lower(), text, *patterns], text=True)
                    actual = subprocess.check_output([self.native, str(index), text], text=True)
                    self.assertEqual(actual, expected)

    def test_exact_unicode_tables(self):
        rows = csv.reader(subprocess.check_output([self.oracle, 'tables'], text=True).splitlines())
        expected = {name: [] for name in ('WORD', 'DIGIT', 'SPACE', 'LETTER')}
        for name, low, high in rows:
            expected[name].append((int(low), int(high)))
        source = (manage.ROOT / 'moregex/_unicode_properties.mojo').read_text()
        for name in expected:
            section = re.search(rf'_UNICODE_{name} = StaticString\((.*?)\)', source, re.S)[1]
            encoded = ''.join(re.findall(r'"([0-9A-F]+)"', section))
            actual = [(int(encoded[i:i+6], 16), int(encoded[i+6:i+12], 16)) for i in range(0, len(encoded), 12)]
            self.assertEqual(actual, expected[name], name)

        # Check every generated page against the pinned Rust properties too.
        def encoded_table(name):
            section = re.search(rf'_UNICODE_PROPERTY_{name} = StaticString\((.*?)\)', source, re.S)[1]
            return ''.join(re.findall(r'"([A-P]+)"', section))

        index = encoded_table('INDEX')
        pages = bytes(ord(value) - 65 for value in encoded_table('PAGES'))
        self.assertEqual(len(index), 0x110000 // 256 * 2)
        self.assertEqual(len(pages) % 256, 0)
        actual = bytearray()
        for offset in range(0, len(index), 2):
            page = ((ord(index[offset]) - 65) << 4) | (ord(index[offset + 1]) - 65)
            actual.extend(pages[page * 256:(page + 1) * 256])
        reference = bytearray(0x110000)
        for bit, name in enumerate(('LETTER', 'DIGIT', 'SPACE', 'WORD')):
            for low, high in expected[name]:
                for scalar in range(low, high + 1):
                    reference[scalar] |= 1 << bit
        self.assertEqual(actual, reference)
