"""Exercise the native protocol boundary and iteration limits, outside timing."""

from pathlib import Path
import subprocess
import unittest

import manage

RUNNER = Path(__file__).resolve().parents[2] / "build/rebar/moregex-runner"


def klv(**overrides):
    fields = {
        "name": "test:input\nwith framing",
        "model": "count",
        "pattern": "Sherlock Holmes",
        "haystack": "Sherlock Holmes\nsherlock holmes:SHERLOCK HOLMES",
        "unicode": "false",
        "case-insensitive": "false",
        "max-iters": "3",
        "max-warmup-iters": "2",
        "max-time": "1000000000",
        "max-warmup-time": "1000000000",
    }
    fields.update({key.replace("_", "-"): value for key, value in overrides.items()})
    return b"".join(key.encode() + b":" + str(len(value.encode())).encode() + b":"
                    + value.encode() + b"\n" for key, value in fields.items())


class RunnerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # A filtered benchmark run may not have built these protocol fixtures.
        manage.build_moregex({"curated/01-literal/sherlock-en"})

    def invoke(self, data):
        return subprocess.run([RUNNER], input=data, capture_output=True, check=False)

    def samples(self, **kwargs):
        result = self.invoke(klv(**kwargs))
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        return [tuple(map(int, line.split(b","))) for line in result.stdout.splitlines()]

    def test_case_folding_and_iteration_limit(self):
        for casei, expected in [("false", 1), ("true", 3)]:
            with self.subTest(casei=casei):
                samples = self.samples(case_insensitive=casei)
                self.assertEqual(len(samples), 3)  # Warmup must not emit samples.
                self.assertTrue(all(duration >= 0 and count == expected
                                    for duration, count in samples))

    def test_time_limit_and_zero_iterations(self):
        self.assertEqual(len(self.samples(max_time="0")), 1)
        self.assertEqual(self.samples(max_iters="0"), [])

    def test_empty_input(self):
        self.assertTrue(all(count == 0 for _, count in self.samples(haystack="")))

    def test_utf8_framing_and_literal_matching(self):
        cases = [
            ("Sherlock Holmes", "é:Sherlock Holmes\n猫 Sherlock Holmes", "false"),
            ("Шерлок Холмс", "Шерлок Холмс:шерлок холмс\nШерлок Холмс", "true"),
            ("夏洛克·福尔摩斯", "猫:夏洛克·福尔摩斯\n夏洛克·福尔摩斯", "true"),
        ]
        for pattern, haystack, unicode_mode in cases:
            with self.subTest(pattern=pattern):
                samples = self.samples(pattern=pattern, haystack=haystack, unicode=unicode_mode)
                self.assertEqual(len(samples), 3)
                self.assertTrue(all(count == 2 for _, count in samples))

    def test_unicode_case_folding(self):
        samples = self.samples(pattern="Шерлок Холмс", unicode="true", case_insensitive="true",
                               haystack="Шерлок Холмс:шерлок холмс\nШЕРЛОК ХОЛМС;шЕРЛОК хОЛМС")
        self.assertEqual(len(samples), 3)
        self.assertTrue(all(count == 4 for _, count in samples))

    def test_reject_unsupported_and_malformed_requests(self):
        invalid = [
            klv(model="compile"), klv(unicode="true"), klv(pattern="other"),
            klv(case_insensitive="yes"), klv(max_iters="-1"),
            klv()[:-1], b"haystack:999:truncated\n", klv() + b"pattern:1:x\n",
        ]
        for data in invalid:
            with self.subTest(data=data[:60]):
                result = self.invoke(data)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, b"")


class UpstreamSuiteTests(unittest.TestCase):
    def test_group_filters_preserve_selected_names_models_and_engines(self):
        args = ["-f", "^curated/01-literal/", "-f", "^curated/02-literal-alternate/",
                "-F", "casei", "-e", "^rust/regex$", "-m", "^count$"]
        groups = manage.measurement_groups(args)
        self.assertEqual(groups, ["curated/01-literal", "curated/02-literal-alternate"])
        expected = {f"{group}/sherlock-{language}" for group in groups
                    for language in ("en", "ru", "zh")}
        selected = set()
        for group in groups:
            listing = manage.tool("measure", "-d", manage.PREPARED,
                                  *manage.group_arguments(args, groups, group), "--list",
                                  capture_output=True, text=True)
            rows = list(manage.csv.reader(listing.stdout.splitlines()))
            names = {row[0] for row in rows}
            self.assertEqual(names, {name for name in expected if name.startswith(group + "/")})
            self.assertTrue(all(row[1] == "count" and row[2] == "rust/regex" for row in rows))
            self.assertFalse(selected & names)
            selected.update(names)
        self.assertEqual(selected, expected)

    def test_exact_upstream_klv_inputs_for_all_curated_cases(self):
        # Compare rebar's materialized execution inputs, including UTF-8 bytes
        # and flags, rather than reconstructing its TOML semantics.
        paths = sorted((manage.SUITE / "definitions/curated").glob("*.toml"))
        self.assertEqual(len(paths), 14)
        names = [f"curated/{path.stem}/{bench['name']}" for path in paths
                 for bench in manage.tomllib.loads(path.read_text())["bench"]]
        self.assertEqual(len(names), 52)
        for name in names:
            with self.subTest(name=name):
                original = manage.tool("klv", "-d", manage.UPSTREAM / "benchmarks", name,
                                       capture_output=True).stdout
                projected = manage.tool("klv", "-d", manage.PREPARED, name,
                                        capture_output=True).stdout
                self.assertEqual(projected, original)


if __name__ == "__main__":
    unittest.main()
