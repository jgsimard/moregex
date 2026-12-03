"""Regression checks for the shell runner's compilation scheduling."""

import fcntl
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class RunnerTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        temporary = Path(self.directory.name)
        self.root = temporary / "repo"
        for directory in ("moregex", "test"):
            for original in (ROOT / directory).rglob("*.mojo"):
                target = self.root / original.relative_to(ROOT)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(original, target)
        (self.root / "scripts").mkdir()
        for name in ("run_tests.sh", "run_tests.py", "run_bounded.py"):
            shutil.copyfile(ROOT / "scripts" / name, self.root / "scripts" / name)
        for name in ("pixi.lock", "pixi.toml"):
            shutil.copyfile(ROOT / name, self.root / name)
        self.log = temporary / "calls.jsonl"
        self.cache = self.root / "__mojocache__/tests"
        mojo = temporary / "mojo"
        mojo.write_text(
            "#!/usr/bin/env python3\n"
            "import json, os, pathlib, resource, sys\n"
            "if sys.argv[1] == '--version':\n"
            "    print(os.environ.get('RUNNER_TEST_VERSION', 'fake mojo 1'))\n"
            "    sys.exit(0)\n"
            "if '--print-effective-target' in sys.argv:\n"
            "    print('native')\n"
            "    sys.exit(0)\n"
            "with open(os.environ['RUNNER_TEST_LOG'], 'a') as log:\n"
            "    log.write(json.dumps({'args': sys.argv[1:], "
            "'source': next((pathlib.Path(arg).read_text() for arg in sys.argv "
            "if arg.endswith('/selected.mojo')), ''), "
            "'memory': resource.getrlimit(resource.RLIMIT_AS)[0]}) + '\\n')\n"
            "if any('/compile_fail/' in arg for arg in sys.argv):\n"
            "    print(os.environ.get('RUNNER_TEST_DIAGNOSTIC', 'invalid regex'))\n"
            "    sys.exit(1)\n"
            "if os.environ.get('RUNNER_TEST_BUILD_FAIL'):\n"
            "    sys.exit(1)\n"
            "binary = pathlib.Path(sys.argv[sys.argv.index('-o') + 1])\n"
            "binary.write_text('#!' + sys.executable + '\\n' "
            "+ \"import os, sys\\nprint(os.environ.get('RUNNER_TEST_OUTPUT', 'runtime executed'))\\nsys.exit(int(os.environ.get('RUNNER_TEST_FAIL', '0')))\\n\")\n"
            "binary.chmod(0o755)\n"
        )
        mojo.chmod(0o755)
        self.environment = os.environ.copy()
        for name in ("THREADS", "MEMORY_MB", "RSS_MB", "JOBS"):
            self.environment.pop("MOREGEX_TEST_" + name, None)
        self.environment.update(
            PATH=str(temporary) + os.pathsep + self.environment["PATH"],
            RUNNER_TEST_LOG=str(self.log),
            MOREGEX_TEST_JOBS="1",
        )

    def is_runtime_build(self, call):
        return any(arg.endswith("/selected.mojo") for arg in call)

    def run_runner(self, *paths, memory_limit=None, **environment):
        def apply_memory_limit():
            resource.setrlimit(resource.RLIMIT_AS, (memory_limit, memory_limit))

        before_exec = apply_memory_limit if memory_limit is not None else None
        result = subprocess.run(
            ["bash", str(self.root / "scripts/run_tests.sh"), *paths],
            cwd=self.root,
            env=self.environment | environment,
            capture_output=True,
            text=True,
            preexec_fn=before_exec,
        )
        calls = []
        self.sources = []
        if self.log.exists():
            self.sources = [
                json.loads(line)["source"]
                for line in self.log.read_text().splitlines()
                if json.loads(line)["source"]
            ]
            calls = [
                json.loads(line)["args"]
                for line in self.log.read_text().splitlines()
            ]
        return result, calls

    def test_full_suite_builds_independent_selected_suites(self):
        result, calls = self.run_runner()
        self.assertEqual(result.returncode, 0, result.stderr)
        runtime = [call for call in calls if self.is_runtime_build(call)]
        expected = {path.stem for path in (ROOT / "test").glob("test_*.mojo")}
        self.assertEqual(len(runtime), 7)
        selected = []
        for call, source in zip(runtime, self.sources):
            self.assertEqual(call[call.index("-j") + 1], "2")
            modules = [
                line.split()[1].removeprefix("test.")
                for line in source.splitlines() if line.startswith("import test.")
            ]
            self.assertGreater(len(modules), 0)
            self.assertLessEqual(len(modules), 5)
            self.assertIn("from stdext.testing import TestRunner", source)
            selected.extend(modules)
        self.assertEqual(len(selected), len(expected))
        self.assertEqual(set(selected), expected)
        negative = [call for call in calls if not self.is_runtime_build(call)]
        self.assertEqual(
            len(negative),
            len(list((ROOT / "test/compile_fail").glob("*.mojo"))),
        )
        for call in negative:
            self.assertEqual(call[call.index("-j") + 1], "2")

    def test_selection_deduplicates_and_honors_threads(self):
        result, calls = self.run_runner(
            "test/test_find.mojo",
            "test/test_find.mojo",
            MOREGEX_TEST_THREADS="2",
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(len(calls), 1)
        self.assertIn("import test.test_find as ", self.sources[0])
        self.assertEqual(calls[0][calls[0].index("-j") + 1], "2")

    def test_new_module_is_discovered_without_registration(self):
        source = self.root / "test/test_new.mojo"
        source.write_text(
            "comptime TEST_FUNCTIONS = __functions_in_module()\n"
            "def test_new() raises:\n    pass\n"
        )
        result, calls = self.run_runner("test/test_new.mojo")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(len(calls), 1)
        self.assertIn("from stdext.testing import TestRunner", self.sources[0])
        self.assertIn("import test.test_new as ", self.sources[0])
        self.assertNotIn("import test.test_find as ", self.sources[0])

    def test_runtime_failure_does_not_skip_negative_checks(self):
        result, calls = self.run_runner(
            "test/test_find.mojo",
            "test/test_literals.mojo",
            "test/compile_fail",
            RUNNER_TEST_FAIL="1",
        )
        self.assertEqual(result.returncode, 1)
        runtime = [call for call in calls if self.is_runtime_build(call)]
        self.assertEqual(len(runtime), 2)
        selected = "\n".join(self.sources)
        self.assertIn("import test.test_find as ", selected)
        self.assertIn("import test.test_literals as ", selected)
        self.assertEqual(len([call for call in calls if not self.is_runtime_build(call)]), 2)

    def test_runtime_interruption_preserves_status(self):
        for status in (130, 143):
            with self.subTest(status=status):
                self.log.unlink(missing_ok=True)
                shutil.rmtree(self.cache, ignore_errors=True)
                result, calls = self.run_runner(
                    "test/test_find.mojo",
                    RUNNER_TEST_FAIL=str(status),
                )
                self.assertEqual(result.returncode, status)
                self.assertEqual(len(calls), 1)

    def test_default_memory_limit_is_applied_to_every_compilation(self):
        result, _ = self.run_runner()
        self.assertEqual(result.returncode, 0, result.stderr)
        inherited = resource.getrlimit(resource.RLIMIT_AS)[0]
        expected = 8192 * 1024 * 1024
        if inherited != resource.RLIM_INFINITY:
            expected = min(expected, inherited)
        for line in self.log.read_text().splitlines():
            self.assertEqual(json.loads(line)["memory"], expected)

    def test_wrong_negative_diagnostic_fails(self):
        result, _ = self.run_runner(
            "test/compile_fail",
            RUNNER_TEST_DIAGNOSTIC="compiler ran out of memory",
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn("wrong diagnostic", result.stderr)

    def test_invalid_thread_count_does_not_launch_compiler(self):
        result, calls = self.run_runner(MOREGEX_TEST_THREADS="0")
        self.assertEqual(result.returncode, 1)
        self.assertEqual(calls, [])
        self.assertIn("positive integer", result.stderr)

    def test_memory_limit_is_applied(self):
        result, _ = self.run_runner(
            "test/test_find.mojo", MOREGEX_TEST_MEMORY_MB="512"
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        limit = json.loads(self.log.read_text())["memory"]
        inherited = resource.getrlimit(resource.RLIMIT_AS)[0]
        expected = 512 * 1024 * 1024
        if inherited != resource.RLIM_INFINITY:
            expected = min(expected, inherited)
        self.assertEqual(limit, expected)

    def test_invalid_memory_limit_does_not_launch_compiler(self):
        result, calls = self.run_runner(MOREGEX_TEST_MEMORY_MB="unlimited")
        self.assertEqual(result.returncode, 1)
        self.assertEqual(calls, [])
        self.assertIn("MOREGEX_TEST_MEMORY_MB", result.stderr)

    def test_lower_inherited_memory_limit_is_preserved(self):
        limit = 256 * 1024 * 1024
        result, _ = self.run_runner("test/test_find.mojo", memory_limit=limit)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(self.log.read_text())["memory"], limit)

    def test_cache_hit_runs_tests_without_recompiling(self):
        first, calls = self.run_runner("test/test_find.mojo")
        self.assertEqual(first.returncode, 0, first.stderr)
        self.assertEqual(len(calls), 1)
        self.log.unlink()
        second, calls = self.run_runner("test/test_find.mojo")
        self.assertEqual(second.returncode, 0, second.stderr)
        self.assertEqual(calls, [])
        self.assertIn("runtime executed", second.stdout)
        self.assertIn("Reusing matching", second.stdout)
        self.assertEqual(list(self.cache.rglob("build.*")), [])

    def test_source_contents_invalidate_cache(self):
        result, _ = self.run_runner("test/test_find.mojo")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.log.unlink()
        source = self.root / "moregex/regex.mojo"
        original_stat = source.stat()
        source.write_text(source.read_text() + "\n# changed\n")
        os.utime(source, ns=(original_stat.st_atime_ns, original_stat.st_mtime_ns))
        result, calls = self.run_runner("test/test_find.mojo")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(len(calls), 1)

    def test_compiler_version_and_flags_invalidate_cache(self):
        for environment in ({}, {"RUNNER_TEST_VERSION": "fake mojo 2"},
                            {"MOREGEX_TEST_THREADS": "1"}):
            self.log.unlink(missing_ok=True)
            result, calls = self.run_runner("test/test_find.mojo", **environment)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(len(calls), 1)

    def test_failed_build_does_not_publish_cache(self):
        result, _ = self.run_runner("test/test_find.mojo", RUNNER_TEST_BUILD_FAIL="1")
        self.assertEqual(result.returncode, 1)
        self.assertEqual([p.name for p in self.cache.rglob("*") if p.is_file()], ["lock"])
        self.log.unlink()
        result, calls = self.run_runner("test/test_find.mojo")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(len(calls), 1)

    def test_concurrent_run_does_not_launch_compiler(self):
        self.cache.mkdir(parents=True)
        with (self.cache / "lock").open("w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            result, calls = self.run_runner("test/test_find.mojo")
        self.assertEqual(result.returncode, 1)
        self.assertEqual(calls, [])
        self.assertIn("Another test run", result.stderr)

    def test_invalid_resident_limit_does_not_launch_compiler(self):
        result, calls = self.run_runner(MOREGEX_TEST_RSS_MB="unlimited")
        self.assertEqual(result.returncode, 1)
        self.assertEqual(calls, [])

    def test_default_output_hides_passing_details(self):
        output = (
            "Running: test/test_find.mojo\n"
            "Running 1 tests for test/test_find.mojo\n"
            "    pass [ 0.001 ] test_example\n"
            "test diagnostic output\n"
            "--------\n"
            "Summary [ 0.001 ] 1 tests run: 1 passed , 0 failed , 0 skipped\n"
            "Ran 1 test modules; 0 failed."
        )
        result, _ = self.run_runner("test/test_find.mojo", RUNNER_TEST_OUTPUT=output)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Running: test/test_find.mojo", result.stdout)
        self.assertIn("test diagnostic output", result.stdout)
        self.assertIn("Ran 1 test modules; 0 failed.", result.stdout)
        self.assertNotIn("pass [", result.stdout)
        self.assertNotIn("Summary [", result.stdout)

    def test_verbose_output_keeps_passing_details(self):
        output = (
            "Running: test/test_find.mojo\n"
            "    pass [ 0.001 ] test_example\n"
            "Summary [ 0.001 ] 1 tests run: 1 passed , 0 failed , 0 skipped"
        )
        result, _ = self.run_runner("--verbose", "test/test_find.mojo", RUNNER_TEST_OUTPUT=output)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(output, result.stdout)

    def test_default_output_preserves_failed_and_incomplete_logs(self):
        for summary in (
            "Summary [ 0.001 ] 2 tests run: 1 passed , 1 failed , 0 skipped",
            "",
        ):
            with self.subTest(summary=summary):
                output = (
                    "Running: test/test_find.mojo\n"
                    "    pass [ 0.001 ] test_example\n"
                    "FAIL: expected 1, got 2\n" + summary
                )
                result, _ = self.run_runner(
                    "test/test_find.mojo", RUNNER_TEST_OUTPUT=output,
                    RUNNER_TEST_FAIL="1",
                )
                self.assertEqual(result.returncode, 1)
                self.assertIn(output, result.stdout)


if __name__ == "__main__":
    unittest.main()
