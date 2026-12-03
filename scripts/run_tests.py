#!/usr/bin/env python3
"""Run stdext test suites with moregex's memory budgets and negative checks.

Reuse the installed stdext launcher's discovery, builds, cache and reporting.
Keep bounded compilation groups here because the flat Mojo suite is too large
for one compiler process.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import fcntl
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time

# stdext installs its Python launcher alongside its Mojo sources in Pixi.
sys.path.insert(0, str(Path(sys.prefix) / "lib/mojo"))
from stdext import _test_cli as test_cli

ROOT = Path(__file__).resolve().parents[1]
GROUPS = {
    "core": ("ast_foundations", "result_foundations", "literals", "public_api", "syntax"),
    "matching": ("capabilities", "email", "find"),
    "automata": ("ascii_dfa", "dfa", "nfa"),
    "scanners": ("capture_prefilter", "literal_filter", "delimited", "fallback"),
    "unicode": ("unicode", "unicode_runs", "finite_prefix"),
    "tables": ("trie_tables", "sets", "large"),
    "features": ("features", "simd_equivalence"),
}


def available_memory():
    try:
        data = Path("/proc/meminfo").read_text()
        return int(re.search(r"(?m)^MemAvailable:\s+(\d+)", data)[1]) * 1024
    except (OSError, TypeError):
        return os.sysconf("SC_AVPHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")


def positive_environment(name, default):
    value = os.environ.get(name, str(default))
    if not re.fullmatch(r"[1-9][0-9]*", value):
        raise ValueError(f"{name} must be a positive integer: {value}")
    return int(value)


def selected_tests(paths):
    # Negative fixtures intentionally lack the test_ prefix: they must fail
    # compilation and cannot be discovered as ordinary runtime tests.
    files = set()
    for name in paths or ["test"]:
        path = Path(name)
        if not path.is_absolute():
            path = ROOT / path
            if not path.exists():
                path = ROOT / "test" / name
        path = path.resolve()
        if not path.exists():
            raise ValueError(f"Test path does not exist: {name}")
        candidates = [path] if path.is_file() else path.rglob("*.mojo")
        negatives = {file.resolve() for file in candidates
                     if file.suffix == ".mojo" and file.parent == ROOT / "test/compile_fail"}
        files.update(negatives)
        try:
            discovered = test_cli.discover(ROOT, [str(path)])
        except ValueError as error:
            if not negatives or not str(error).startswith("No test_*.mojo or test_*.py files found"):
                raise
        else:
            # Python runner regressions are run separately with unittest.
            files.update(file for file in discovered if file.suffix == ".mojo")
    if not files:
        raise ValueError("No Mojo test files found")
    if any(not file.is_relative_to(ROOT / "test") for file in files):
        raise ValueError(f"Tests must be inside {ROOT / 'test'}")
    return sorted(files)


def check_compile_failure(compiler, flags, file, cache):
    with tempfile.TemporaryDirectory(prefix="negative.", dir=cache) as temporary:
        result = subprocess.run([compiler, "build", *flags, str(file), "-o", str(Path(temporary) / "test")],
                                cwd=ROOT, capture_output=True, text=True)
    diagnostic = result.stdout + result.stderr
    if result.returncode != 0 and "invalid regex" in diagnostic:
        return True
    print(f"FAIL: {file.relative_to(ROOT)} produced the wrong diagnostic\n{diagnostic}", file=sys.stderr)
    return False


def run_tests(args):
    compiler = shutil.which("mojo")
    if compiler is None:
        raise ValueError("Mojo compiler not found; run through pixi")
    threads = positive_environment("MOREGEX_TEST_THREADS", 2)
    memory_mb = positive_environment("MOREGEX_TEST_MEMORY_MB", 8192)
    inherited = resource.getrlimit(resource.RLIMIT_AS)
    limit = memory_mb * 1024 * 1024
    if inherited[0] != resource.RLIM_INFINITY:
        limit = min(limit, inherited[0])
    resource.setrlimit(resource.RLIMIT_AS, (limit, inherited[1]))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    flags = ["-O3", "-j", str(threads), "-Werror", "-I", str(ROOT)]
    files = selected_tests(args.paths)
    negatives = [file for file in files if file.parent == ROOT / "test/compile_fail"]
    runtime = [file for file in files if file not in negatives]
    grouped = {}
    for file in runtime:
        group = next((name for name, members in GROUPS.items() if file.stem.removeprefix("test_") in members), "other")
        grouped.setdefault(group, []).append(file)
    budget = positive_environment("MOREGEX_TEST_RSS_MB", min(8192, max(256, available_memory() // (4 * 1024 * 1024))))
    default_jobs = max(1, min(4, (os.cpu_count() or 2) // threads, budget // 2048))
    jobs = args.jobs if args.jobs is not None else positive_environment("MOREGEX_TEST_JOBS", default_jobs)
    if jobs < 1:
        raise ValueError("--jobs must be positive")
    jobs = max(1, min(jobs, len(grouped) or 1))
    identity = test_cli.compiler_fingerprint(compiler, flags, ROOT)
    cache = ROOT / "__mojocache__/tests"
    cache.mkdir(parents=True, exist_ok=True)
    with (cache / "lock").open("w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise ValueError(f"Another test run is already using {cache}") from None
        start = time.monotonic()
        if args.cold:
            print("Cold build: bypassing executable and compiler caches.", flush=True)
        print(f"Building {len(grouped)} suites with {jobs} compilers, {threads} threads each (O3).", flush=True)
        built = []
        failed = False
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            suites = sorted(grouped.items(), key=lambda item: -sum(file.stat().st_size for file in item[1]))
            futures = [pool.submit(test_cli.build_suite, compiler, flags, identity, ROOT,
                                   [ROOT, Path(test_cli.__file__).resolve().parent.parent],
                                   label, group_files, args.cold)
                       for label, group_files in suites]
            for future in as_completed(futures):
                label, executable, log, success = future.result()
                if args.verbose or not success:
                    print(log, end="", flush=True)
                else:
                    print(log.splitlines()[0], flush=True)
                if success:
                    built.append((label, executable))
                else:
                    failed = True
        for file in negatives:
            print(f"Checking expected compile failure: {file.relative_to(ROOT)}", flush=True)
            failed |= not check_compile_failure(compiler, flags, file, cache)
        print(f"Test builds: {time.monotonic() - start:.2f}s.", flush=True)
        if not args.build_only:
            for label, executable in sorted(built):
                print(f"Running suite: {label}", flush=True)
                status = test_cli.run_mojo_tests(executable, ROOT, verbose=args.verbose)
                if status in (-2, -15, 130, 143):
                    return 128 - status if status < 0 else status
                failed |= status != 0
        print(f"Checked {len(runtime)} runtime modules and {len(negatives)} expected compile failures.", flush=True)
        return int(failed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-only", action="store_true")
    parser.add_argument("--cold", action="store_true")
    parser.add_argument("--verbose", action="store_true",
                        help="show individual passing tests and full compiler output")
    parser.add_argument("--jobs", type=int)
    parser.add_argument("paths", nargs="*")
    args = parser.parse_args()
    try:
        return run_tests(args)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
