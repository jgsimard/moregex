#!/usr/bin/env python3
"""Build independent selected suites concurrently, cache them, then run tests.

Dependency discovery and selected-runner generation follow bajo's test runner.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import fcntl
from functools import lru_cache
import hashlib
import io
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
import tokenize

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


def local_module_sources(parts):
    """Resolve a module or its containing module for an imported declaration."""
    for end in range(len(parts), 0, -1):
        found = set()
        base = ROOT.joinpath(*parts[:end])
        package = base / "__init__.mojo"
        if package.is_file():
            found.add(package)
        for suffix in (".mojo", ".mojopkg", ".mojoc"):
            module = base.with_suffix(suffix)
            if module.is_file():
                found.add(module)
        if found:
            return found
    return set()


def import_items(tokens):
    item = []
    for word in [*tokens, ","]:
        if word == ",":
            if item:
                yield "".join(item[:item.index("as")] if "as" in item else item)
            item = []
        elif word not in ("(", ")"):
            item.append(word)


@lru_cache(maxsize=None)
def module_tokens(path, modified_ns, size):
    data = path.read_bytes()
    if path.suffix != ".mojo":
        return data, ()
    return data, tuple(tokenize.generate_tokens(io.StringIO(data.decode()).readline))


@lru_cache(maxsize=None)
def module_contents(path, modified_ns, size):
    data, tokens = module_tokens(path, modified_ns, size)
    if path.suffix != ".mojo":
        return data, []
    # Python's lexer understands the import syntax shared by Mojo, including
    # aliases, multiline imports, comments and strings containing import text.
    ignored = {tokenize.COMMENT, tokenize.STRING, tokenize.NL,
               tokenize.INDENT, tokenize.DEDENT, tokenize.ENDMARKER}
    words = [(token.type, token.string) for token in tokens
             if token.type not in ignored]
    imports = []
    index = 0
    while index < len(words):
        kind, word = words[index]
        if kind != tokenize.NAME or word not in ("from", "import"):
            index += 1
            continue
        end = index + 1
        while end < len(words) and words[end][0] != tokenize.NEWLINE and words[end][1] != ";":
            end += 1
        statement = [value for _, value in words[index + 1:end]]
        if word == "from" and "import" in statement:
            split = statement.index("import")
            module = "".join(statement[:split])
            imports.append(module)
            imports.extend(module + ("" if module.endswith(".") else ".") + item
                           for item in import_items(statement[split + 1:]) if item != "*")
        elif word == "import":
            imports.extend(import_items(statement))
        index = end + 1
    return data, imports


def source_dependencies(files):
    pending = list(files) + list(local_module_sources(("test", "runner")))
    seen = {}
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        info = path.stat()
        try:
            data, imports = module_contents(path, info.st_mtime_ns, info.st_size)
        except (tokenize.TokenError, IndentationError, UnicodeError):
            # Be conservative for any syntax the lexer cannot handle. A cache
            # hit must never hide a changed source dependency.
            return {p: p.read_bytes() for folder in ("moregex", "test")
                    for p in (ROOT / folder).rglob("*")
                    if p.is_file() and p.suffix in (".mojo", ".mojopkg", ".mojoc")}
        seen[path] = data
        package = path.parent.relative_to(ROOT).parts
        for module in imports:
            level = len(module) - len(module.lstrip("."))
            parts = tuple(filter(None, module[level:].split(".")))
            if level:
                parts = package[:len(package) - level + 1] + parts
            pending.extend(p for p in local_module_sources(parts) if p not in seen)
    return seen


def selected_tests(paths):
    files = set()
    for name in paths or [ROOT / "test"]:
        path = Path(name)
        if not path.is_absolute() and not path.exists() and (ROOT / "test" / path).exists():
            path = ROOT / "test" / path
        path = path.resolve()
        if not path.exists():
            raise ValueError(f"Test path does not exist: {name}")
        for file in [path] if path.is_file() else path.rglob("*.mojo"):
            if file.suffix != ".mojo" or not (file.name.startswith("test_") or file.parent == ROOT / "test/compile_fail"):
                continue
            if not file.is_relative_to(ROOT / "test"):
                raise ValueError(f"Test must be inside {ROOT / 'test'}: {file}")
            files.add(file)
    if not files:
        raise ValueError("No test files found")
    return sorted(files)


def selected_runner(files):
    registered = re.sub(r"\s+", "", (ROOT / "test/run_tests.mojo").read_text())
    lines = ["from test.runner import TestRunner", ""]
    calls = []
    for index, file in enumerate(files):
        relative = file.relative_to(ROOT).as_posix()
        alias = file.stem
        module = relative[:-5].replace("/", ".")
        call = f'tests.run_functions[{alias}.TEST_FUNCTIONS]("{relative}")'
        if (f"import{module}as{alias}" not in registered
                or f'module_selected["{alias}"]()' not in registered
                or call not in registered.replace(",)", ")")):
            raise ValueError(f"Test missing from test/run_tests.mojo: {relative}")
        lines.append(f"import {module} as selected_{index}")
        calls.append(f'    tests.run_functions[selected_{index}.TEST_FUNCTIONS]("{relative}")')
    lines += ["", "def main() raises:", "    var tests = TestRunner()", *calls, "    tests^.finish()"]
    return "\n".join(lines) + "\n"


def compiler_identity(compiler, flags):
    digest = hashlib.sha256()
    for value in [str(Path(compiler).resolve()), str(Path(compiler).stat().st_mtime_ns), *flags,
                  subprocess.check_output([compiler, "--version"], text=True),
                  subprocess.check_output([compiler, "build", *flags, "--print-effective-target"], text=True)]:
        digest.update(value.encode() + b"\0")
    for name in ["pixi.toml", "pixi.lock", "scripts/run_tests.sh", "scripts/run_tests.py", "scripts/run_bounded.py"]:
        digest.update(name.encode() + b"\0" + (ROOT / name).read_bytes())
    return digest.digest()


def suite_key(identity, source, files):
    digest = hashlib.sha256(identity + source.encode())
    for path, contents in sorted(source_dependencies(files).items()):
        digest.update(path.relative_to(ROOT).as_posix().encode() + b"\0")
        digest.update(hashlib.sha256(contents).digest())
    return digest.hexdigest()


def build_suite(compiler, flags, identity, cache, label, files, cold):
    source = selected_runner(files)
    key = suite_key(identity, source, files)
    directory = cache / label
    directory.mkdir(exist_ok=True)
    executable = directory / key
    if not cold and os.access(executable, os.X_OK):
        return label, executable, f"Using cached executable for {label} ({len(files)} modules).\n", True
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="build.", dir=directory) as temporary:
        temporary = Path(temporary)
        main = temporary / "selected.mojo"
        main.write_text(source)
        output = temporary / "tests"
        environment = os.environ.copy()
        if cold:
            environment["MODULAR_CACHE_DIR"] = str(temporary / "compiler-cache")
        selection = ["-D", "MOREGEX_TEST_FILTERED=1"]
        for file in files:
            selection += ["-D", f"MOREGEX_TEST_{file.stem}=1"]
        result = subprocess.run([compiler, "build", *flags, *selection, str(main), "-o", str(output)],
                                cwd=ROOT, env=environment, capture_output=True, text=True)
        log = f"Built {label} ({len(files)} modules) in {time.monotonic() - start:.2f}s.\n" + result.stdout + result.stderr
        if result.returncode:
            return label, executable, log, False
        output.replace(executable)
    return label, executable, log, True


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
    # Validate the complete selection before starting any compiler.
    for group_files in grouped.values():
        selected_runner(group_files)
    budget = positive_environment("MOREGEX_TEST_RSS_MB", min(8192, max(256, available_memory() // (4 * 1024 * 1024))))
    default_jobs = max(1, min(4, (os.cpu_count() or 2) // threads, budget // 2048))
    jobs = args.jobs if args.jobs is not None else positive_environment("MOREGEX_TEST_JOBS", default_jobs)
    if jobs < 1:
        raise ValueError("--jobs must be positive")
    jobs = max(1, min(jobs, len(grouped) or 1))
    identity = compiler_identity(compiler, flags)
    cache = Path(os.environ.get("MOREGEX_TEST_CACHE_DIR", ROOT / "build/tests"))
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
            futures = [pool.submit(build_suite, compiler, flags, identity, cache, label, group_files, args.cold)
                       for label, group_files in suites]
            for future in as_completed(futures):
                label, executable, log, success = future.result()
                print(log, end="", flush=True)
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
                status = subprocess.run([str(executable)], cwd=ROOT).returncode
                if status in (-2, -15, 130, 143):
                    return 128 - status if status < 0 else status
                failed |= status != 0
        print(f"Checked {len(runtime)} runtime modules and {len(negatives)} expected compile failures.", flush=True)
        return int(failed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-only", action="store_true")
    parser.add_argument("--cold", action="store_true")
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
