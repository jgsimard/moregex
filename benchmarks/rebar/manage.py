"""Build and run the local rebar suite with the project's Pixi environment."""

import csv
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
from datetime import datetime, timezone

SUITE = Path(__file__).resolve().parent
ROOT = SUITE.parent.parent
BUILD = ROOT / "build/rebar"
UPSTREAM = ROOT / "build/rebar-upstream"
REBAR_REV = "463d00f31887e84c38467805b9e3122c314b9521"
REBAR_URL = "https://github.com/BurntSushi/rebar.git"
REBAR = UPSTREAM / "target/release/rebar"
RUST = UPSTREAM / "engines/rust/regex/target/release/main"
NATIVE = BUILD / "moregex-runner"
PREPARED = BUILD / "suite"
# The upstream selectors distinguish Unicode releases. Keep their existing
# counts and add Moregex to the Unicode 16 expectations, like pinned Rust regex.
UNICODE_16_EXPECTATIONS = {
    "unicode/codepoints/letters-one": 1289,
    "unicode/codepoints/letters-alt": 1289,
    "wild/grapheme/codepoints": 1_109_104,
}


def unsupported():
    return tomllib.loads((SUITE / "unsupported.toml").read_text())["unsupported"]


def excluded_groups():
    return tomllib.loads((SUITE / "unsupported.toml").read_text()).get("excluded-groups", {})


def call(args, **kwargs):
    kwargs.setdefault("check", True)
    return subprocess.run([str(arg) for arg in args], cwd=ROOT, **kwargs)


def output(args):
    return call(args, capture_output=True, text=True).stdout.strip()


def cargo(manifest):
    env = os.environ.copy()
    # Keep downloaded tools and dependencies in the ignored build directory.
    env.setdefault("CARGO_HOME", str(BUILD / "cargo-home"))
    call(["cargo", "build", "--release", "--locked", "--manifest-path", manifest], env=env)


def require_upstream():
    if not UPSTREAM.is_dir() or output(["git", "-C", UPSTREAM, "rev-parse", "HEAD"]) != REBAR_REV:
        raise ValueError("run `pixi run -e dev bench-setup` to fetch the pinned rebar revision")


def build_rust():
    require_upstream()
    cargo(UPSTREAM / "engines/rust/regex/Cargo.toml")


def build_oracle(offline=True):
    env = os.environ.copy()
    env.setdefault("CARGO_HOME", str(BUILD / "cargo-home"))
    args = ["cargo", "build", "--release", "--locked", "--manifest-path", SUITE / "oracle/Cargo.toml", "--target-dir", BUILD / "oracle-target"]
    if offline:
        args.append("--offline")
    call(args, env=env)


def prepare_suite():
    """Verify upstream fidelity, then stage definitions and exact input bytes."""
    require_upstream()
    expected_groups = {name for name in output([
        "git", "-C", UPSTREAM, "ls-tree", "-r", "--name-only",
        f"{REBAR_REV}:benchmarks/definitions",
    ]).splitlines() if name.endswith(".toml")}
    omitted = {f"{name}.toml" for name in excluded_groups()}
    if not omitted <= expected_groups:
        raise ValueError("excluded groups reference a missing upstream group")
    expected_groups -= omitted
    actual_groups = {
        path.relative_to(SUITE / "definitions").as_posix()
        for path in (SUITE / "definitions").rglob("*.toml")
    }
    if actual_groups != expected_groups:
        raise ValueError("local groups differ from pinned upstream inventory")
    exclusions = {(item["name"], item["engine"]): item["reason"] for item in unsupported()}
    seen_exclusions = set()
    files = {}
    resources = set()
    if (PREPARED / "definitions").exists():
        shutil.rmtree(PREPARED / "definitions")
    for path in sorted((SUITE / "definitions").rglob("*.toml")):
        relative = path.relative_to(SUITE)
        source_path = "benchmarks/" + relative.as_posix()
        # Read the pinned Git object, so local changes in the checkout cannot
        # silently alter the reference benchmark definitions.
        original = call(["git", "-C", UPSTREAM, "show", f"{REBAR_REV}:{source_path}"],
                        capture_output=True).stdout
        reference = tomllib.loads(original.decode())
        projected = tomllib.loads(path.read_text())
        restored = tomllib.loads(path.read_text())
        if len(projected["bench"]) != len(reference["bench"]):
            raise ValueError(f"benchmark case count differs from upstream: {relative}")
        for bench, restored_bench, upstream_bench in zip(
                projected["bench"], restored["bench"], reference["bench"]):
            name = f"{relative.with_suffix('').relative_to('definitions').as_posix()}/{bench['name']}"
            engines = []
            for engine in ("moregex", "rust/regex"):
                if (name, engine) in exclusions:
                    seen_exclusions.add((name, engine))
                else:
                    engines.append(engine)
            if bench["engines"] != engines:
                raise ValueError(f"unexpected engine participation: {name}")
            restored_bench["engines"] = upstream_bench["engines"]
            if name in UNICODE_16_EXPECTATIONS:
                expected = {"engine": "^moregex$", "count": UNICODE_16_EXPECTATIONS[name]}
                if bench["count"][0] != expected:
                    raise ValueError(f"unexpected Unicode 16 expectation: {name}")
                if not any(item["count"] == expected["count"] and re.search(item["engine"], "rust/regex")
                           for item in upstream_bench["count"]):
                    raise ValueError(f"Unicode expectation differs from pinned Rust: {name}")
                restored_bench["count"] = restored_bench["count"][1:]
            for directory, spec in (("haystacks", upstream_bench["haystack"]),
                                    ("regexes", upstream_bench["regex"])):
                if isinstance(spec, dict) and "path" in spec:
                    resources.add(f"{directory}/{spec['path']}")
        if restored != reference:
            raise ValueError(f"benchmark definitions differ from pinned upstream: {relative}")
        destination = PREPARED / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(path.read_bytes())
        files[source_path] = hashlib.sha256(original).hexdigest()
    if seen_exclusions != set(exclusions):
        raise ValueError("unsupported manifest references a missing benchmark or engine")
    for relative in sorted(resources):
        source_path = f"benchmarks/{relative}"
        source = UPSTREAM / source_path
        expected = output(["git", "-C", UPSTREAM, "rev-parse", f"{REBAR_REV}:{source_path}"])
        if output(["git", "-C", UPSTREAM, "hash-object", source]) != expected:
            raise ValueError(f"resource differs from pinned upstream: {relative}")
        destination = PREPARED / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, destination)
        files[source_path] = hashlib.sha256(source.read_bytes()).hexdigest()
    # Engine working directories were authored relative to this source suite.
    # Resolve them before moving engines.toml into the generated suite.
    engine_lines = []
    for line in (SUITE / "engines.toml").read_text().splitlines():
        if line.startswith("cwd = "):
            cwd = tomllib.loads(line)["cwd"]
            line = "cwd = " + json.dumps(str((SUITE / cwd).resolve()))
        engine_lines.append(line)
    (PREPARED / "engines.toml").write_text("\n".join(engine_lines) + "\n")
    return files


def report_unsupported(names=None):
    for item in unsupported():
        if names is not None and item["name"] not in names:
            continue
        label = "Excluded" if item["reason"].startswith("Intentionally excluded:") else "Unsupported"
        print(f"{label}: {item['name']} / {item['engine']}: {item['reason']}", file=sys.stderr)


MODELS = {"count": 0, "count-spans": 1, "count-captures": 2, "grep": 3, "grep-captures": 4, "regex-redux": 5}


def klv_fields(raw):
    """Decode rebar's materialized input without reimplementing its transforms."""
    fields = {}
    offset = 0
    while offset < len(raw):
        key_end = raw.index(b":", offset)
        length_end = raw.index(b":", key_end + 1)
        length = int(raw[key_end + 1:length_end])
        start = length_end + 1
        end = start + length
        if length < 0 or end >= len(raw) or raw[end:end + 1] != b"\n":
            raise ValueError("invalid KLV framing")
        fields.setdefault(raw[offset:key_end].decode(), []).append(raw[start:end])
        offset = end + 1
    return fields


def precompile_moregex(source_digest, mojo_version):
    identity = hashlib.sha256((source_digest + mojo_version).encode()).hexdigest()[:20]
    directory = BUILD / "packages" / identity
    package = directory / "moregex.mojoc"
    if package.is_file():
        return package
    directory.mkdir(parents=True, exist_ok=True)
    print("Precompiling moregex library (shared by benchmark groups)", file=sys.stderr)
    started = time.perf_counter()
    # Keep the basename: it determines the Mojo package's import name.
    # Publish only a successful, complete package.
    with tempfile.TemporaryDirectory(dir=directory) as temporary:
        output_package = Path(temporary) / package.name
        call(["pixi", "run", "-e", "dev", "mojo", "precompile", "-Werror",
              ROOT / "moregex", "-o", output_package])
        output_package.replace(package)
    elapsed = time.perf_counter() - started
    (directory / "build.json").write_text(json.dumps({
        "source_sha256": source_digest, "mojo": mojo_version,
        "seconds": elapsed, "package_bytes": package.stat().st_size,
    }, indent=2) + "\n")
    print(f"Precompiled moregex library in {elapsed:.2f}s", file=sys.stderr)
    return package


def prepare_literal_data(pattern, library_digest, mojo_version):
    """Run the engine's literal builder at build time and embed its exact tables.

    This is a private build tool, not a runtime regex API. The final runner
    imports immutable constants and executes the usual Moregex trie kernel.
    """
    patterns = (pattern,) if isinstance(pattern, str) else tuple(pattern)
    helper = SUITE / "prepare_literals.mojo"
    identity = hashlib.sha256(library_digest.encode() + mojo_version.encode()
                              + helper.read_bytes() + (SUITE / "runner.mojo").read_bytes()).hexdigest()[:20]
    # Bump the format when changing the emitted module or metadata schema.
    key = hashlib.sha256(b"literal-data-v2\0" + identity.encode() + json.dumps(patterns, ensure_ascii=False).encode()).hexdigest()[:20]
    directory = BUILD / "literal-data"
    directory.mkdir(exist_ok=True)
    metadata = directory / f"{key}.json"
    module = directory / f"literal_data_{key}.mojo"
    if metadata.is_file():
        cached = json.loads(metadata.read_text())
        if not cached["literal"]:
            return None
        if module.is_file():
            return {**cached, "cache_hit": True}
    compiler = BUILD / "literal-tools" / identity
    if not compiler.is_file():
        package = precompile_moregex(library_digest, mojo_version)
        compiler.parent.mkdir(exist_ok=True)
        temporary = compiler.with_suffix(".tmp")
        call(["pixi", "run", "-e", "dev", "mojo", "build", "-O3", "-Werror",
              "-I", package.parent, "-I", SUITE, helper, "-o", temporary])
        temporary.replace(compiler)
    fields = [("model", "count"), *(("pattern", value) for value in patterns),
              ("haystack", ""), ("unicode", "false"), ("case-insensitive", "false")]
    request = b"".join(name.encode() + b":" + str(len(value.encode())).encode() + b":"
                       + value.encode() + b"\n" for name, value in fields)
    started = time.perf_counter()
    prepared = call([compiler], input=request, capture_output=True).stdout
    if not prepared:
        metadata.write_text(json.dumps({"literal": False}) + "\n")
        return None
    data = klv_fields(prepared)
    info = [int(value) for value in data["info"]]
    width = int(data["width"][0])
    minimum = min(width // 2, info[2])
    profile = [minimum, info[3], info[4]]
    if minimum < 8 or width > 64 or (info[4] - info[3] >= 128 and info[3] <= 32):
        profile = [0, 0, 255]
    # Mojo literal parsing handles these bytes directly; no large comptime
    # allocation loops or AST values are needed to reconstruct the tables.
    def literal(raw):
        return '"' + ''.join(chr(value) if 32 <= value < 127 and value not in (34, 92)
                             else f"\\x{value:02x}" for value in raw) + '"'
    maximum = int(data["maximum"][0])
    lines = ["from moregex._trie import _TrieProgram", "def program() -> _TrieProgram:",
             "    return _TrieProgram("]
    lines += [f"        StaticString({literal(data[name][0])})," for name in ("nodes", "edges", "dense")]
    lines += ['        StaticString(""),', f"        {maximum},", "    )"]
    temporary_module = module.with_suffix(".tmp")
    temporary_module.write_text("\n".join(lines) + "\n")
    temporary_module.replace(module)
    record = {"literal": True, "module": module.stem, "profile": profile,
              "choices": info[0], "seconds": time.perf_counter() - started,
              "table_bytes": sum(len(data[name][0]) for name in ("nodes", "edges", "dense"))}
    metadata.write_text(json.dumps(record, indent=2) + "\n")
    print(f"Prepared literal tables: {info[0]} choices in {record['seconds']:.2f}s", file=sys.stderr)
    return {**record, "cache_hit": False}


def build_moregex(names=None, *, pattern_cache=None):
    prepare_suite()
    BUILD.mkdir(parents=True, exist_ok=True)
    if pattern_cache is None:
        pattern_cache = {}
    patterns = set()
    group_patterns = {}
    group_names = {}
    for path in sorted((SUITE / "definitions").rglob("*.toml")):
        for bench in tomllib.loads(path.read_text())["bench"]:
            if "moregex" not in bench["engines"]:
                continue
            if bench["model"] not in MODELS:
                raise ValueError(f"unsupported moregex benchmark: {path}:{bench['name']}")
            name = f"{path.relative_to(SUITE / 'definitions').with_suffix('').as_posix()}/{bench['name']}"
            # prepare_suite verifies the same pinned inputs before every group.
            # Reuse rebar's materialization within this run, especially for the
            # large dictionaries, without reconstructing its transformations.
            if name not in pattern_cache:
                fields = klv_fields(tool("klv", "-d", PREPARED, name, capture_output=True).stdout)
                pattern_cache[name] = tuple(value.decode() for value in fields.get("pattern", []))
            pattern = pattern_cache[name]
            if not pattern and bench["model"] != "regex-redux":
                raise ValueError(f"benchmark has no patterns: {name}")
            insensitive = bench.get("case-insensitive", False)
            unicode_mode = bench.get("unicode", False)
            key = (pattern, insensitive, unicode_mode, bench["model"])
            patterns.add(key)
            group = name.rsplit("/", 1)[0]
            group_patterns.setdefault(group, set()).add(key)
            group_names.setdefault(group, set()).add(name)
    if not patterns:
        raise ValueError("no moregex patterns found")

    sources = sorted((ROOT / "moregex").glob("*.mojo"))
    digest = hashlib.sha256()
    for path in sources:
        digest.update(str(path.relative_to(ROOT)).encode())
        digest.update(path.read_bytes())
    library_digest = digest.hexdigest()
    runner = SUITE / "runner.mojo"
    digest.update(str(runner.relative_to(ROOT)).encode())
    digest.update(runner.read_bytes())
    source_digest = digest.hexdigest()
    digest.update((SUITE / "dispatch.py").read_bytes())
    digest.update(Path(__file__).read_bytes())
    digest.update(repr(sorted(patterns)).encode())
    mojo_version = output(["pixi", "run", "-e", "dev", "mojo", "--version"])
    package_version = tomllib.loads((ROOT / "pixi.toml").read_text())["package"]["version"]
    version = f"{package_version}+{digest.hexdigest()[:12]} ({mojo_version})"
    entries = {}
    builds = []
    selected_names = None if names is None else set(names)
    native_dir = BUILD / "native"
    native_dir.mkdir(exist_ok=True)
    (BUILD / "literal-data").mkdir(exist_ok=True)
    for group, variants in sorted(group_patterns.items()):
        variants = sorted(variants)
        literal_preparations = []
        lines = [
            '"""Generated by benchmarks/rebar/manage.py."""',
            "from moregex import Regex, RegexSet",
            "from runner import prepared_patterns, read_config, run, run_literal, run_regex_redux",
            "def main() raises:",
            "    var config = read_config()",
        ]
        for variant_index, (pattern, insensitive, unicode_mode, model) in enumerate(variants):
            literal = json.dumps(list(pattern), ensure_ascii=False)
            if len(pattern) > 32:
                packed = "".join(f"{len(value.encode())}:{value}" for value in pattern)
                literal = f"prepared_patterns({json.dumps(packed, ensure_ascii=False)})"
            prepared = (f"Regex({json.dumps(pattern[0], ensure_ascii=False)}, case_insensitive={insensitive}, unicode={unicode_mode})"
                        if len(pattern) == 1 else
                        f"RegexSet({literal}, case_insensitive={insensitive}, unicode={unicode_mode})")
            literal_data = None
            if (pattern and not insensitive and model in ("count", "count-spans")
                    and sum(len(value.encode()) for value in pattern) > 65536):
                literal_data = prepare_literal_data(pattern[0] if len(pattern) == 1 else pattern, library_digest, mojo_version)
            invocation = "run_regex_redux(config)" if model == "regex-redux" else f"run[{prepared}, {MODELS[model]}](config)"
            if literal_data:
                literal_preparations.append(literal_data)
                alias = f"literal_program_{variant_index}"
                lines.insert(3, f"from {literal_data['module']} import program as {alias}")
                profile = ", ".join(str(value) for value in literal_data["profile"])
                invocation = f"run_literal[{model == 'count-spans'}, {profile}]({alias}(), config)"
            lines.extend([
                f"    if config.model == {json.dumps(model)} and config.patterns == {literal} and config.case_insensitive == {insensitive} and config.unicode_mode == {unicode_mode}:",
                f"        {invocation}",
                "        return",
            ])
        lines.append('    raise Error("request does not match prepared group")')
        generated_source = "\n".join(lines) + "\n"
        # Python orchestration changes do not invalidate identical native code.
        identity = group + "\n" + generated_source
        group_hash = hashlib.sha256((source_digest + mojo_version + identity).encode()).hexdigest()[:20]
        native = native_dir / group_hash
        selected = selected_names is None or bool(group_names[group] & selected_names)
        cache_hit = native.is_file()
        build_record = native.with_suffix(".build.json")
        if selected and not cache_hit:
            package = precompile_moregex(library_digest, mojo_version)
            generated = native.with_suffix(".mojo")
            generated.write_text(generated_source)
            print(f"Building moregex: {group} ({len(group_names[group])} cases, one binary)", file=sys.stderr)
            temporary = native.with_suffix(".tmp")
            profile = native.with_suffix(".profile.json")
            command = ["pixi", "run", "-e", "dev", "mojo", "build", "-O3", "-Werror",
                       "-I", package.parent, "-I", SUITE, "-I", BUILD / "literal-data"]
            if os.environ.get("MOREGEX_BUILD_PROFILE") == "1":
                command += ["--mlir-timing", "--elaboration-stats", "--timing-json",
                            "--timing-file", profile]
            started = time.perf_counter()
            call([*command, generated, "-o", temporary])
            temporary.replace(native)
            elapsed = time.perf_counter() - started
            print(f"Built moregex: {group} in {elapsed:.2f}s", file=sys.stderr)
            build_record.write_text(json.dumps({
                "group": group, "binary": str(native.relative_to(BUILD)),
                "seconds": elapsed,
                "source_sha256": source_digest, "mojo": mojo_version,
                "binary_bytes": native.stat().st_size,
                "package": str(package.relative_to(BUILD)),
                "profile": str(profile.relative_to(BUILD)) if profile.is_file() else None,
                "literal_preparations": literal_preparations,
            }, indent=2) + "\n")
        if selected:
            record = json.loads(build_record.read_text()) if build_record.is_file() else {
                "group": group, "binary": str(native.relative_to(BUILD)), "seconds": None,
            }
            builds.append({**record, "cache_hit": cache_hit,
                           "literal_preparations": literal_preparations})
        for pattern, insensitive, unicode_mode, model in variants:
            key = (pattern, insensitive, unicode_mode, model)
            # A request shared by groups must route to an available binary,
            # including when only a later group has been built.
            if key not in entries or (
                    native.is_file() and not (BUILD / entries[key]["binary"]).is_file()):
                entries[key] = {"patterns": list(pattern), "case_insensitive": insensitive,
                                "unicode": unicode_mode, "model": model,
                                "binary": str(native.relative_to(BUILD))}
    manifest = BUILD / "native-manifest.json"
    temporary_manifest = manifest.with_suffix(".tmp")
    temporary_manifest.write_text(json.dumps({"version": version, "entries": list(entries.values()), "builds": builds}, ensure_ascii=False))
    temporary_manifest.replace(manifest)
    # The script passes input unchanged to the native timer. Use this exact
    # Python interpreter so no ambient Python dependencies are required.
    NATIVE.write_text(f"#!{sys.executable}\nimport runpy\nrunpy.run_path({str(SUITE / 'dispatch.py')!r}, run_name='__main__')\n")
    NATIVE.chmod(0o755)


def setup():
    BUILD.mkdir(parents=True, exist_ok=True)
    if not UPSTREAM.exists():
        call(["git", "init", UPSTREAM])
        call(["git", "-C", UPSTREAM, "remote", "add", "origin", REBAR_URL])
    head = subprocess.run(["git", "-C", str(UPSTREAM), "rev-parse", "--verify", "HEAD"],
                          capture_output=True, text=True, check=False)
    if head.returncode or head.stdout.strip() != REBAR_REV:
        call(["git", "-C", UPSTREAM, "fetch", "--depth", "1", "origin", REBAR_REV])
        call(["git", "-C", UPSTREAM, "checkout", "--detach", REBAR_REV])
    cargo(UPSTREAM / "Cargo.toml")
    build_rust()
    build_oracle(offline=False)
    build_moregex()


def tool(*args, **kwargs):
    require_upstream()
    return call([REBAR, *args], **kwargs)


def check():
    build_moregex()
    build_oracle()
    call(["pixi", "run", "-e", "dev", "mojo", "run", "-Werror", "-I", ROOT,
          "-I", SUITE, SUITE / "test_models.mojo"])
    call([sys.executable, "-m", "unittest", "discover", "-s", SUITE, "-p", "test_differential.py"])
    call([sys.executable, "-m", "unittest", "discover", "-s", SUITE, "-p", "test_feature_differential.py"])
    call([sys.executable, "-m", "unittest", "discover", "-s", SUITE, "-p", "test_runner.py"])
    call([sys.executable, "-m", "unittest", "discover", "-s", SUITE, "-p", "test_build.py"])
    call([sys.executable, "-m", "unittest", "discover", "-s", SUITE, "-p", "test_literal_preparation.py"])
    result = tool("measure", "-d", PREPARED, "--test", "--timeout", "300s",
                  capture_output=True, text=True, check=False)
    (BUILD / "verification.csv").write_text(result.stdout)
    (BUILD / "verification.log").write_text(result.stderr)
    print(result.stdout, end="")
    if result.stderr:
        print(result.stderr, file=sys.stderr, end="")
    rows = list(csv.reader(result.stdout.splitlines()))
    report_unsupported()
    failures = [row for row in rows if row[-1] != "OK"]
    if result.returncode or not rows or failures:
        raise ValueError(f"{len(failures)} of {len(rows)} engine/case checks failed; see build/rebar/verification.csv")


def measurement_groups(args):
    listing = tool("measure", "-d", PREPARED, *args, "--list", capture_output=True, text=True)
    return sorted({row[0].rsplit("/", 1)[0] for row in csv.reader(listing.stdout.splitlines())})


def group_arguments(args, groups, group):
    # Rebar combines multiple -f rules by order, rather than intersection.
    # Excluding the other groups last preserves the user's existing filters.
    others = [re.escape(other) for other in groups if other != group]
    return [*args, "-F", "^(?:" + "|".join(others) + ")/"] if others else list(args)


def measure(args):
    # Later command-line options override these quick comparison defaults.
    args = ["--max-time", "50ms", "--max-warmup-time", "20ms", "--timeout", "60s", *args]
    prepare_suite()
    groups = measurement_groups(args)
    if not groups:
        raise ValueError("no benchmarks matched the filters")
    results = BUILD / "results.csv"
    measurement_failed = False
    builds = []
    pattern_cache = {}
    with results.open("w") as stream:
        writer = None
        for index, group in enumerate(groups, 1):
            print(f"\n[{index}/{len(groups)}] {group}", flush=True)
            selected = tool("measure", "-d", PREPARED,
                            *group_arguments(args, groups, group), "--list",
                            capture_output=True, text=True)
            selected_names = {row[0] for row in csv.reader(selected.stdout.splitlines()) if row[2] == "moregex"}
            build_moregex(selected_names, pattern_cache=pattern_cache)
            builds.extend(json.loads((BUILD / "native-manifest.json").read_text())["builds"])
            group_results = BUILD / "groups" / f"{group}.csv"
            group_results.parent.mkdir(parents=True, exist_ok=True)
            with group_results.open("w") as group_stream:
                measurement = tool("measure", "-d", PREPARED,
                                   *group_arguments(args, groups, group),
                                   stdout=group_stream, check=False)
            measurement_failed |= measurement.returncode != 0
            with group_results.open() as group_stream:
                reader = csv.DictReader(group_stream)
                group_rows = list(reader)
                if not group_rows:
                    raise ValueError(f"no measurements for {group}: inspect {group_results}")
                if writer is None:
                    writer = csv.DictWriter(stream, fieldnames=reader.fieldnames)
                    writer.writeheader()
                writer.writerows(group_rows)
            stream.flush()
            tool("cmp", group_results)
            report_unsupported({row["name"] for row in group_rows})
            for row in group_rows:
                if row["err"]:
                    print(f"Failed: {row['name']} / {row['engine']}: {row['err']}", file=sys.stderr)
    with results.open() as stream:
        rows = list(csv.DictReader(stream))
    if not rows:
        raise ValueError(f"no measurements: inspect {results}")
    failures = [{"name": row["name"], "engine": row["engine"], "error": row["err"]}
                for row in rows if row["err"]]
    metadata = {
        "time_utc": datetime.now(timezone.utc).isoformat(),
        "platform": platform.platform(),
        "cpu": next((line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                     if line.startswith("model name")), platform.machine()),
        "moregex_revision": output(["git", "rev-parse", "HEAD"]),
        "working_tree": output(["git", "status", "--short"]),
        "moregex": output([NATIVE, "--version"]),
        "rust_regex": output([RUST, "--version"]),
        "rustc": output(["rustc", "--version"]),
        "rebar_revision": REBAR_REV,
        "upstream_files_sha256": prepare_suite(),
        "unsupported": unsupported(),
        "excluded_groups": excluded_groups(),
        "failures": failures,
        "suite_files_sha256": {
            str(path.relative_to(SUITE)): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(SUITE.rglob("*"))
            if path.is_file() and path.suffix in {".toml", ".mojo", ".py"}
        },
        "arguments": args,
        "groups": groups,
        "builds": builds,
    }
    (BUILD / "results.metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
    print(f"\nResults: {results.relative_to(ROOT)}", file=sys.stderr)
    if measurement_failed or failures:
        raise ValueError(f"{len(failures)} of {len(rows)} measurements failed; results and metadata were saved")


def main():
    command, *args = sys.argv[1:] or ["help"]
    if command == "setup":
        setup()
    elif command == "build-moregex":
        build_moregex()
    elif command == "build-rust":
        build_rust()
    elif command == "check":
        check()
    elif command == "run":
        measure(args)
    elif command == "compare":
        tool("cmp", *(args or [BUILD / "results.csv"]))
    elif command == "tool":
        tool(*args)
    else:
        raise ValueError("usage: manage.py {setup|build-moregex|build-rust|check|run|compare|tool} [rebar arguments]")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, subprocess.CalledProcessError, FileNotFoundError) as error:
        sys.exit(str(error))
