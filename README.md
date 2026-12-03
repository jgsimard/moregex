# moregex

An experimental regex matcher for Mojo. Constant patterns are parsed and
specialized at compile time; matching uses byte views, SIMD kernels, and an
ordered Thompson/Pike NFA for patterns that require alternative reconsideration
or greedy/lazy giveback.

Inspired by Evan Ovadia's [compile-time regex experiment](https://verdagon.dev/blog/impossible-optimization).

## Install in another project

```toml
[workspace]
name = "my-library"
channels = ["https://conda.modular.com/max-nightly", "conda-forge"]
platforms = ["linux-64"]
preview = ["pixi-build"]

[dependencies]
moregex = { git = "https://github.com/jgsimard/moregex.git", branch = "main" }
```

Run `pixi install` then use.
## Usage

```mojo
from moregex import Regex, count, finditer, matches, search

def main() raises:
    comptime email = Regex("\\w+@\\w+\\.\\w+")
    print(matches[email]("user@example.com"))

    comptime pets = Regex("cat|dog")
    print(search[pets]("a cat naps"))
    print(count[pets]("cat dog cat"))

    comptime placeholder = Regex("\\{\\{(.*?)\\}\\}")
    var template = "<h1>{{ TITLE }}</h1>"
    for found in finditer[placeholder](template):
        print(found.start(), found.end(), found.group(template, 1))
```

`matches` requires a full-string match; `search` tests for a match anywhere.
`find` returns the next `RegexMatch`, and `finditer` collects leftmost,
non-overlapping matches. Offsets are byte positions; numbered capture
groups are sized to the pattern, with strings copied on demand by `group(text, index)`.
`count` counts matches; `count_spans` sums their byte lengths. The `_span`
variants accept borrowed `StringSpan` input (`count_span` counts matches).

Use `comptime regex = Regex("pattern")`; matching APIs take it as a compile-time
parameter. Invalid or unsupported patterns abort with an `invalid regex`
diagnostic, causing compilation to fail for `comptime` values.

For multiple patterns, prepare an ordered `RegexSet` at compile time:

```mojo
from moregex import RegexSet, finditer, count

def main():
    comptime tokens = RegexSet(["[a-z]+", "[0-9]+"])
    for found in finditer[tokens]("abc12"):
        print(found.pattern_id(), found.start(), found.end())
    print(count[tokens]("abc12"))  # 2
```

Set matches expose pattern IDs and byte spans. Earlier patterns win equal-start
ties; each pattern has its own inline-flag scope. Set overloads provide `search`,
`find`, `findall`/`finditer`, `count`, `count_spans`, and borrowed-input variants.
`count_captures` and `grep_captures` count participating groups across winning
patterns. `find_captures` / `find_captures_span` return a `PatternCaptures` value
with pattern ID, group count, numbered or named byte spans, and group extraction.
All patterns remain compile-time parameters.

## Syntax and limits

Supports literals, `.`, character classes (`\d`, `\w`, `\s` and complements),
bracket classes and ranges, alternation, capturing/noncapturing groups,
greedy/lazy `?`, `*`, `+`, and counted repetition. Assertions include `^`, `$`
(also before a final line feed), and `\b`/`\B`. Global and scoped
`i`, `s`, and `m` flags enable case folding, dotall, and multiline mode. `x`
ignores whitespace and comments; `u` enables Unicode semantics. Flags can be
scoped and disabled, for example `(?-u:[\x80-\xFF])`. Named groups use
`(?P<name>...)` or `(?<name>...)`; `RegexMatch` results accept names in `start`, `end`, `span`,
`group`, `group_span`, and `group_optional`.

Matching is byte-oriented by default. Exact UTF-8 literals work;
`unicode=True` makes dot and character classes consume complete Unicode scalars.
Case-insensitive Unicode patterns use Unicode 16.0.0 simple folding for literals
and classes, including ranges and negation. This does not expand `ß` into `ss`,
apply locale-specific Turkish folding, or normalize text. Captures retain the
original input and byte offsets. With `unicode=True`, `\w`, `\d`, `\s` and
word boundaries use Unicode semantics; byte mode uses ASCII semantics.
Unicode general categories, scripts, script extensions, binary properties, and
grapheme-break properties are supported, including `\pL`, `\p{Lu}`,
`\p{gc=Letter}`, `\p{Greek}`, `\p{scx=Grek}`, `\p{Math}`,
`\p{gcb=Extend}`, and `\p{Extended_Pictographic}`. Property names and aliases use
Unicode loose matching. Nested classes support union, intersection `&&`,
difference `--`, symmetric difference `~~`, and POSIX classes such as
`[[:alpha:]]`. Unicode scalar escapes include `\u{1F600}` and `\x{03B4}`.
ASCII `\s` also includes vertical tab and form feed; `\v` and `\f` escapes
are recognized both inside and outside brackets.

With `unicode=True`, `[\xC3]` denotes U+00C3, rather than a raw UTF-8 lead byte.
Use Unicode ranges such as `[À-Ö]`, or `unicode=False` for hand-encoded byte
patterns. Byte mode retains ASCII-only folding. Look-around, backreferences,
and runtime-compiled matching remain unsupported. Source alternations,
sequences, and capture counts are no longer capped at 64, 32, and 32 respectively.
Expanded programs have a checked 100 MiB budget. Large expressions use immutable
compile-time bytecode and reusable heap workspace during matching.
Eligible counting workloads use a bounded per-call DFA transition cache,
falling back to the bytecode matcher when the cache fills.
Eligible large alternatives share a literal scan and a candidate-start bitmap
(one bit per input byte); the original matcher verifies candidates in the full input.

For arbitrary bytes, use `count_bytes`, `count_spans_bytes`,
`count_captures_bytes`, `search_bytes`, `matches_bytes`, `find_bytes`,
`find_captures_bytes`, `findall_bytes` / `finditer_bytes`, `grep_bytes`, and
`grep_captures_bytes` with `Span(data)`. These APIs preserve invalid UTF-8;
Unicode atoms match valid scalars and byte atoms can match every byte. Results
retain byte offsets, and `group_bytes` copies captured bytes without decoding.
The implementation uses an owned byte-preserving buffer and the shared matcher.

```mojo
from moregex import Regex, count_bytes, find

def main() raises:
    var data: List[UInt8] = [0xFF, 0xC3, 0xA9]
    print(count_bytes[Regex(".")](Span(data)))                # 3 bytes
    print(count_bytes[Regex(".", unicode=True)](Span(data)))  # 1 scalar
    comptime named = Regex("(?P<word>[a-z]+)")
    var hit = find[named]("hello").unsafe_value()
    print(hit.group("hello", "word"))
```

## Development

The Pixi lockfile pins Mojo, Python 3.14, and the development dependency
[`stdext`](https://github.com/jgsimard/stdext). Run `pixi install -e dev` to create
the development environment. Run Python commands through Pixi so scripts,
tests, and benchmark runners use the same interpreter.

```bash
pixi run test                            # runtime suite and expected compile failures
pixi run test test/test_find.mojo         # select a module or directory
pixi run test --verbose                  # include individual passing tests
pixi run -e dev python -m unittest discover -s test -p 'test_*.py'
pixi run -e dev fmt                       # format source and tests
pixi run -e dev mojo run -I . benchmarks/bench_fallback.mojo
```

The test task uses stdext's discovery, `TestRunner`, build cache, and reporting.
The project wrapper splits selected modules into compilation groups and builds up
to four groups concurrently, with two compiler threads per group by default.
Successful executables are cached in `__mojocache__/tests`; unchanged reruns execute
the tests without rebuilding. Changes to imported source contents (including
stdext), the compiler, the lockfile or compiler flags invalidate the cache.
Expected compile failures are checked on every run. Use `pixi run test --cold`
to bypass both executable and compiler caches. Set `MOREGEX_TEST_THREADS` and
`MOREGEX_TEST_JOBS` (or `--jobs`) to positive integers to change compilation
parallelism. Only one test task can use the cache at a time.

A watchdog stops the compiler or tests if their combined process-tree resident
memory exceeds a quarter of available RAM, capped at 8 GiB; set
`MOREGEX_TEST_RSS_MB` to change this budget in MiB.
Memory is sampled every 50 ms, so this is a watchdog rather than an exact OS cap.
Each process also has an 8 GiB virtual address-space limit, configurable through
`MOREGEX_TEST_MEMORY_MB`. An existing lower shell limit is preserved.

Compare moregex with Rust regex using the [rebar benchmark suite](benchmarks/rebar/README.md):

```bash
pixi run -e dev bench-setup
pixi run -e dev bench-check
pixi run -e dev bench-test
pixi run -e dev bench
```

The suite includes all 52 original cases in rebar's 14 curated groups, using their
original patterns and datasets. Moregex runs all 38 matching cases. Rust also runs the original regex-compilation
benchmarks. Results, failures, and machine metadata are saved in `build/rebar/`.

New `test/test_*.mojo` modules are discovered automatically. Export
`comptime TEST_FUNCTIONS = __functions_in_module()` and define `test_*` functions
in each module. Negative compilation tests live in `test/compile_fail/` and must
produce an `invalid regex` diagnostic. Python runner regressions use the unittest
command above.

Unicode folding data and its license are vendored. Builds need no network or
Python for folding. Regenerate or verify the generated Mojo table offline:

```bash
pixi run -e dev unicode-casefold
pixi run -e dev unicode-casefold --check
pixi run -e dev unicode-properties
pixi run -e dev unicode-properties --check
```

Named Unicode property data is generated from checksum-pinned Unicode 16 UCD
sources. Matching and normal builds use the generated static module and need no
network access. Download missing regeneration sources and verify the generated
file with:

```bash
pixi run -e dev python scripts/generate_unicode_property_names.py --download --check
```
