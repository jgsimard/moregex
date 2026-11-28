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
Sets do not expose captures. All patterns remain compile-time parameters.

## Syntax and limits

Supports literals, `.`, character classes (`\d`, `\w`, `\s` and complements),
bracket classes and ranges, alternation, capturing/noncapturing groups,
greedy/lazy `?`, `*`, `+`, and counted repetition. Assertions include `^`, `$`
(also before a final line feed), and `\b`/`\B`. Global and scoped
`i`, `s`, and `m` flags enable case folding, dotall, and multiline mode.

Matching is byte-oriented by default. Exact UTF-8 literals work;
`unicode=True` makes dot and character classes consume complete Unicode scalars.
Case-insensitive Unicode patterns use Unicode 16.0.0 simple folding for literals
and classes, including ranges and negation. This does not expand `ß` into `ss`,
apply locale-specific Turkish folding, or normalize text. Captures retain the
original input and byte offsets. With `unicode=True`, `\w`, `\d`, `\s` and
word boundaries use Unicode semantics; byte mode uses ASCII semantics.
Unicode letter properties `\p{L}` / `\P{L}` (also `Letter`) are supported.
This changes the previous ASCII-only shorthand behavior in Unicode mode.
ASCII `\s` also includes vertical tab and form feed; `\v` and `\f` escapes
are recognized both inside and outside brackets.

With `unicode=True`, `[\xC3]` denotes U+00C3, rather than a raw UTF-8 lead byte.
Use Unicode ranges such as `[À-Ö]`, or `unicode=False` for hand-encoded byte
patterns. Byte mode retains ASCII-only folding. Other Unicode properties, look-around,
backreferences, and runtime-compiled patterns are unsupported. Source alternations,
sequences, and capture counts are no longer capped at 64, 32, and 32 respectively.
Expanded programs have a checked 100 MiB budget. Large expressions use immutable
compile-time bytecode and reusable heap workspace during matching.
Eligible counting workloads use a bounded per-call DFA transition cache,
falling back to the bytecode matcher when the cache fills.
Eligible large alternatives share a literal scan and a candidate-start bitmap
(one bit per input byte); the original matcher verifies candidates in the full input.

## Development

The Pixi lockfile pins Mojo and Python 3.15. Run `pixi install -e dev` to create
the development environment. Run Python commands through Pixi so scripts,
tests, and benchmark runners use the same interpreter.

```bash
pixi run -e dev test                      # runtime suite and expected compile failures
pixi run -e dev test test/test_find.mojo   # select a module or directory
pixi run -e dev fmt                       # format source and tests
pixi run -e dev mojo run -I . benchmarks/bench_fallback.mojo
```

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

Register new runtime modules in `test/run_tests.mojo` with a parameterized
`run_tests` entry point. Negative compilation tests live in `test/compile_fail/`.

Unicode folding data and its license are vendored. Builds need no network or
Python for folding. Regenerate or verify the generated Mojo table offline:

```bash
pixi run -e dev unicode-casefold
pixi run -e dev unicode-casefold --check
pixi run -e dev unicode-properties
pixi run -e dev unicode-properties --check
```
