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
non-overlapping matches. Offsets are byte positions; up to 32 numbered capture
groups are supported, with strings copied on demand by `group(text, index)`.
`count` counts matches; `count_spans` sums their byte lengths. The `_span`
variants accept borrowed `StringSpan` input (`count_span` counts matches).

Use `comptime regex = Regex("pattern")`; matching APIs take it as a compile-time
parameter. Invalid or unsupported patterns abort with an `invalid regex`
diagnostic, causing compilation to fail for `comptime` values.

## Syntax and limits

Supports literals, `.`, ASCII classes (`\d`, `\w`, `\s` and complements),
bracket classes and ranges, alternation, capturing/noncapturing groups,
greedy/lazy `?`, `*`, `+`, and counted repetition. Assertions include `^`, `$`
(also before a final line feed), and ASCII `\b`/`\B`. Global and scoped
`i`, `s`, and `m` flags enable case folding, dotall, and multiline mode.

Matching is byte-oriented by default. Exact UTF-8 literals work;
`unicode=True` makes dot and character classes consume complete Unicode scalars.
Case-insensitive Unicode patterns use Unicode 16.0.0 simple folding for literals
and classes, including ranges and negation. This does not expand `ß` into `ss`,
apply locale-specific Turkish folding, or normalize text. Captures retain the
original input and byte offsets. Shorthand membership (`\w`, `\d`, `\s`) and
word boundaries remain ASCII-defined; negative shorthand classes in Unicode
mode complement those sets over Unicode scalars.

With `unicode=True`, `[\xC3]` denotes U+00C3, rather than a raw UTF-8 lead byte.
Use Unicode ranges such as `[À-Ö]`, or `unicode=False` for hand-encoded byte
patterns. Byte mode retains ASCII-only folding. There are no Unicode properties, look-around,
backreferences, or runtime-compiled patterns. Unsupported syntax and NFA-required
repetitions exceeding the 256-copy expansion limit are rejected during parsing.

## Development

The Pixi lockfile pins Mojo. Run `pixi install` to create the environment.

```bash
pixi run test                      # runtime suite and expected compile failures
pixi run test test/test_find.mojo   # select a module or directory
pixi run fmt                       # format source and tests
pixi run check                     # check formatting and run tests
pixi run -e dev mojo run -I . benchmarks/bench_fallback.mojo
```

Compare moregex with Rust regex using the [rebar benchmark suite](benchmarks/rebar/README.md):

```bash
pixi run -e dev bench-setup
pixi run -e dev bench-check
pixi run -e dev bench
```

The suite includes all 52 original cases in rebar's 14 curated groups, using their
original patterns and datasets. Moregex runs supported matching cases; unsupported
capabilities are listed explicitly. Rust also runs the original regex-compilation
benchmarks. Results, failures, and machine metadata are saved in `build/rebar/`.

Register new runtime modules in `test/run_tests.mojo` with a parameterized
`run_tests` entry point. Negative compilation tests live in `test/compile_fail/`.

Unicode folding data and its license are vendored. Builds need no network or
Python for folding. Regenerate or verify the generated Mojo table offline:

```bash
python3 scripts/generate_unicode_casefold.py
python3 scripts/generate_unicode_casefold.py --check
```
