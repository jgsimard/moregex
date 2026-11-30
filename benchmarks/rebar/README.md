# moregex versus Rust regex

This suite includes **352 cases in 66 original groups** from
[BurntSushi/rebar](https://github.com/BurntSushi/rebar), pinned to commit
`463d00f31887e84c38467805b9e3122c314b9521`. Patterns, flags, names, expected counts,
input transformations, and complete datasets match that revision. Only engine
participation changes. Every case is included against rebar's official Rust runner,
including groups originally limited to other engines.
Two groups with compilation failures are removed: `aho-corasick/compile` and
`aho-corasick/dictionary`. Their reasons are recorded in the `[excluded-groups]`
table in `unsupported.toml` and in result metadata.

| Category | Groups | Original cases | moregex cases |
| --- | ---: | ---: | ---: |
| Root (`captures`, `folly`, `grep`, `hyperscan`, `slow`) | 5 | 27 | 27 |
| `aho-corasick` | 1 | 5 | 5 |
| `curated` | 14 | 52 | 38 |
| `dictionary` | 2 | 7 | 4 |
| `imported` | 6 | 107 | 101 |
| `opt` | 10 | 35 | 30 |
| `reported` | 5 | 22 | 14 |
| `test` (including `test/unicode`) | 11 | 50 | 40 |
| `unicode` | 4 | 22 | 12 |
| `wild` | 8 | 25 | 6 |
| **Total** | **66** | **352** | **277** |

The inventory is checked recursively against the pinned Git tree, allowing only
the two declared group omissions and including root-level definitions and nested
groups. The detailed curated and opt breakdowns
follow.

| Curated group | Original cases | moregex cases |
| --- | ---: | ---: |
| `01-literal` | 5 | 5 |
| `02-literal-alternate` | 5 | 5 |
| `03-date` | 4 | 2 |
| `04-ruff-noqa` | 3 | 2 |
| `05-lexer-veryl` | 3 | 2 |
| `06-cloud-flare-redos` | 3 | 3 |
| `07-unicode-character-data` | 2 | 1 |
| `08-words` | 4 | 4 |
| `09-aws-keys` | 4 | 2 |
| `10-bounded-repeat` | 6 | 4 |
| `11-unstructured-to-json` | 2 | 1 |
| `12-dictionary` | 4 | 2 |
| `13-noseyparker` | 4 | 2 |
| `14-quadratic` | 3 | 3 |
| **Total** | **52** | **38** |

| Opt group | Original cases | moregex cases |
| --- | ---: | ---: |
| `accelerate` | 2 | 2 |
| `backtrack` | 2 | 1 |
| `fixed-length` | 7 | 6 |
| `literal-alt` | 2 | 2 |
| `nfa-sparse` | 2 | 0 |
| `onepass` | 5 | 5 |
| `prefilter` | 5 | 5 |
| `reverse-anchored` | 1 | 1 |
| `reverse-inner` | 5 | 4 |
| `reverse-suffix` | 4 | 4 |
| **Total** | **35** | **30** |

Moregex runs all 38 curated matching cases and 30 opt cases, plus the supported
cases in the remaining categories. The 36 runtime-compilation cases are
intentionally excluded: patterns are specialized during Mojo compilation.
Other exclusions cover unsupported regex syntax (Unicode properties and aliases,
class intersections, scoped Unicode flags, extended mode, and named captures),
invalid UTF-8 input that the String runner cannot read, multi-pattern capture
counting, and the unimplemented regex-redux model. Each engine/case exclusion has
an explicit reason in `unsupported.toml` and result metadata. Original captures,
dictionaries, and ordered pattern lists are preserved.

The opt groups isolate particular regex engine optimizations, primarily in
Rust regex. They retain their upstream workloads even when Moregex uses a
different matching strategy.

From the repository root, with Git, Cargo, and Pixi installed:

```bash
pixi run -e dev bench-setup       # Fetch pinned rebar and its data; build both runners.
pixi run -e dev bench-check       # Verify upstream fidelity, model semantics, and counts.
pixi run -e dev bench             # Measure all original groups.
pixi run -e dev bench-compare     # Display the saved comparison again.
```

`bench` runs groups in sorted order, prints each group's comparison and
unsupported cases immediately, then starts the next group. Name, engine, and
model filters still apply; groups with no selected cases are skipped.

Python and the TOML parser are supplied by the pinned Pixi environment. Only
setup requires network access. Tools, data, generated Mojo, binaries, and results
live under the ignored `build/` directory. The upstream Cargo lockfiles pin the
harness and official Rust runner dependencies (Rust regex 1.12.4); `pixi.lock`
pins Mojo. Setup is safe to rerun after an interrupted download.

Each group with Moregex cases has one cached native binary containing all its matching
cases, keyed by library and runner sources, ordered pattern lists, flags,
models, and compiler version. This shares compiler startup and common work
across the group's cases. `bench` builds one group, measures the selected cases,
and prints its results before starting the next. Filtering to a case still
builds its complete group, so later runs of that group reuse the same binary.
Dataset fidelity is verified on every run. `bench-check` prepares all 66 groups.
Within a grouped run, rebar's materialized patterns are reused after source
verification, so each group does not reload every dictionary. A new invocation
starts with an empty pattern cache.
Python orchestration edits reuse native binaries when their generated Mojo is
unchanged. Build durations and cache hits are recorded in result metadata under
`builds`, with per-binary records beside the cached executables.
The first native build also precompiles the shared library to a cached Mojo
package, keyed by library sources and compiler version. Subsequent groups import
that package instead of parsing the library again. Package creation time is
printed separately and saved under `build/rebar/packages/`; cached native
binaries need no package rebuild. Matching code still compiles at O3 per group.
Large multi-pattern lists are encoded as byte-length-prefixed constants and
decoded by a shared loop, rather than expanded into thousands of string
expressions in generated Mojo. Native request selection decodes them before
timing; compile-time regex preparation sees the same ordered pattern list.
Large case-sensitive literal alternations in the count and count-spans models
use a cached private Mojo build tool (`prepare_literals.mojo`). It runs the
engine's trie builder natively during the build and emits Mojo modules containing
immutable tables. The group binary embeds these constants and uses the same
Moregex trie matching kernel and SIMD profile. This avoids interpreting the
large table construction inside the compiler. Preparation preserves branch
order, Unicode bytes, and the existing 100 MiB program budget. Cache keys include
the library, tool, compiler, source pattern, and data-format version. The build
records include table preparation durations and cache hits. No runtime regex
compilation API is added, and the final runner performs no table construction.
Set `MOREGEX_BUILD_PROFILE=1` to collect compiler pass timings and compile-time
evaluation statistics for new native builds; their JSON paths appear in those
build records. Cached binaries remain reusable.

A Python dispatcher routes each unchanged KLV request to its prepared native
binary. Dispatch and process startup occur outside the native matching timer.
The test-only Rust oracle checks pattern IDs, byte spans, ordering, and Unicode
sets against the pinned Rust implementation; it is not a moregex execution backend.

The defaults remain **20 ms warmup and 50 ms measurement** per engine/case.
These are quick comparisons; small differences can be noise. To use rebar's
longer default sampling, select a group, or omit compilation measurements:

```bash
pixi run -e dev bench --max-time 3s --max-warmup-time 1500ms
pixi run -e dev bench -f '^curated/04-ruff-noqa/'
pixi run -e dev bench -f '^opt/'
pixi run -e dev bench -f '^imported/'
pixi run -e dev bench -f '^test/unicode/'
pixi run -e dev bench -M compile
```

The timeout is 60 seconds per engine/case. A single search may exceed the
50 ms measurement budget; that budget controls repetition, not the duration of
one call. Override `--timeout` to change this limit. Capture searches use
compile-time required-literal filters to reject impossible inputs and lines
before running the original capture matcher.

Comparable workloads do not guarantee identical timings to published results:
hardware, compiler and engine versions, and sampling settings also matter.
Compare engines over their shared supported cases when drawing conclusions.

## Source fidelity and results

Before building, the driver checks that every upstream definition group other
than the declared omissions is present
and compares the definitions against the pinned Git objects. Only the declared
engine-list changes are permitted. Referenced regex and haystack files are
verified against their pinned Git blobs and copied unmodified into
`build/rebar/suite/`. Rebar applies the original file loading, per-line pattern
handling, literal escaping, UTF-8 repair, line slicing, and other transformations.
The driver obtains file-based patterns through rebar's own KLV output.

`bench-check` compares rebar's materialized KLV inputs for all 352 retained cases against
its original suite, including cases unsupported by moregex. It also checks
matching model semantics, Unicode table equivalence, differential pattern-ID
and span scenarios, and all enabled engine/case expected results.

Results overwrite `build/rebar/results.csv`. `results.metadata.json` records
machine and compiler details, source fingerprints, upstream definition and data
hashes, unsupported cases, and timing arguments. The CSV records engine versions.
Keep both files when comparing runs. Dataset provenance is documented in the
upstream directories from which the data is copied.

Individual group CSVs are saved under `build/rebar/groups/`, preserving each
upstream group's relative path. The combined
`results.csv` is flushed after every completed group, so earlier results are
available while a later group is running. `bench-compare` prints the combined
comparison for the last run.

Failures and timeouts remain failed measurements, separate from unsupported
cases. `bench` saves results and metadata and prints the comparison even when a
case fails, then exits with a failure status. `bench-check` saves its verification
rows and diagnostics as `build/rebar/verification.csv` and `verification.log`.

With the pinned Rust runner (regex 1.12.4 / regex-automata 0.4.14), the two
`opt/reverse-suffix/unsound-*` cases currently return two matches instead of the
original expected one. Moregex returns one for both. These remain visible Rust
failures, so a complete `bench` or `bench-check` exits with a failure status.
The patterns and expected counts are preserved. The upstream definitions link
the leftmost-match regression to
[regex issue #1354](https://github.com/rust-lang/regex/issues/1354).

The removed `aho-corasick/compile` and `aho-corasick/dictionary` groups include
43,029-pattern and 123,115-pattern workloads that make the Rust runner attempt
allocations of about 430 GB and 2.82 TB. The Moregex dictionary runner also fails
compilation during compile-time trie decoding. The groups are omitted in full;
the retained groups preserve their original inputs and expected counts.

Moregex currently fails `unicode/codepoints/letters-one`: it returns 1,289
matches instead of the upstream expected 1,244 (which Rust returns). This case
also remains enabled and reports a failure. `dictionary/search` remains enabled
and all four cases pass their original expected results using the prepared
literal tables.

## What is timed

The native Mojo runner implements rebar's `count`, `count-spans`,
`count-captures`, `grep`, and `grep-captures` matching models using the respective
public moregex APIs. Counts include participating capture groups and the implicit
whole-match group where the model requires them. Line-based models exclude LF
and CRLF terminators and include line iteration in the measurement. Span lengths
are measured in bytes.

The prepared large-literal cases invoke the same internal trie kernel directly
with their embedded tables. Their build-time preparation and native binary
compilation are outside matching samples.

Matching samples exclude process startup, input parsing, pattern preparation,
warmup, sample storage, and output. Rust compiles each matching regex once before
sampling; moregex specializes matching patterns when building its runner. The
runner uses an optimizer barrier on runtime input.

The 36 retained `compile` cases time runtime regex compilation through the Rust
runner. They have no moregex result because Mojo program compilation is a
different operation. Never interpret those missing results as zero compile cost.

## Updating the upstream inventory

When updating the pinned revision, copy every definition under `definitions/`,
preserving its upstream relative path and every field except engine lists.
The driver discovers the expected inventory from the pinned Git tree, minus
groups explicitly listed under `[excluded-groups]` in `unsupported.toml`.
Declare unsupported engine/case pairs in
`unsupported.toml`. The driver verifies sources and generates specializations
for each supported `(ordered patterns, case-insensitive, unicode, model)` combination.
