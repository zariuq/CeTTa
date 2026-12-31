# CeTTa

CeTTa is a C runtime for the MeTTa family of languages. Its dialects share
atoms, spaces, pattern matching, indexes and memory management.
CeTTa also [checks proofs](docs/proofs/README.md) from Lean 4, Metamath Zero
(MM0), HOL Light, Megalodon and Dedukti.

CeTTa runs corrected stable PeTTa by default. The
[compatibility guide](docs/petta_compatibility.txt) describes the reference
implementation, accepted repairs and differences. Use `--lang` to select
Hyperon Experimental MeTTa or another language.

```bash
make
./cetta program.metta              # PeTTa
./cetta --lang he program.metta    # Hyperon Experimental MeTTa
./cetta -e '!(+ 1 2)'             # one inline PeTTa query
```

**To use [Cesta](cesta/README.md) independently**, run `make cesta`.
The resulting `cesta/build/cesta` checks ownership rules, expands
typed macros and exports plain C. Building this compiler requires only
GNU Make and a host C compiler.

**To ask what a program can or must do**, [executable OSLF](docs/oslf.txt)
derives behavioral types from the rules of a language. In the
[coin example](tests/tcalc/modules/oslf/Coins.module), heads is possible
and tails is a counterexample to a guarantee of heads.

```bash
make BUILD=core oslf
p=tests/tcalc/modules/oslf/Coins.module
runtime/oslf "$p" '(dia (is H))' Toss 1
runtime/oslf "$p" '(box (is H))' Toss 1
```

The `answer` fields are `established` and `refuted`. A built CeTTa accepts
the same arguments after `./cetta --oslf`. The [MeTTapedia walkthrough](https://github.com/zariuq/MeTTapedia/blob/main/lean/mettapedia/Mettapedia/OSLF/README.md)
shows how to replay the counterexample and prove the two claims in Lean.
The [paper](https://github.com/zariuq/MeTTapedia/blob/main/papers/OSLF.pdf)
explains when search can give a definite answer. In the
[robot example](examples/oslf/way_home.metta) a MeTTa program reads a
winning choice from the evidence and checks it against every reply.

**To check a Lean proof**, build the small native checker and try the
[identity theorem](examples/lean/Identity.lean). The repository includes
its export, so you can run this example without installing Lean or MeTTa.

```bash
make cetta-lean
./cetta-lean examples/lean/identity.ndjson
```

Use `make cetta-proofs` for all five native kernels. For each system,
CeTTa can also [compile a checker from inference rules](docs/proofs/definition/README.md).
The walkthrough changes one rule of Lean and shows which proof stops checking.
The [proof guide](docs/proofs/README.md) covers each system and shows how to
translate Lean proofs to MM0 and Micromath.

This pre-main branch is a development preview for experimentation and
contributions. Each dialect has its own evaluation and typing rules.
The [execution semantic ledger](docs/native_returns.txt) records what the
integration tests cover. The C implementation has no end-to-end formal
verification.

## Python embedding (development)

This branch includes a native Python package and a reusable C embedding API.
Source installation needs CPython 3.11–3.15 with development headers and venv
support, a C11 compiler, GNU Make 4.3 or newer and GMP development headers.
From the repository root:

```bash
python3 -m venv .venv
. .venv/bin/activate
python -m pip install .
```

Use `python -m pip install '.[notebooks]'` for NumPy and Jupyter support.

```python
from cetta import Engine

with Engine() as engine:              # PeTTa (default)
    engine.run('(= (double $x) (* $x 2))')
    assert engine.call('double', 21).to_python() == [42]

with Engine(language="he") as he:     # Hyperon Experimental MeTTa
    he.run('(= (inc $x) (+ $x 1))')
    assert he.call('inc', 41).to_python() == [42]
```

Calls accept values; `eval` executes source. Use `load(path)` for source files
and `import_(spec)` for MeTTa's `import!` operation. Answers retain their storage
after the engine closes. PeTTa is the default embedding language; pass
`language="he"` for Hyperon Experimental MeTTa. Query streams are closable and
support optional stepping; spaces expose facts and scoped bindings.
The embedding runtime does not require SWI-Prolog, Rust or C++. Explicit callback
descriptors support Python functions and generators. Dense NumPy arrays,
including foreign byte orders, use retained read-only views and explicit copy
controls. Sparse COO/CSR/CSC component views preserve absent coordinates and
stored zeros. Linux packages target CPython 3.11–3.15 on glibc and musl,
for x86_64 and aarch64. The guide records the tested checkpoint and distinguishes
native from emulated platform checks; physical ARM64 remains unverified.

For C, C++ or Rust hosts, install the standalone C ABI SDK
(`include/cetta_embed.h`, `libcetta.so.1`, `libcetta.a` and `cetta.pc`):

```bash
make install-cabi PREFIX="$HOME/.local"
PKG_CONFIG_PATH="$HOME/.local/lib/pkgconfig" pkg-config --cflags --libs cetta
```

See the [embedding guide](docs/python_embedding.txt)
and [introductory notebook](examples/python/getting_started.ipynb).

## Languages

Each dialect is a language of its own, with its own reference
implementation, and a program is written for one of them.

| `--lang` | Language | Profiles (`--profile`) |
|---|---|---|
| `petta` (default) | Corrected stable PeTTa | `extended` adds CeTTa's labeled extensions. `ai` adds sealed sorts. In `petta@1.1.c` declarations specify argument and result types. |
| `he` | CeTTa's fork of Hyperon Experimental MeTTa 0.2.10 | `he` is the default. `he-compat` targets the Rust release. `extended` adds CeTTa extensions. `he-dtt` checks dependent types using the values or syntax each argument receives. |
| `prime` | Experimental local Prime adapter with refinement checks and proof search | Build with `ENABLE_LANG_PRIME=1`. The frozen compatibility endpoint is `prime@0.0.1`. |
| `lean` | the Lean 4 kernel, checking exported declarations | `standard` (default), `open`, `sealed` |
| `mm0` | the Metamath Zero verifier for a binary proof and its specification | — |
| `hol-light` | the HOL Light kernel, checking HOLR proof streams | `standard` (default), `open`, `sealed` |
| `megalodon` | the Megalodon kernel, checking proof documents | — |
| `dedukti` | the Dedukti kernel, checking types modulo the rewrite rules that a file declares | — |
| `rhocalc` | the reflective higher-order rho-calculus | `strict-core`, `cost`, `rhometta` |
| `mm2` | MM2 programs, lowered directly and run on MORK | `gslt` |

Use `--lang <name>@<version>` to select a [language version](docs/language_versions.txt).
The choices include `petta@stable-fixed`, `petta@1.1.c` (the typed line),
`he@0.2.10` (the base release of CeTTa's HE fork) and `prime@0.0.1`.
Older and upstream PeTTa versions such as `petta@1.0.6` and upstream
1.1 with its checker remain in the history.

Prime in this tree is very WIP. For active Prime exploration, use
[`godelclaw/CeTTa`, branch `cetta-ours`](https://github.com/godelclaw/CeTTa/tree/cetta-ours),
which has its own development and
qualification history; this tree's frozen Prime endpoint does not track it.

`./cetta --list-languages` lists every language of the binary, including the
experimental generated ones (`zero`, `subzero`, `zerouv`, `gslt-il`,
`metta-interact`), and `./cetta --lang <name> --list-profiles` lists a
language's profiles.

## Requirements

For the default build:

- `gcc` or `clang`, GNU Make 4.3 or newer and `pkg-config`
- Python 3 development headers and a working `python3-config --embed`
- GMP development headers for exact big integers; build with
  `make ENABLE_GMP=0` to leave them out

On Debian or Ubuntu:

```bash
sudo apt install build-essential pkg-config python3-dev python3-venv libgmp-dev
```

Optional:

- SWI-Prolog: when `pkg-config` finds `swipl`, the build links the Prolog
  interoperation library automatically (`ENABLE_LIB_PROLOG=auto`)
- libcurl: `make ENABLE_HTTP=1` enables the HTTP operations
- Rust/Cargo and `MORK` and `PathMap` checkouts, for the bridge builds below

The Prolog library supplies some PeTTa primitives in addition to the native
ones; it is separate from the CPython build. With `ENABLE_LIB_PROLOG=0`, an
unregistered operation stays uninterpreted. Optimized execution follows the
same availability rule as ordinary execution.

## Build

```bash
make                # ./cetta
make BUILD=cpython  # ./cetta with the embedded CPython interpreter, for Python foreign modules
```

The build bootstraps the stdlib in two stages. `./cetta --version` prints the
version and build mode of the binary, and `./cetta --help` the full command
line.

When relocating a binary, keep `lib/` beside it or in its parent directory so
explicit imports can find their source libraries. Running from the checkout
also makes those libraries available.

| Mode | Includes | CPython |
|------|----------|---------|
| `BUILD=core` or plain `make` | the default build, a small standalone binary | no |
| `BUILD=cpython` | the default build plus the embedded CPython interpreter, for Python foreign modules | yes |
| `BUILD=main` | the CPython build plus the MORK/MM2 bridge and `(new-space pathmap)` | yes |
| `BUILD=mork` | the bridge build without CPython | no |

`BUILD=full` and `BUILD=pathmap` remain accepted spellings of `BUILD=main` and
`BUILD=mork`.

## First runs

A PeTTa program, here backward chaining over a small graph; each answer is a
proof:

```bash
./cetta examples/chaining/tutorial/01-backward.metta
```

```
()
()
((proof (step ((proof ab (edge alice bob)) (proof (step ((proof bc (edge bob carol)) (proof (direct ((proof cd (edge carol dana)))) (reachable carol dana)))) (reachable bob dana)))) (reachable alice dana)))
()
((proof (direct ((proof ab (edge alice bob)))) (reachable alice bob)))
()
```

The same chainer in HE, and the HE stdlib's higher-order operations:

```bash
./cetta --lang he examples/chaining/tutorial/01-backward.metta
./cetta --lang he tests/test_map_filter_atom.metta
```

```
[(2 3 4 5)]
[(3 4)]
```

Run the dependent typing examples in HE or in the experimental Prime language.

```bash
./cetta --lang he --profile he-dtt tests/profile_he_dtt_tutorial_ladder.metta
make BUILD=core ENABLE_LANG_PRIME=1
./cetta --lang prime examples/prime/dependent_telescope.metta
```

A HOL Light proof stream, checked by the native kernel. The standard profile
admits only HOL Light's standard axioms, so a stream that adds an axiom is
refused there and accepted under `open`:

```bash
./cetta --lang hol-light tests/hol_light/fixtures/d1-minimal.hrs
./cetta --lang hol-light tests/hol_light/fixtures/dag-new-axiom.hrs  # refusal; exits 1
./cetta --lang hol-light --profile open tests/hol_light/fixtures/dag-new-axiom.hrs
```

```
(thm () (A (A (c "=" ...
(hol:accepted 27 1)
(hol:refused "POLICY" "axiom policy" 137)
(hol:accepted 138 0)
```

A funded reaction in the rho-calculus:

```bash
./cetta --lang rhocalc --profile cost examples/rho/cost/vending_machine.rho
```

## Tutorials and guides

Run commands from the repository root. Each guide names its dialect and any
required profile or optional build. Start with the Python notebook or chaining
tutorial for PeTTa and HE.

| Topic | Start here |
|---|---|
| Operational Semantics in Logical Form (OSLF) | [Write a language](docs/oslf-start.txt) · [Query it](docs/oslf.txt) · [Replay evidence](docs/oslf-replay.txt) |
| Python getting-started notebook | [`examples/python/getting_started.ipynb`](examples/python/getting_started.ipynb) |
| Python & C ABI embedding guide | [`docs/python_embedding.txt`](docs/python_embedding.txt) |
| Forward & backward chaining (PeTTa and HE) | [`docs/chaining-tutorial.pdf`](docs/chaining-tutorial.pdf) and [`examples/chaining/tutorial/`](examples/chaining/tutorial/) (`make test-chaining-tutorial`) |
| Rho-calculus and resource-accounted reactions | [`docs/rhocalc.md`](docs/rhocalc.md) and [`examples/rho/`](examples/rho/) (`make test-rho-examples`) |
| MORK, MM2 and PathMap spaces | [`MORK_TUTORIAL.md`](MORK_TUTORIAL.md) (bridge build; HE examples) |
| Packed dense/sparse tensors & certified bounds | [`docs/tensor_support_v1.txt`](docs/tensor_support_v1.txt) |
| Random-closure & evidence-ledger diagnosis | [`examples/petta/service_dependency_diagnosis_showcase.metta`](examples/petta/service_dependency_diagnosis_showcase.metta) |
| PeTTa compatibility and language versions | [`docs/petta_compatibility.txt`](docs/petta_compatibility.txt) and [`docs/language_versions.txt`](docs/language_versions.txt) |

[`SHOWCASE.md`](SHOWCASE.md) is a historical HE typing experiment, separate
from these getting-started guides.

## Libraries

Import a library with `!(import! &self <name>)`, or
`!(import! &self (library <name>))` for a packaged module. Libraries may supply dialect
overlays. Use examples and documentation for the dialect you selected.

Nonstandard PeTTa libraries require an explicit import. For example,
`(str:starts-with "abc" "a")` stays data until `!(import! &self str)` loads
the string library. `!(import! &self (str json))` loads both libraries in
order. Importing one library does not open unrelated names.

Packaged PLN libraries use an explicit module specification in PeTTa:

```metta
!(import! &self (library lib_pln))
```

In HE, use `!(import! &self lib_pln)`. Follow the import form shown by the
example for the selected dialect.

| Library | Provides |
|---|---|
| `str` | qualified string operations |
| `re` | regular expressions with a module-authored syntax: compiled and reusable patterns, ordered captures, look-around, Unicode classes, and scalar tries for literal search (`examples/regex_*.metta`) |
| `fs`, `io` | owned files and directories, streaming text input and output (`docs/filesystem_observations_v1.txt`, `docs/text_preparation_v1.txt`) |
| `json` | JSON reading and writing |
| `math` | native numerical operations, including `math:exp`, `math:ln` and base-specific `math:log` (`lib/math.metta`) |
| `(library tensor)` | packed dense and support-aware sparse (`coo`, `csr`, `csc`) tensors, NumPy/C buffer views, retrieval indices, and opt-in `tensor:dot-bounds` / `tensor:matvec-bounds` error enclosures ([specification](docs/tensor_support_v1.txt)) |
| `lib_lean` | Lean environments and checked declarations ([proof engines](docs/proof_engines.txt)) |
| `holkernel` | the native HOL Light kernel (`docs/hol_light.txt`) |
| `mm0kernel` | the native MM0 verifier for MM0 specifications and MMB proofs (`docs/mm0_native.txt`) |
| `megalodon` | native Megalodon (Mathdata) proof checking |
| `lib_pln`, `lib_wmpln` | Probabilistic Logic Networks |
| `lib_random_closure`, `lib_evidence_ledger` | exact rational inference and numerical enclosures for declared probabilistic models; evidence identity and retraction ([PeTTa example](examples/petta/service_dependency_diagnosis_showcase.metta)) |
| `mork` | HE's MORK helper interface (bridge builds) |
| `(library lib_mm2)` | PeTTa's reference MORK operations over `&mork` (bridge builds) |

## Proof kernels

The full `cetta` executable and the smaller `cetta-lean` and `cetta-proofs`
programs use the same native kernels. These commands check a Lean export
and a HOL Light recording.

```bash
./cetta --lang lean --profile open -j 8 examples/lean/identity.ndjson
./cetta --lang hol-light tests/hol_light/fixtures/d1-minimal.hrs
```

For a second implementation, `make proof-checkers` compiles the definitions
in [langdef](langdef) to programs in the Transform calculus. The
[proof guide](docs/proofs/README.md) explains the formats and axiom policies.

MeTTa programs can hold kernel sessions, theories and theorems as sealed
values. A printed `(Sealed ...)` cannot reconstruct a theorem. Creating one
requires the kernel's checks.

## Tests

| Lane | Use | Command |
|---|---|---|
| Semantic checks | focused source/value, completion and sidecar checks | `make test-execution-semantic-ledger test-petta-corrected-stable` |
| Regular development | representative suite in the current build | `make test` |
| Dialect/profile changes | admission, imports and dialect boundaries | `make test-profiles` |
| Performance changes | focused benchmark correctness and cost checks | `make bench-light` |
| Candidate readiness | bounded PeTTa/HE/Python checks, reusing unchanged passing evidence | `make main-readiness` |
| Full correctness | broad correctness and dialect audit | `make test-correctness-all test-profiles` |
| Broad readiness | correctness, sanitizers, capacity and performance regressions | `make main-readiness-routine` |
| Exhaustive qualification | frozen release milestones and major runtime changes | `make main-readiness-exhaustive` |

`make main-readiness` has a 20-minute total budget, including incremental builds.
It stops at the first failure and records passing checks individually. Repeating
the command reuses those results when source, configuration and executable
identities still match. A timeout reports **incomplete**, never a pass. It does
not build wheels or start the exhaustive sanitizer and performance campaigns.
The [readiness workflow](docs/main_readiness.txt) explains focused fixes,
evidence reuse and the stronger release qualification boundary.

`make test` runs the checked suite of the current build configuration; on the
bridge builds it includes the bridge regressions. It does not switch `BUILD=`
or start a second build: run `make ENABLE_RUNTIME_STATS=1 test-runtime-stats`
for the runtime-stats lane. Sanitizer lanes use the same build selection:

```bash
make BUILD=core test-asan
make BUILD=cpython test-tsan
make test-asan-main
```

`make test-petta-release-reference` validates the pinned PeTTa reference and
library metadata. `make test-petta-corrected-stable` checks the current accepted
observations. The [compatibility guide](docs/petta_compatibility.txt) explains
which repairs supersede historical reference behavior.

For changes to foreign callbacks, run:

```bash
make test-python-callback-completion \
     test-petta-libpl-callback-completion \
     test-petta-libpl-callback-source
```

These exercise the installed providers, including interrupted evaluation,
cleanup, nested entry and preservation of completed data. A provider disabled
in the selected build reports an explicit skip; qualify the corresponding
enabled build before accepting a change to that provider.

For changes to conditional answers and delayed goals, run
`make test-conditional-registration test-delay-service test-petta-constraints`.
These checks cover whole-packet validation, wakeup multiplicity and shared
binding-history rollback.

The broad and exhaustive tiers need the frozen consolidation baseline's
`CETTA_CONSOLIDATION_BASELINE_RECEIPT` and `CETTA_CONSOLIDATION_BASELINE_SHA256`
(the receipt's digest). Readiness records the live execution gates inside the
campaign and rejects reuse after a relevant input changes; no tier needs a
Mettapedia checkout or a Lean toolchain. The Lean alignment tools
(`make lean-alignment` and the other `lean-alignment-*` targets in
`mk/lean_alignment.mk`) compare CeTTa with Mettapedia separately; they are not
tests and no tier runs them. The exhaustive tier also needs `PETTA_ORACLE_ROOT`, a pinned checkout or source snapshot;
its source files and hashes are checked before testing. Historical performance
gates retain `9050a2d`. Set `CETTA_PERF_BASELINE_ROOT` to a clean checkout or a
frozen artifact directory containing `baseline.json` and `baseline-stats.json`.
The latter validates both builds against their source archive and runtime
library, so the original checkout can be removed. Validate the selected
inputs and inspect the commands first with
`python3 scripts/cetta_main_readiness.py --tier exhaustive --dry-run`.

## Bridge builds (MORK and PathMap)

`BUILD=main` and `BUILD=mork` link `rust/cetta-space-bridge` statically. They
expect `MORK` and `PathMap` checkouts next to CeTTa:

```text
<parent>/
├── CeTTa/
├── MORK/
└── PathMap/
```

Checkouts elsewhere are named directly:

```bash
make doctor-bridge PATHMAP_REPO_DIR=/path/to/PathMap MORK_REPO_DIR=/path/to/MORK
make BUILD=main    PATHMAP_REPO_DIR=/path/to/PathMap MORK_REPO_DIR=/path/to/MORK
```

The bridge lockfile is qualified with these dependency revisions:

| Dependency | Revision |
|---|---|
| [MORK](https://github.com/trueagi-io/MORK) | `b0de543edabf21c5e6389b4237fae66794a6f8b5` |
| [PathMap](https://github.com/Adam-Vandervorst/PathMap) | `e958e450218bf80eaa4dc56896aac6772b43e08d` |

For fresh sibling dependency checkouts:

```bash
git clone https://github.com/trueagi-io/MORK.git ../MORK
git -C ../MORK checkout --detach b0de543edabf21c5e6389b4237fae66794a6f8b5
git clone https://github.com/Adam-Vandervorst/PathMap.git ../PathMap
git -C ../PathMap checkout --detach e958e450218bf80eaa4dc56896aac6772b43e08d
make BUILD=mork
```

Use these revisions with the checked-in Cargo lockfile. A newer upstream head
can require dependency updates and its own bridge qualification.

The standalone MORK command-line tool, used by the comparison benchmarks,
is built separately with nightly Rust:

```bash
(cd ../MORK && cargo +nightly build --release -p mork)
```

This lets Cargo refresh MORK's local lockfile when its path dependencies have
changed. After resolution, adding `--locked` verifies that the resolved build
needs no further lock update. CeTTa's bridge uses its own qualified lockfile.

The bridge builds give `(new-space pathmap)` counted-key storage: keys are
`atom_bytes || count_bytes`, which keeps multiset semantics under PathMap's
structural matching (`specs/pathmap_counted_space_design.txt`). The first
bridge build compiles the Rust crates and can take a few minutes. See
[`MORK_TUTORIAL.md`](MORK_TUTORIAL.md) for a step-by-step tutorial on
`MorkSpace`, MM2 execution and PathMap spaces.

## Examples

### Regular expressions (PeTTa)

```metta
!(import! &self re)
!(let* (($pattern (re:compile "(?<greek>λ)"))
        ($match (re:find $pattern "aλb"))
        ($text (re:group-text $match "aλb" "greek"))
        ($span (re:group-span $match 1)))
   (function (return (RegexCaptureTextV1 $text $span))))
```

```
$ ./cetta examples/regex_capture_access_v1.metta
true
(RegexCaptureTextV1 "λ" (re:span 1 3))
...
```

Names and numeric identities address the same UTF-8 byte spans. The other
`examples/regex_*.metta` files cover flags, classes, look-around,
backreferences, Unicode and relations over matches.

### Proof-carrying backward chaining (HE)

A typed backward chainer whose answers are proof terms:

```metta
!(add-atom &kb (: r-mortal (-> (: $r (researcher $x))
                               (: $c (curious $x))
                               (mortal $x))))
!(bc &kb (fromNumber 1) (: $prf (mortal $x)))
```

```
$ ./cetta --lang he benchmarks/bench_backchain_heavy_nilbc.metta | tail -1
[(: (r-mortal r01 r01c) (mortal r01)), (: (r-mortal r02 r02c) (mortal r02)), ...]
```

`(: (r-mortal r01 r01c) (mortal r01))` means that r01 is mortal, using
researcher proof r01 and curiosity proof r01c.

### Breadth-first search over 181,440 states (HE)

```
$ ./cetta --lang he --profile extended benchmarks/test_tilepuzzle.metta
8-puzzle BFS: reachable states from solved position (including the start state)...
[()]
[()]
[(tilepuzzle-reachable-state-count including-start 181440)]
```

A queue space holds the frontier and a hash space the visited states. This
is a larger example, rather than a quick installation check; its cost depends
on the build, space representation and machine.

### A 1.4M-atom genomic workload (HE)

```
$ ./cetta --lang he benchmarks/bench_bio_1M.metta
=== Phase 1: Direct targets of rs10000544 (depth 1, 1.4M atoms) ===
=== Phase 2: Diseases from rs10000544 (depth 2) ===
=== Phase 3: TF regulatory targets of rs10000544 (depth 2) ===
...
```

This workload loads its input data before querying it. Keep the complete
output when checking results; a printed phase heading alone does not establish
that a query completed. See the benchmark's input paths before running it.

## Repository map

- `src/`: the runtime: atoms and symbols (`atom.c`, `symbol.c`), matching and
  bindings (`match.c`, `binding/`), spaces (`space.c`), shared invocation and
  dialect entrypoints (`eval.c`), PeTTa search and plans (`petta_*.c`), grounded operations
  (`grounded.c`), readers (`parser.c` and the compiled dialect readers), the
  term universe (`term_universe.c`) and the CLI (`main.c`)
- `native/`: the native modules, including the Lean, HOL Light, MM0,
  Megalodon and Dedukti kernels
- `lib/`: the libraries named above, the stdlib (`stdlib.metta`) and the
  per-dialect overlays (`lib/he`, `lib/petta`, `lib/prime`)
- `langdef/`: language definitions compiled into readers and checkers
- `rust/`: the MORK/PathMap bridge crates
- `docs/` and `specs/` describe the kernels, language versions and designs
- `examples/`, `tests/`, `benchmarks/`: runnable programs, the checked suite
  and workloads

## Working on CeTTa

Identify the dialect, version and profile you are changing. Read the
[language versions](docs/language_versions.txt), the relevant compatibility
notes such as the [PeTTa guide](docs/petta_compatibility.txt), and the shared
[execution and ownership rules](docs/native_returns.txt). A passing program
in one dialect does not establish another dialect's behavior. Check the
intended behavior with an independent example and an alternative that
would expose a mistaken assumption.

`tests/test_manifest.tsv` records each fixture's dialect, profile, build and
expected-observation policy. Add a small regression with an independent
expected result, then run its affected Makefile target and the current build's
regular suite. Use the broader lanes in the Tests table as the change requires.
Preserve duplicate answers, variable sharing and declared ordering; an equal answer
count alone is insufficient. Run the bounded candidate check once the fixes
settle. Schedule the broader audits for the affected subsystems and frozen
release milestones; a small follow-up fix does not restart every campaign.

Generated code lives under `src/generated/` and `runtime/generated/`. Change
its owning input or generator under `lib/`, `langdef/` or `tools/`, and let the
Makefile regenerate its outputs. Runtime optimizations should reuse the common
plans, bindings and tagged call outcomes. The execution guide describes
their ownership and fallback rules.

## Command line

```text
./cetta [--lang <name>[@<version>]] [--profile <name>] <file>
./cetta -e '<expr>'                  inline expressions
./cetta --translate --lang A --lang B <file>
./cetta --lang <name> --list-profiles
./cetta --list-languages
./cetta --count-only <file>          result counts only
./cetta --quiet <file>               hide [()] success results
./cetta --fuel <-1|n> <file>         evaluation budget, positive n or -1 unlimited
./cetta --num-threads <n> <file>     OS threads for parallel-capable execution
./cetta --name-supply=<counter|unforgeable> <file>
                                     numbered (default) or hashed generated names
./cetta --name-seed=<hex> <file>     the seed of hashed names
./cetta --space-engine <name> <file> select the space engine
./cetta --compile <file.metta>       emit LLVM IR
./cetta --run-report <path> <file>   query report as JSON
```

Without `--lang`, `cetta` runs `petta`. `--lang petta` reads consecutive
`.metta` files in order; the other languages run one file and pass the
remaining arguments to the program (`system:args`). `./cetta --help` lists
every option.

A space `new-space` makes in PeTTa prints as `&space(N)`, and a lambda as
`lambda_N`. Such a generated name is nominal: a program can observe only
that it equals itself and no other name, and its text, built again or read
back, is an ordinary symbol that never reaches the space. Names come from
supplies in the style of interval tree clocks, which never run out: no depth
or width of parallel tasks and no number of names is refused. A supply holds
a share of the unit interval and a clock; its next name is its share with
its clock, and drawing advances the clock. The k branches of a threaded
`hyperpose`, and the k components of a parallel composition in a threaded
rho run, draw from balanced pieces of the share of the supply they come
from (the first ceil(k/2) share the left half and the others the right
half, each parted again in the same way), at most ceil(log2 k) halvings
below it. A task or thread that queues tasks one at a time, not knowing how
many, counts them: at the first it keeps the left half of its share to draw
from, and the task it queues n-th, counting from 0, draws from the part of
the right half reached by j = floor(log2(n+1)) right halvings, a left
halving, and the j halvings that spell n+1-2^j in binary, so the tasks one
supply queues never overlap and a million of them lie within 40 halvings.
A rho COMM's continuation draws from the union of the shares of the send
and the receive, at the later clock (a persistent receive keeps its share,
and the continuation takes the send's); when a parallel run ends, the
supply that started it has its whole share back and goes on past the
latest clock any of its tasks reached. So the names depend
on the program, the seed and, in rho, on which send met which receive,
never on the timing of threads, the number of workers, or which party of a
COMM found the other.
With `--name-supply=counter` (the default) a name spells its place: the main
thread gives 1, 2, ..., and any other name spells its share's prefix code
(0 an empty half, 1 a full one, 2 a node followed by its two halves), a dot
and its clock: `201.2` is the right half's name at clock 2, `22010.3` the
second quarter's at clock 3, and `22100.2` a name at clock 2 of the first
of the three branches of a `hyperpose` the main thread runs. A share that
no longer fits one machine word
moves on to a block of its own, keyed by a 128-bit hash of the share it
stands for and its clocks, and its names spell the 32 hexadecimal digits of
that key in front, as in `7031db4c9febedb92ab6bf3cd288ae56.201.2`. With
`--name-supply=unforgeable` a name is 32 hexadecimal digits of SipHash-2-4
(128-bit output) keyed by the seed, for names that leave the process. In
counter mode two names are equal only when they are the same name: the
names of one block are distinct by construction, and a block is compared as
an object, so its key affects only how its names print and sort. An
unforgeable name is compared by its 128 bits, so among n of them a
collision has probability at most about n²/2¹²⁹ and becomes likely only
near 2⁶⁴ names; the same bound covers two blocks printing alike. `--name-seed=<hex>` sets
the seed, 1 to 32 hexadecimal digits; without one, a random seed is
reported on stderr so that the run can be replayed. The environment
variables `CETTA_NAME_SUPPLY` and `CETTA_NAME_SEED` set the same options.
