# Portable PeTTa Lean Kernel on CeTTa and SWI-PeTTa

This directory provides a dual-runtime runner, CLI wrapper, and differential
verification suite for running the unmodified PeTTa Lean kernel
(`lib/lean_kernel.metta`, `lib/lean_check.metta`, `lib/lean_search.metta`) on
both CeTTa PeTTa and SWI-PeTTa via the portable stdlib shim
(`lib/petta/swi_stdlib_shim.metta` and `lib/petta/swi_stdlib_shim.pl`).

## Requirements

- **CeTTa**: built `./cetta` binary in the repository root.
- **SWI-PeTTa**: `godelclaw/stable-fixed` at commit `ef52c56` or newer
  (set `PETTA_DIR=/path/to/PeTTa` or place `PeTTa` beside this repository).
  Earlier branches lacking the `case` matching fixes (`69972bb`, `ef52c56`) are
  not compatible.

## Tools

### `run_lean_petta.sh`

Runs the unmodified PeTTa Lean kernel on CeTTa PeTTa, SWI-PeTTa, or both with
cross-runtime witness replay verification:

```sh
examples/lean_petta_swi/run_lean_petta.sh --runtime both tests/lean/metta_kernel/data/small.ndjson
examples/lean_petta_swi/run_lean_petta.sh --runtime swi --budget 155000 path/to/export.ndjson
examples/lean_petta_swi/run_lean_petta.sh --policy standard tests/lean/metta_kernel/data/choice.ndjson
examples/lean_petta_swi/run_lean_petta.sh --runtime both --witnesses path/to/file.witnesses path/to/export.ndjson
```

The caller chooses the axiom policy for both search and replay.
The default `--policy open` lists additional assumptions in the result.
`--policy standard` admits only the canonical statements of `propext`,
`Classical.choice` and `Quot.sound`. The sealed policy excludes all axioms.
Both names and statements are checked, including the referenced library
declarations. A well-formed axiom outside the requested policy returns
`(Declined N (AxiomPolicy NAME))` before its name can be published.

In the 4.38 profile, a theorem's statement remains available but its
proof is hidden from unfolding. A definition can still be unfolded.

Exit status:

- `0`: every started run printed a single-line `(Verified N ...)` verdict with
  exit `0` (and in `both` mode, both searches and both cross-runtime replays
  agreed on the exact same declaration count and assumption list).
- `1`: every started run refused the export with a single-line `(Refused N ...)`
  verdict (excluding `(Refused 0 (Unread ...))`) and exit `1`, agreeing on the
  exact verdict line in `both` mode.
- `2`: any other outcome (`Declined`, `Unproved`, `Unread`, `Failed`, signals, temp-dir
  failure, malformed or multi-line output, invalid CLI options, or any
  disagreement between runtimes).

All printed verdicts escape C0 (`0x00..0x1F`), DEL/C1 (`0x7F..0x9F`), Unicode
line/paragraph separators (`U+2028`, `U+2029`), and Unicode 15.1 General
Category `Cf` format characters (e.g. `U+200B`, `U+202E`, `U+FEFF`, `U+E0020`)
as `\uXXXX` / `\U00XXXXXX`, and render invalid UTF-8 or lone UTF-8 surrogates
in a refused export line uniformly as `InvalidUtf8`.

### `swi_petta_cli.sh`

Drop-in CLI wrapper exposing SWI-PeTTa + `lib/petta/swi_stdlib_shim.metta`
under CeTTa's `--lang petta [--no-results] (-e CODE | FILE)` invocation shape,
so the full kernel test harness runs unchanged on SWI-PeTTa:

```sh
python3 tests/lean/metta_kernel/check_lean_kernel.py examples/lean_petta_swi/swi_petta_cli.sh
python3 tests/lean/metta_kernel/check_lean_kernel.py --broken lean_check examples/lean_petta_swi/swi_petta_cli.sh
```

All temporary wrapper files are created outside the repository via `mktemp -d`,
using `swi:set-entry-dir` to preserve relative import resolution.

### `verify_swi_shim.py`

Runs differential and adversarial checks between CeTTa PeTTa and SWI-PeTTa:

```sh
python3 examples/lean_petta_swi/verify_swi_shim.py
```

Checks include:
1. Static + runtime completeness and arity guard for every library call across
   the transitive import closure of `lib/lean_{kernel,check,search}.metta` and
   `tests/lean/metta_kernel/*.metta`, plus fresh-output wrapper coverage across
   every public shim function (with a planted uncovered-function control).
2. 139-case differential stdlib suite covering `integer:`, `str:`, `json:`,
   `fs:`, and `system:` edge cases, plus 6 `system:exit` exit-code parity tests.
3. 36 adversarial probes (100k-digit integers, BOM, JSON comments, raw control
   bytes, tricky Lean names, `case` semantics, space mutation during `match`,
   and nonfinite number rejection) plus an explicit check of the documented
   cyclic-`case` occurs-check difference between CeTTa and SWI-PeTTa.
4. Untrusted variable-witness replay negative controls.
5. Pre-bound-output differential checks across all affected shim classes and
   planted regression controls restoring one function per class to its old
   unwrapped form.
6. Static + runtime `known_results` kernel guard (`known_results.pl` and
   `known_results.metta`) on the kernel, driver, and tables plus 8 planted
   clauses.
