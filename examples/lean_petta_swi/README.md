# Portable PeTTa Lean kernel

The same kernel, proof search and replay driver run on three hosts.
The PeTTa translator uses the same standard library adapter on either
Prolog engine. All three read the original `lib/lean_kernel.metta`,
`lib/lean_search.metta` and `lib/lean_check.metta`.

| `--runtime` | Execution |
|---|---|
| `cetta` | CeTTa evaluates PeTTa directly. |
| `swi` | The PeTTa translator runs on SWI-Prolog. |
| `cetta-prolog` | CeTTa's native Prolog runs the translator in the SWI profile. |
| `both` (default) | The first two hosts exchange their proofs. |
| `all` | Each of the three hosts checks the other two proof streams. |

## Requirements

Use `--cetta` or `CETTA_BIN` to select a CeTTa executable. The default is
`./cetta` in the repository root. Both translated routes need a PeTTa
checkout with the `case` matching fixes, such as `godelclaw/stable-fixed`
at `ef52c56`. Select it with `--petta-dir` or `PETTA_DIR`, or place a
`PeTTa` directory beside this repository. Only the `swi` route needs
`swipl` on the command path.

## Exchange a proof with native Prolog

Run these examples from the repository root. Start with a theorem
exported from [Lean](../lean/Identity.lean). The PeTTa checker running
on CeTTa Prolog reports `(Verified 1)`. The second file keeps the
statement and replaces the proof. It must give `Refused` and exit 1.

```sh
examples/lean_petta_swi/run_lean_petta.sh --runtime cetta-prolog --policy sealed examples/lean/identity.ndjson
examples/lean_petta_swi/run_lean_petta.sh --runtime cetta-prolog --policy sealed examples/lean/wrong-witness.ndjson
```

In the other direction, [the Prolog search](../prolog/group_theory.pl)
derives the right unit law from associativity, a left unit and left
inverses. It expands earlier lemmas into steps and exports a closed Lean
theorem with the group laws as hypotheses. All three hosts look for
evidence independently and then check each other's evidence.

```sh
(
    set -e
    proof=$(mktemp)
    trap 'rm -f "$proof"' EXIT
    "${CETTA_BIN:-./cetta}" --lang prolog --profile swi \
        --query 'once(text(lean,right_unit,T)), writeln(T), halt.' \
        examples/prolog/group_theory.pl > "$proof"
    examples/lean_petta_swi/run_lean_petta.sh --runtime all --policy sealed "$proof"
)
```

The in-process demonstration prints the proofs in English and the
HOL Light, Dedukti and Lean results for the right inverse, right unit
and double inverse. This version runs entirely in CeTTa and needs
neither the PeTTa translator nor an external prover.

```sh
make BUILD=core ENABLE_LIB_PROLOG=0 proof-checkers
./cetta --no-results --lang petta examples/prolog/group_theory.metta
```

## Tools

### `run_lean_petta.sh`

For the small export, a successful run under the standard axiom policy
reports `(Verified 8)`. In `all` mode this takes three independent searches
and six replays, each in a fresh process. Even byte-identical streams
are replayed. With `--witnesses`, each requested host checks the supplied
stream directly.

```sh
examples/lean_petta_swi/run_lean_petta.sh --runtime all --policy standard tests/lean/metta_kernel/data/small.ndjson
examples/lean_petta_swi/run_lean_petta.sh --runtime cetta-prolog tests/lean/metta_kernel/data/small.ndjson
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

| Exit status | Meaning |
|---|---|
| `0` | Every reader verified the same declaration count with the same assumptions. |
| `1` | Every reader explicitly refused the export at the same place for the same reason. |
| `2` | No common decision. This includes a policy decline, a missing proof, unread input, a failed process, malformed output or disagreement. |

All printed verdicts escape C0 (`0x00..0x1F`), DEL/C1 (`0x7F..0x9F`), Unicode
line/paragraph separators (`U+2028`, `U+2029`), and Unicode 15.1 General
Category `Cf` format characters (e.g. `U+200B`, `U+202E`, `U+FEFF`, `U+E0020`)
as `\uXXXX` / `\U00XXXXXX`, and render invalid UTF-8 or lone UTF-8 surrogates
in a refused export line uniformly as `InvalidUtf8`.

### `swi_petta_cli.sh`

The CLI wrapper accepts CeTTa's `--lang petta [--no-results] (-e CODE | FILE)`
arguments. It defaults to SWI-Prolog. Set `PETTA_HOST=cetta-prolog` to
exercise the same translated tests with CeTTa's Prolog.

```sh
python3 tests/lean/metta_kernel/check_lean_kernel.py examples/lean_petta_swi/swi_petta_cli.sh
PETTA_HOST=cetta-prolog python3 tests/lean/metta_kernel/check_lean_kernel.py examples/lean_petta_swi/swi_petta_cli.sh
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
