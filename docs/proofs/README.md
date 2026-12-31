# Checking proofs with CeTTa

You can check a Lean proof with two commands. Run them from the root of
the CeTTa checkout. The default build uses a C11 compiler, GNU Make 4.3
or newer, Python 3 for the build tools and the GMP development headers.
The resulting checker runs without Python. See
[build requirements](../../README.md#requirements) for setup details.

```bash
make cetta-lean
./cetta-lean examples/lean/identity.ndjson
```

The example is a [Lean theorem](../../examples/lean/Identity.lean) with one
hypothesis. The proof returns that hypothesis. Its export is included, so
you can try it without installing Lean.

## Choose a checker

| System | Native input for `cetta-proofs` | Input for the generated checker |
|---|---|---|
| [Lean 4](#lean) | Exported declarations | The same export |
| [Metamath Zero](#metamath-zero) | Binary proof and specification | Text proof |
| [HOL Light](#hol-light) | Proof stream | Recorded inferences |
| [Megalodon](#megalodon) | Proof document | S-expression export |
| [Dedukti](#dedukti) | Dedukti source | The same source |

The **native kernels** are written in C. They support large libraries.
`cetta-lean` contains the Lean checker, including its MM0 receipt writer.
For all five native kernels, build the following executable.

```bash
make cetta-proofs
```

Both programs run without a MeTTa evaluator. The full `cetta` executable
calls the same native kernels through `--lang`.

The **generated checkers** let you inspect and change the inference rules.
CeTTa compiles the definitions in [`langdef/`](../../langdef) into
programs in the Transform calculus. MeTTa drivers read the input and run
those programs. This route takes longer, so start with small examples.

```bash
make proof-checkers
```

[Change one rule of Lean](definition/README.md) to see how the definition
affects a verdict. To check a Lean proof in another system, see
[Metamath Zero](#from-lean-to-metamath-zero) or
[Micromath](#from-lean-to-micromath).

## Lean

The [opening example](../../examples/lean/Identity.lean) checks
`theorem identity (p : Prop) (h : p) : p := h`.
The checker prints `(lean:accepted 1 0)`. Now keep the statement and
replace the proof with `Prop`.

```bash
./cetta-lean examples/lean/wrong-witness.ndjson
```

The checker reports a type mismatch on line 12 and exits with status 1.
The theorem is still true. The submitted term fails to prove it.

| Exit status | Meaning for a Lean export |
|---|---|
| 0 | The checker accepted the logical declarations under the selected axiom policy |
| 1 | The checker found an error in the submitted export |
| 2 | The checker declined the input or left a question undecided |
| Other | No verdict, for example because the file could not be opened |

### Check the same files with the generated program

```bash
./cetta --no-results --lang petta tools/check_lean_export.metta \
    --reader json runtime/checkers/lean.inferences.tcalc examples/lean/identity.ndjson
./cetta --no-results --lang petta tools/check_lean_export.metta \
    --reader json runtime/checkers/lean.inferences.tcalc examples/lean/wrong-witness.ndjson
```

Look for `(Checked (Stated 1) …)` on the first input and
`(Checked (Invalid 0 12 …) …)` on the second. The
generated checker uses [Lean's rules](../../langdef/lean) and runs
independently of the native Lean kernel.

Read the verdict line together with the exit status. A failed command
without a verdict says nothing about the proof. Neither checker admits
`unsafe` or `partial` declarations as evidence. If the rest of the file
checks, the native checker declines the file and the generated checker
lists the omitted names under `aside`. Both refuse a theorem that uses
one of those names.

### Choose an axiom policy

| Policy | Permitted assumptions | Native option | Generated option |
|---|---|---|---|
| Standard | `propext`, `Quot.sound` and `Classical.choice` with their usual statements | `--profile standard` (default) | `--policy standard` |
| Open | Standard axioms and additional axioms declared in the file | `--profile open` | `--policy open` (default) |
| Sealed | No axioms | `--profile sealed` | `--policy sealed` |

Both Lean Kernel Arena configurations use the open policy. When comparing
the checkers, use the same policy for both. The generated checker lists
the assumptions in its result.

### Export your own proof

In a built Lean project with [`leanexport`](https://github.com/leanprover/lean4export)
on the project path, substitute your module and theorem names below.

```bash
lake env leanexport MyModule -- my_theorem > proof.ndjson
```

The native checker can check independent declarations in parallel with
`-j 8`. See [Lean export checking](../lean_export_check.txt) for supported
formats, search limits and conversion behavior. The
[portable PeTTa checker](../../examples/lean_petta_swi/README.md) can also
run on CeTTa and SWI-PeTTa.

## Metamath Zero

The native verifier takes a binary proof followed by the specification
it must satisfy. The generated checker below reads a separate text proof.

```bash
./cetta-proofs --lang mm0 tests/mm0/fixtures/hol.mmb tests/mm0/fixtures/hol.mm0
./cetta --no-results --lang petta tools/check_mm0.metta \
    runtime/checkers/mm0.tcalc tests/mm0/computed_kernel/small.mmu
```

See [native verification](../mm0_native.txt), [text proofs](../mm0_check.txt)
and [checking a specification](../mm0_spec_check.txt).

## HOL Light

Record the proof steps while HOL Light runs. These examples use two
different recordings, one for each reader.

```bash
./cetta-proofs --lang hol-light --profile open tests/hol_light/fixtures/d1-minimal.hrs
./cetta --no-results --lang petta tools/check_hol_light.metta \
    runtime/checkers/hol_light.tcalc tests/hol_light/computed_kernel/small.txt
```

See [proof streams](../hol_light_stream.txt) and
[recorded inferences](../hol_light_check.txt).

## Megalodon

The native kernel reads a document directly. The generated checker takes
a record produced by `megalodon -sexprinfo`. Both examples are included.

```bash
./cetta-proofs --lang megalodon tests/megalodon/verdict/checked-identity.mg
./cetta --no-results --lang petta tools/check_megalodon.metta \
    runtime/checkers/megalodon.inferences.tcalc tests/megalodon/computed_kernel/small.sexpr
```

See [document checking](../megalodon.txt) and
[checking exported proofs](../megalodon_check.txt).

## Dedukti

Both checkers read a `.dk` file and resolve its dependencies.

```bash
./cetta-proofs --lang dedukti tests/dedukti/computed_kernel/first.dk
./cetta --no-results --lang petta tools/check_dedukti.metta \
    runtime/checkers/dedukti.inferences.tcalc tests/dedukti/computed_kernel/first.dk
```

See [Dedukti checking](../dedukti_check.txt) for import paths and options,
and for the places where both deliberately differ from Dedukti itself.

## From Lean to Metamath Zero

The native Lean checker can record its reasoning as a proof in
[Metamath Zero](https://github.com/digama0/mm0). Run this in a directory
where the two output names are unused.

```bash
./cetta-lean --emit-mmb identity.mmb examples/lean/identity.ndjson
```

This writes a binary proof (`identity.mmb`) and a specification
(`identity.mm0`) expressing Lean typing judgments as an MM0 theory.
CeTTa and the independent `mm0-c` verifier can both check the proof
against that specification.

```bash
./cetta-proofs --lang mm0 identity.mmb identity.mm0
mm0-c identity.mmb < identity.mm0
```

That leaves a separate question. Does the proof address the declarations
in the original Lean export? Check the receipt against that export using
the same axiom policy as for emission.

```bash
./cetta-lean --check-mmb identity.mmb examples/lean/identity.ndjson
```

The receipt writer supports the older 4.36 and 4.37 rules. It declines
exports with 4.38 declaration features. A file can pass Lean checking
even when the receipt writer cannot translate it.

## From Lean to Micromath

[MeTTapedia](https://github.com/zariuq/MeTTapedia) includes an experimental
compiler that interprets Lean types as sets. It produces proofs for
[Micromath](https://git.olsak.net/mirek/Micromath) that a statement is a
proposition and that its proof belongs to the corresponding set.

This example requires the full `cetta` executable, Python 3, a C compiler,
the MeTTapedia Lean toolchain and the [MM0 tools](https://github.com/digama0/mm0)
`mm0-c` and `mm0-rs` on your path. Set `METTAPEDIA` and `MICROMATH` to
the absolute paths of the two checkouts. Build the translation tools once.

```bash
(cd "$METTAPEDIA/lean/mettapedia" && lake build leanEvidence leanMicromath)
```

From the CeTTa checkout, choose a fresh output directory.

```bash
python3 "$METTAPEDIA/MettaKernel/Curriculum/Micromath/check_lean_compiler.py" \
    --micromath "$MICROMATH" --cetta ./cetta --output identity-micromath \
    examples/lean/identity.ndjson
```

Inspect `identity-micromath/counts.jsonl`. For this example, expect four
proof records with `instructions` and `"cetta": true`. They cover
`identity-formation` and `identity-typing` under the default and finitary
profiles. Each proof is checked by Micromath and replayed by CeTTa.

The compiler supports a fragment of Lean. Data declarations, projections
and literals can cause it to decline the input. **Check the records even
when the command exits successfully.** A declined translation can also
return status 0.

## What the tests establish

The native and generated Lean checkers have been tested with the
[Lean Kernel Arena](https://arena.lean-lang.org) harness. The
[formal results](definition/README.md#what-has-been-proved) concern
mathematical models of the rules. None of the executables has an
end-to-end formal verification.

See [proof engines](../proof_engines.txt) for additional options, MeTTa
libraries and tests.

CeTTa is written by AI agents (Claude, Gemini, Codex and Kimi) under human
guidance.
