# A checker from a definition

What happens if a checker loses one rule of Lean? In this experiment,
one proof stops checking and a second proof still succeeds. You change
three lines in a copy of the definition and run the same CeTTa executable
throughout.

CeTTa describes each logic in modules that specify the shapes of terms,
how variables are bound and which inferences are allowed. This is a
presentation of a **graph-structured lambda theory** (GSLT). CeTTa
compiles the computational rules into a program in the **Transform
calculus**. A MeTTa driver reads the export and asks the program to check
each declaration.

## Change one rule of Lean

Run the commands below in the same shell from the CeTTa checkout.

```bash
make proof-checkers
```

[The example](../../../examples/lean/Laws.lean) defines `Same` with a
single constructor, `Same.refl`. To use it, the checker must establish
that the two sides are definitionally equal.

```lean
theorem proofs_are_equal (p : Prop) (h k : p) : Same h k := Same.refl

theorem functions_are_equal (A B : Type) (f : A → B) : Same (fun x => f x) f := Same.refl
```

The first theorem relies on **proof irrelevance**. Any two proofs of the
same proposition are definitionally equal. The second relies on **function
eta**. The function `fun x => f x` is definitionally equal to `f`.

### 1. Check both proofs

```bash
check_lean_export() {
    ./cetta --no-results --lang petta tools/check_lean_export.metta --reader json "$@"
}
check_lean_export runtime/checkers/lean.inferences.tcalc examples/lean/proofs_are_equal.ndjson
check_lean_export runtime/checkers/lean.inferences.tcalc examples/lean/functions_are_equal.ndjson
```

Both commands report `Stated` and exit with status 0.

### 2. Remove the computational rule for proof irrelevance

The following commands create a fresh directory and copy the Lean
modules into it. They omit the three lines defining
[`AtProposition`](../../../langdef/lean/LeanComputation.module) from the copy.

```bash
work=$(mktemp -d ./lean-rules.XXXXXX)
cp -R langdef/lean "$work/lean"
sed '/^      AtProposition \. /,/|- differ(h, k, p);/d' \
    langdef/lean/LeanComputation.module > "$work/lean/LeanComputation.module"
```

### 3. Compile the edited definition

```bash
./cetta --no-results --lang petta tools/compile_module.metta \
    --session lib/lean_session.module "$work/edited.inferences.tcalc" \
    "$work/lean/LeanReduction.module" Checking --inferences \
    --strategy-from "$work/lean/LeanComputation.module" Kernel Answers
```

`Checking` selects the theory to compile. `Answers` supplies the search
strategy, and `lean_session.module` the questions that the reader of a
file asks. The result is a new program of inferences.

### 4. Check the original exports again

The first command below is **expected to exit with status 1**. Run the
two commands separately if your shell stops on errors.

```bash
check_lean_export "$work/edited.inferences.tcalc" examples/lean/proofs_are_equal.ndjson
check_lean_export "$work/edited.inferences.tcalc" examples/lean/functions_are_equal.ndjson
```

| Generated program | `proofs_are_equal` | `functions_are_equal` |
|---|---|---|
| Original | Accepted | Accepted |
| Without `AtProposition` | **Refused** | Accepted |

The same two files went to the same executable. Only the compiled rules
changed. The second proof is a useful control because it still needs a
conversion, but a different rule justifies it.

## Read the rules

[LeanLogic.module](../../../langdef/lean/LeanLogic.module) uses a single
judgment, `e ≡ f : T`, for typed definitional equality. Typing is the
special case `e ≡ e : T`. In a rule, the premises precede `|-` and the
conclusion follows it.

Here is the logical rule behind the first example.

```text
ProofIrrel . p:Expr, h:Expr, k:Expr |
  p ≡ p : "lean:sort"("lean:zero"), h ≡ h : p, k ≡ k : p |- h ≡ k : p;
```

The first premise checks that `p` is a proposition. The next two check
that `h` and `k` both prove that very proposition. Only then can the
checker conclude that the proofs are equal.

The beta rule shows how the language handles binding.

```text
Beta . A:Expr, e:Expr -> Expr, B:Expr -> Expr, a:Expr |
  fresh x:Expr with x ∈ A in { ?e[x] ≡ ?e[x] : ?B[x] }, a ≡ a : A
  |- "lean:app"("lean:lam"(A, ^x.?e[x]), a) ≡ ?e[a] : ?B[a];
```

`fresh x` introduces a new variable for checking the body. The notation
`^x.` binds it. Applying the function to `a` substitutes `a` in both the
body `?e[a]` and its possibly dependent type `?B[a]`.

The `Lean` theory in this file has eleven core rules. `LeanExt` adds
three rules for local definitions in the same file. Other modules
handle [inductive types](../../../langdef/lean/LeanInductive.module),
[literals](../../../langdef/lean/LeanLiterals.module) and declarations.
The executable definition includes
[computation](../../../langdef/lean/LeanComputation.module),
[reduction](../../../langdef/lean/LeanReduction.module) and
[diagnostics](../../../langdef/lean/LeanDiagnostics.module).

## Try the HOL Light core

[HOLLogic.module](../../../langdef/hol_light/HOLLogic.module) contains a
compact `HOL` theory with rules such as `REFL`, `TRANS` and `EQ_MP`. It
defines connectives and axioms in separate sections. To compile the core
and check a recorded proof, run the following commands with a fresh output
filename.

```bash
./cetta --no-results --lang petta tools/compile_module.metta \
    --signature hol.tcalc.signature hol.tcalc \
    langdef/hol_light/HOLLogic.module HOL
./cetta --no-results --lang petta tools/check_hol_light.metta \
    hol.tcalc tests/hol_light/computed_kernel/small.txt
```

## What has been proved

The logic specifies which judgments hold. The computation rules describe
how to find a derivation. A soundness theorem connects the two.

[MeTTapedia](https://github.com/zariuq/MeTTapedia) contains a Lean proof
for a model of the core computation rules. For files that declare each
name once and refer only to earlier declarations, acceptance in the
model gives a derivation in the logic. Two rules concerning powers and
left shifts require explicit arithmetic witnesses in the model.

This result concerns successful derivations. It does not cover the
file reader, execution of the compiled program, every extension of the
rules or the reasons for rejection. Search may still miss a valid proof.

Explore [other language definitions](../../../langdef), try
[Garden.module](../../../examples/Garden.module) or return to the
[proof guide](../README.md).
