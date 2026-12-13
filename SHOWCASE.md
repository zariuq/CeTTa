# Typed proof search over dependent codomains in CeTTa Prime

Historical experiment: this page describes an earlier HE typing development
snapshot. Start with the [main README](README.md) and its
[tutorial index](README.md#tutorials-and-guides) for current PeTTa, HE and
Python usage. Active Prime exploration lives on
[`godelclaw/CeTTa`, branch `cetta-ours`](https://github.com/godelclaw/CeTTa/tree/cetta-ours).

The experimental Prime language combines dependent result types, refinement checks
and proof search. In Nil Geisweiller’s PLN example, the Deduction rule computes
its truth value inside the result type. The examples below exercise the native
implementation. The limits of the mathematical correspondence are listed below.

## What the demo shows

- **Functions in dependent result types.** `get-type (Deduction pP pQ pR pPQ pQR)` computes
  `(≞ (→ P R) (STV 0.6333… 0.7))` — the PLN formula executes in the codomain during typing.
- **Proof search = type inhabitation.** `search-first-inhabitant` searches for a term inhabiting a
  goal type and returns it *re-checked*, with the truth value computed in the type (Deduction,
  Modus Ponens, recursive evidential rules).
- **Checked Nat-refinement.** `check-type-refinements` runs declared `type-index-refinement`
  refinements: `(VecN String 2)` accepts, `(VecN String -1)` rejects. It checks declared
  index refinements only — it is NOT a well-formedness judgment (no universes, no binder-domain
  formation, no positivity).
- **Success-typing discipline with explicit edge tags.** Every consistency verdict names
  its reason (exact / structural / dynamic / top / meta-staging), composition takes the weakest
  child tag (a `?` child keeps the whole edge dynamic — no laundering by nesting), and only
  exact/structural edges are the checked search boundary: gradual acceptances can pass `check-type` but can
  never stand as inhabitants.
- **Effect-free type conversion.** Type-level grounded computation is capability-gated
  (`grounded_op_is_type_pure`): arithmetic and friends reduce; anything effectful or
  state-reading is refused with an honest `type-computation-inadmissible` reject, and the ops'
  declared types stage their term/type arguments so argument evaluation cannot run effects
  either. Marked user type-level functions run against a fuel-bounded snapshot (space effects
  contained and discarded) — a scoped experimental policy, not a proven purity judgment.
- **Three-valued honesty end to end.** accept / reject(reason) / unknown(reason); forward
  closure reports `fixpoint` only when one is reached (`resource-incomplete` /
  `rounds-exhausted` otherwise); deep searches report fuel exhaustion instead of a false no.
- **Language boundary.** Prime owns refinement checks and inhabitation search.
  The same operation names remain ordinary data in the `he`, `he-compat`,
  `extended` and `he-dtt` profiles of HE.

## Build and run

```sh
make BUILD=core ENABLE_LANG_PRIME=1
./cetta --lang prime showcase/nil_pln_dtt_exact_demo.metta
make BUILD=core ENABLE_LANG_PRIME=1 test-prime-typing-operations
```

The test target runs `tests/profile_prime_dtt_chainer_showcase.metta` for successful
derivations and `tests/profile_prime_dtt_adversarial.metta` for rejected proofs,
effect exclusion and incomplete searches.

The checks above describe this experiment. Current qualification is recorded
separately; see the [README test lanes](README.md#tests).

## Layout
- `src/he_typing.{c,h}` — consistency edges + composition algebra, checked normalization,
  refinement checking, inhabitant search, forward chaining. Hooks are weak-linked so
  standalone unit-test binaries (which link grounded.c without he_typing.c) still build.
- `src/grounded.{c,h}` — `grounded_op_is_type_pure` (the type-level capability, a positive
  list); the `src/space.c`/`src/eval.c` conversion paths gate on it.
- `src/runtime_prelude.c` declares the Prime typing operations and their argument types.
- `showcase/` — `nil_pln_core.metta` (a derived encoding of Nil's PLN constructor types — not
  an unchanged execution of his source tree) + `nil_pln_dtt_exact_demo.metta`.
- `he_typing_findings/` — the exploration reports that led here (historical, kept as-is; their
  vocabulary predates the current public interface).

## Honest boundary
- Executable evidence, not theoremhood: the final proof check re-uses this same C
  implementation. The **C↔Lean correspondence theorem is OPEN**; the existing Lean telescope
  model covers the earlier binder elaboration, not this module.
- This is dependent *elimination* plus checked refinements — not full DTT (no Σ/Id/ι formers,
  no universe discipline, no certificate generation).
- Backward search over a computed codomain with free truth-value variables is not handled
  (ground truth values work); deep evidential searches hit fuel and say so.
- The worktree is rebased on stabilized main and includes its all-profile directional `Atom`
  matching fix; the extension remains isolated to `Prime`.
