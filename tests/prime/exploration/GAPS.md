# Where the draft and the metatheory differ

Each entry gives a program, the result the metatheory predicts with the theorem that predicts it, and what the draft does. None of these programs is registered as a passing fixture, except where an entry names one. The fixtures in this directory contain only lines whose expected outputs follow from a named theorem. Entries that the draft now answers as predicted are listed, one line each, in the last section.

## 1. Refuting a conversion in the simple fragment

**Program** (with `(: Base (u 0))`):
```metta
!(type:eq (lam (f : (-> Base Base)) (lam (x : Base) (f (f x))))
          (lam (f : (-> Base Base)) (lam (x : Base) (f (f (f x))))))
```
and the same two numerals applied to `s` and `z`, with `(: s (-> Base Base))` and `(: z Base)`:
```metta
!(type:eq ((lam (f : (-> Base Base)) (lam (x : Base) (f (f x)))) s z)
          ((lam (f : (-> Base Base)) (lam (x : Base) (f (f (f x))))) s z))
```
- **Predicted:** refuted (`False`). Church 2 and 3 are not convertible, and the simple fragment's decision refutes them (`two_ne_three`). The decision is exact on the whole simple image (`towerDecision`, with `towerConv_iff_betaConv`).
- **Actual:**
  - the abstractions: `False`. `try` shows `(Refuted (not-convertible Presentation.TypedEquality.Normalization.not_equal_of_unrelated (assumes-completeness declared-constants)))`;
  - the applications to `s` and `z`: no answer, the query stays as written. `try` shows `(Undetermined (not-convertible))`.
- **Why:** the refutation of the abstractions cites `not_equal_of_unrelated` under the assumption `(assumes-completeness declared-constants)`, not the simple fragment's decision. Why the applied pair is not refuted is not traced. The theorem `regular_principal`, which an earlier account of the missing refutation cited, is no longer in the metatheory.
- **Direction of a fix:** recognise operands that lie in the simple image and refute there on the strength of `towerDecision`, which is exact there. This changes the kernel's refutation rule, so it is not done here.

## 2. Transport along the univalence identification of negation

**Program** (profile `identity-univalence`, with `Bool`, `true`, `false` and `(: not-equiv (equiv Bool Bool))`):
```metta
!(type:eq (id:eliminate (u 0) Bool (lam B (lam e B)) true Bool (ua Bool Bool not-equiv)) false)
```
- **Predicted:** transport along the negation identification sends `tt` to `ff` (`transport_boolNot_tt`), so a computing univalence makes the two sides equal.
- **Actual:** `False`. `try` shows `(Refuted (not-convertible Presentation.TypedEquality.Normalization.not_equal_of_unrelated (assumes-completeness declared-constants)))`.
- **Why:** the profile declares `ua` with no computation rule, so the transport is a stuck term, and definitional equality compares it with `false` as a neutral against a constructor.
- **Standing:** the refutation is right for this profile's definitional equality, but it is a statement about an axiom without computation, not about univalence. A `ua` with a computation rule would compute this transport.

## 3. The W8 loop: definitional unfolding at an abstract accessibility proof

**Programs:** `b/accessibility_code.metta` (the accessibility code) and `b/loop_and_curry.metta` §1–2 (the loop).
- **Predicted:**
  - with the step `loop := λx z. z x`, a definitional unfolding of the recursor has an instance with no normal form (`loop_no_normal_form`, `loop_cycle`);
  - in the candidate, whose recursive call takes the inverted accessibility proof, the typed term `rec P R (λx z. z x (ρ x)) a q` over a reflexive relation returns to the recursor at the same point after one unfolding and four β-steps (`Signature.loop_cycle`), has no normal form (`Signature.loop_no_normal_form`), and a budgeted weak-head checker is incomplete on it at every budget (`Signature.loop_whCheck_incomplete`, `PropInstance.loop_incomplete`), while the same checker without the unfolding stops at once (`PropInstance.loop_established`);
  - with the unfolding propositional, the loop's conversion problem is decided by β (`loop_carved_decided`). In the candidate it is decided too, negatively: the unfolding's recursive call carries `inv R a q a (ρ a)`, which is not convertible to `q`, so the loop is not convertible to its unfolding (`Signature.loop_inert_not_conv`, `PropInstance.loop_inert_not_conv`); in the strong variant they are convertible in one step (`PropInstance.loop_strong_conv`).
- **Actual:**
  - `acc` is expressible as an impredicative proposition code, `acc R a := all X. (all x. (all y. R y x → X y) → X x) → X a`, with its introduction and inversion as checked theorems (`CodeNames.Laws.intro_typed`, `inv_typed`), and with both controls: the empty relation is well founded (`accCode_of_wellFounded`) and a reflexive relation has no accessible point (`not_accCode_of_refl`);
  - `hol:define` of the definitional unfolding is `(Undetermined (hol:define-not-terminating (= (recd $R $F $x) ($F $x (lam b (recd $R $F b)))) (recd $R $F b) (admit-by set-solution coinductive)))`, naming the call `(recd $R $F b)`, and nothing is published;
  - with the recursor inert, `hol:eq` of the loop's call and its unfolding is `True`, by β.

  Both fixtures give their expected output.
- **Remaining:**
  - The candidate's proof-taking guard is not expressible at the MeTTa level. The decoder of codes is internal to native packages: `(type:formed (Holds p))` is `Undetermined (undeclared-type-form (Holds p))`, and the `hol:` layer's proofs are not terms. The fixtures therefore use the extrinsic guard of W8's calculus, accessibility and respect as premises of the unfolding axiom. So the candidate's loop, and its incompleteness at every budget, have no draft counterpart yet. A native accessibility code with a proof-taking recursor would give them one.
  - `hol:eq` decides the loop's problem only when the λs at the heads of its redexes carry their domains. Without them it is `Undetermined (cannot-synthesize-lambda)`.

## 5. Proposition codes over a universe

**Program:**
```metta
!(pf:theory &thy ((: Q (-> (u 0) prop))))
!(hol:formed &thy (all (u 0) (lam X (imp (Q X) (Q X)))))
!(pf:theorem &thy over-universe (all (u 0) (lam X (imp (Q X) (Q X)))) (pf:fix X (pf:assume h h)))
```
**The decoding rule.**
- The native package decodes `Holds (all@A P)` to `Pi A (Holds (P #0))`, and under the identity reading `Holds (eq@A x y)` to `Id A x y`, for every instance in view. The kernel computes with these rules without checking them.
- For `A = (u 0)` the left side is a type in `Sort 0` and the right side a type in `Sort 1`, so such a rule would let a function over all small types inhabit a type in `Sort 0`.
- The Lean candidate's consistency argument admits quantifier carriers only where the model reads them at the bottom level (`CodesRead`, `valid_all`).
- A decoding rule is generated only for a carrier the kernel checks to be in `Sort 0`. Over a universe the quantifier is introduced and eliminated by rule constants of the signature, `allI@(Sort (LevelConst 0))` and `allE@(Sort (LevelConst 0))`, which have no equation. `(try (hol:native-proof &thy over-universe))` is `Established`; its proof term applies `allI@(Sort (LevelConst 0))`, and its only rule decodes `imp`. The negative control is `w8/decoder_carriers.metta`, which gives its expected output.

**Remaining, not fixed:**
- `hol:formed` calls this proposition outside the simple fragment, `(Undetermined (hol:outside-simple-fragment (all (u 0) (lam X (imp (Q X) (Q X))))))`, while `pf:theorem` publishes `over-universe`, `pf:proves` answers `True` and `hol:proves` is `Established`: the signature's `all` is level-polymorphic. Under `--lang prime`, `set:formed` is not defined and stays as written.
- Whether `all` at a universe belongs in the set layer at all is a design question for the proposition layer, not a local fix.

## 6. Holes: an unbound variable narrows, an undeclared head waits

**Program:**
```metta
!(if $c 1 2)
!(if (?c) 1 2)
!(if (?c) (+ 1 1) 2)
```
- **Predicted:** a conditional whose condition is a hole is an indeterminate result that keeps both branches unevaluated (`Eval.iteIndet`). A determinate result is the result of every terminating completion (`determinate_of_eval`); an indeterminate one is not (`Refinement.indeterminate_outputs_differ`).
- **Actual:**
  - `(if (?c) 1 2)` and `(if (?c) (+ 1 1) 2)` stay as written, with the branch unevaluated, as predicted.
  - `(if $c 1 2)` gives `[1, 2]`. The variable is a logic variable, and the equations of `if` narrow it to `True` and to `False`: the answers of the two boolean completions, not an indeterminate result.
- **Standing:**
  - The fixtures encode a hole as a function symbol with no equation, applied to the variables in its scope (`t1/live_holes`). That encoding reproduces the metatheory's hole closures, including one hole reached twice under two environments (`HoleInstances.eval_program`), and fill-and-resume (`HoleInstances.resume_agrees`).
  - An unbound variable is not a hole in this sense.
  - The draft has no hole former that records its scope. The scope is written by hand, and a hole written without it cannot be filled by a term that mentions a bound variable. `Scoping.topLevel_resumption_differs` is the metatheory's form of that failure.

## 7. Fill-and-resume under lazy arguments

**Program:**
```metta
(= (?v) (?v))
!((lam x 5) (?v))
```
- **Predicted:** in the metatheory's call-by-value calculus, `(λx. 5) ⦇u⦈` evaluates to 5, which resumes to 5, while filling `u` with a divergent term gives a program with no result (`Divergence.resume_without_evaluation`, `Divergence.omega_diverges`). Resumption predicts only the completions that terminate.
- **Actual:** `5`. The draft demands a lambda's argument only where the body uses it, so the discarded argument never runs. Demanding it, as in `(+ (?v) 1)`, does not terminate: no answer within 60 seconds.
- **Standing:**
  - The metatheory does not model the draft's evaluation order. `determinate_of_eval`, `Eval.resume_of_eval_fill` and `Eval.eval_fill_iff_resume` are proved for call by value.
  - Under call by need more completions terminate, and the resumed answer is expected to be their answer too; that is not yet a theorem.
  - `t1/live_holes` uses only fillings that terminate under both orders.

## 8. Fill-and-resume with an effect

**Program** (each `!` is its own query):
```metta
!(bind! &counter (new-state 0))
(= (tick) (let $c (get-state &counter) (let $u (change-state! &counter (+ $c 1)) $c)))
!(pair (?e) (tick))
!(add-atom &self (= (?e) (tick)))
!(pair (?e) 0)
!(pair (?e) (tick))
```
- **Predicted**, in the metatheory's model of one counter threaded left to right:
  - the unfilled run gives `(pair hole 0)` and leaves the counter at 1;
  - resuming it runs the filler after that tick and gives `(pair 1 0)` (`Effects.eval_then_resume`);
  - the filled program gives `(pair 0 1)` (`Effects.fill_then_eval`), so the two disagree (`Effects.commutation_fails`);
  - a filler without effects agrees (`Effects.pure_filler_agrees`).
- **Actual:**
  - the unfilled run gives `(pair (?e) 0)`, and the filled program gives `(pair 0 1)`, as predicted;
  - the resumption `(pair (?e) 0)` gives `(pair 0 0)`, not `(pair 1 0)`. The first query's write stayed in its receipt, so the resumed filler starts from the ambient counter, 0;
  - with the filler `(= (?p) 5)`, the resumption and the filled program both give `(pair 5 0)`, as predicted.
- **Standing:**
  - The metatheory's conclusion holds in the draft: with an effectful filler, resuming is not running the filled program.
  - Its model of how the effects compose does not match the draft. The draft keeps a query's writes in a receipt unless a commit policy says otherwise, and the model has no receipts.
  - Resumption with receipts is T1's next step 4. It needs a theorem about which receipts a resumption may replay; no fixture asserts the resumed value until then.

## 9. Certificates need exact arithmetic

**Program:**
```metta
!(== (+ (/ 1 10) (/ 2 10)) (/ 3 10))
```
- **Predicted:** `True`. A coupling bound is checked in any linearly ordered field, and over the rationals its check is exact arithmetic (`CouplingBound`, `Coupling`); a marginal sum like this one must come out exact.
- **Actual:**
  - `False` by default: division of integers yields a float, with no warning;
  - `True` when `!(pragma! prefer-rationals True)` is the first query, or with the option `--prefer-rationals`;
  - rational literals such as `1/10` are exact either way.
- **Standing:** the `s10/` fixtures set the pragma and write every probability as a rational. A certificate check written without the pragma runs in floating point, where a valid certificate can be rejected.

## 10. Completion spaces need derivations as data

**Program** (a `pf:` theory with `A` and `D` in `prop`, and the axioms `axA1 : A`, `axA2 : A` and `pair : A → A → D`):
```metta
!(pf:theorem &thy merged (imp A D) (pf:assume h0 (pf:imp-elim (pf:imp-elim (pf:known pair) h0) h0)))
!(pf:proves &thy (pf:imp-elim (pf:imp-elim (pf:known pair) (pf:known axA1)) (pf:known axA2)) D)
```
- **Predicted:** the merged plan `pair(?A, ?A)` is sound, and `pair(axA1, axA2)` is not one of its completions, since a completion is a discharge of the plan's obligations (`merged_slots_lose_original`, `mem_completions_iff_discharge`).
- **Actual:** both lines check (`merged`, `True`). The proof layer can state that a plan, read as an implication from its obligations to its goal, is proved, and that applying it to proofs of the obligations proves the goal. It cannot state which derivation a proof is: proofs are checked, not compared or returned.
- **Standing:**
  - The `p/` fixtures keep completion spaces in the program half, where derivations are data (`p/method_slot`, lines 3–7), and use the proof layer only for plan soundness and completion by application.
  - A proof layer whose proofs are terms (cf. §3) would let the ITP half state facts about completion spaces.

## 11. A budget receipt names a reason, not a state

**Program** (run with `--fuel 50`):
```metta
(= (count $n) (if (== $n 0) done (count (- $n 1))))
!(count 500)
```
- **Predicted:** an incomplete run's receipt is the state it reached: `k + m` steps are `k` steps and then `m` more from the receipt (`runFor_add`), and a larger budget refines the verdict along the budget axis (`runFor_budgetRefines`, `verdict_budgetRefines`).
- **Actual:**
  - `(Incomplete fuel-exhausted)`, and the run exits 1; `(try (count 500))` gives the same verdict;
  - with `--fuel 5000` the query gives `[done]`, computed again from the start.

  The verdict names the reason and carries no state to continue from.
- **Standing:** `p/budgeted_search` and `bsvc/constraint_planning` implement the budget in the program: a step machine whose state is the receipt, as in `(Incomplete 36)` after 36 steps. Native resumable receipts would need the evaluator to return its state with the verdict.

## 16. Equality of two compound values leaves the compiled fast path

**Program:**
```metta
(= (count $n $acc)
   (if (== $n 0)
       $acc
       (count (- $n 1) (if (== (Pair $n 1) (Pair $n 1)) (+ $acc 1) $acc))))
!(count 4000 0)
```
- **Predicted:** `4000`. Equality is a relation between values: under call by need the fields of the two pairs are computed before they are compared.
- **Actual:** `[4000]`. The table gives the seconds of one whole process, start-up included (about 0.02), on the default route (three runs for each length) and with the compiled fast path off (`CETTA_PREPARED_PURE_REFERENCE=1`, one run).

  | Steps | Default route | Fast path off |
  |---|---|---|
  | 1,000 | 0.09 | 0.13 |
  | 2,000 | 0.20 to 0.24 | 0.27 |
  | 4,000 | 0.44 to 0.55 | 0.43 |
  | 20,000 | 7.8 to 8.4 | 2.9 |

  The same loop with an equality of two integers, `(== (+ $n 1) (+ $n 1))`, takes 0.07 to 0.09 seconds for 20,000 steps on the default route and 3.0 with the fast path off.
- **Why:** under call by need the compiled fast path holds a suspension as its syntax, so its structural equality would compare source text where a field is pending; that gave the `bad` of entry 12. It declines the equality of two compound values of one length whose head symbols do not differ (`prepared_pure_equality_reads_fields` in `src/prepared_pure_machine.c`), and the evaluator computes both values in full. The answer is right. At 20,000 steps the compound equality takes about a hundred times as long as the integer one, and the default route is slower than the fast path off. Earlier measurements of this loop gave 9.4 to 9.7 seconds at 4,000 steps and no answer within 60 seconds at 20,000; what changed since is not traced.
- **Direction of a fix:** compute the pending fields inside the machine and compare there. That is work on performance; `tests/prime/routes/need_value_view.metta` has to stay green through it.

## 20. Choice points a bounded observation does not take one at a time yet

**Program:**
```metta
(= (gen $t) (let $u (add-atom &self (made $t 1)) 1))
(= (gen $t) (let $u (add-atom &self (made $t 2)) 2))
(= (gen $t) (let $u (add-atom &self (made $t 3)) 3))
!(once (case (gen case) ((1 one) ($x other))))
!(once (chain (gen chain) $v (got $v)))
(fact a) (fact b) (fact c)
!(once (match &self (fact $f) (let $u (add-atom &self (made match $f)) $f)))
!(once (if (== (gen eq) 2) yes no))
(= foo (let $u (add-atom &self (made sym 1)) 1))
(= foo (let $u (add-atom &self (made sym 2)) 2))
!(once foo)
```
- **Predicted:** as in entry 17: `once` observes one answer, and the work after it never runs, so each query makes one write.
- **Actual:** the answers are right (`one`, `(got 1)`, `a`, `no`, `1`), the same on the default route, with the relational plans' reference evaluation and with `--fuel 1000000`. `(once foo)` makes one write, `(made sym 1)`, as predicted. The other four still run every alternative of the inner producer: three writes each for `case`, `chain` and the equality, and three template writes for `match`.
- **Why:** a bounded observation runs its expression on the evaluation stack, which takes the alternatives of equations, `let` and `let*` sources, `unify`, strict arguments evaluated to head form, tuples and choices one at a time (entry 17). The source of `case` and of `chain`, the templates of `match`, and a strict operand a primitive needs in normal form are still computed whole, by synchronous code inside one step.
- **Standing:** a defect against the operational contract for these constructs. Direction: one frame for each, consuming its source's values as the `let` frame does, with `case`'s positional fallback decided only once its source is exhausted.

## Closed on experimental (13 November 2026)

"Every route" means the default route, the relational plans' reference evaluation, `--fuel 1000000` and the compiled fast path off (`CETTA_PREPARED_PURE_REFERENCE=1`).

- **4. The W8 Curry candidate** (`b/loop_and_curry.metta` §3): predicted that the unguarded unfolding derives `falsum` as an assumption and that no closed proof of `falsum` exists with the accessibility premise (`curry_unguarded`, `CurryData.curry_falsum`, `guard_is_essential`, `PropInstance.guard_is_essential`); now as a definition it is `(Undetermined (hol:define-not-terminating …))` and `c = (c → falsum)` is `(Refuted (hol:define-no-set-solution … (equals-own-negation TowerInterpretation.equals_own_negation_no_setModel (relative truthCode impReads))))`, as an assumption `curry` checks in four steps, and with the premises the first step answers `False`.
- **12. A suspended computation has one view, its value:** `(dup (add (S Z) Z))` under two `dup` equations, bare, under `case` and under `unify`: predicted `[(S Z), (S Z)]`, `[one, one]`, `[matched, matched]` (`mixed_partial_steps`, `mixed_final_normal`, `addition_reaches`, `addition_normalForms`); now exactly these on every route, and `(same (S (add Z Z)))`, `(both (mkc))`, `(if (== (add (S Z) Z) (S Z)) ok bad)` and `(hd (Cons 1 (loop)))` answer `[(Pair (S Z) (S Z))]`, `[(Pair A A), (Pair B B)]`, `[ok]`, `[1]`. Gate: `tests/prime/routes/need_value_view.metta`.
- **13. A space stores a suspended argument:** `(store (+ 1 2))`, then `match` by a variable, by `==` and by `(fact 3)`, and `(store2 (S (superpose (A B))))`: predicted HE mode's `[()]`, `[3]`, `[True]`, `[found]`, `[(), ()]`, `[(got (S A) (S A)), (got (S B) (S B))]` (no theorem; `NativeEquationNeed` has no spaces); now exactly these on every route. The space holds `(fact 3)`, and `(fact (+ 1 2))` finds nothing.
- **14. A field that is never demanded:** `(take (S (S Z)) (nats Z))`, `(hd (Cons 1 (loop)))`, `(hd (mkc))`, each alone: predicted `(Cons Z (Cons (S Z) Nil))`, `1`, `1` on every route; now so, each in under 0.05 seconds.
- **15. A pending field inside a value with an unbound variable:** `(same (S (T $y (superpose (A B)))))`, bare and through `let`: predicted `(Pair (S (T $y A)) (S (T $y A)))` and `(Pair (S (T $y B)) (S (T $y B)))`; now exactly these two on every route, with no mixed pair.
- **17. A selection of more than one answer:** `(select 2 (gen))` over four writing equations, the writes, and `(select 2 (enats 0))`: predicted `[(1 2)]`, `[1, 2]`, `[(0 1)]` (`ScopedCommit.select_then_resume`, `run_once_eq_select`, `once_stops_before_losing_effect`); now so on every route. Gates: `contract/bounded_selection.metta`, `tests/prime/routes/bounded_selection_effects.metta`, `bounded_selection_stop.metta`.
- **18. A computed head's pending fields:** `(eqself ((route 1) (route 2)))` with a printing field: predicted `(forced 1)` and `(forced 2)` once each and `[True]`; now so on every route. Gate: `tests/prime/routes/strict_operand_sharing.metta`.
- **19. A source with no answer:** `(once (w))` and `(collapse (w))` over two printing sources that answer `(empty)`: predicted `a` and `b` once for each query; now so on every route. Gate: `tests/prime/routes/empty_source_once.metta`.
- **21. The `he-prime` binder syntax:** `(get-type (seedLookupFrog seedSam))` with `(: seedLookupFrog (-> (: $x SeedEntity) (SeedFrog $x)))`: golden `(SeedFrog seedSam)`; now `[(SeedFrog seedSam)]`, `try` `(Established ((SeedFrog seedSam)))`. The cases `dependent-binders`, `type-formation`, `dtt-typed-corpus` and `dtt-tutorial-ladder` of `tests/prime/crossdialect/cases.tsv`, run under Prime, give the HE-prime goldens line for line, the formation goldens included.
- **22. Overloaded symbols and schemes over arrows:** `(get-type (CachedWitness cachedFact))` with two declarations of `cachedFact`, and `(get-type (TutNatRecSyntax TutZ TutNatRecStepS (TutS TutZ)))` with the scheme `(-> $t (-> TutNat $t $t) TutNat $t)`: goldens `Type` and `TutNat`; now `[Type]` and `[TutNat]`, `try` `(Established (Type))` and `(Established (TutNat))`.
