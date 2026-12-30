# Basis Modules Beside CeTTa's Backend

This directory holds the small, composable GSLT `.module` definitions that
describe CeTTa's operational primitives, language words, spaces, cursors, and
zippers. Each theory states *what holds* in lockstep with proved mathematics in
`Mettapedia`, independently of any one execution strategy, and is checked
against CeTTa's C backend by live bag-comparing tests.

## 1. Execution Op-Codes (`lib/gslt_execution_contracts.metta`)

| Op-code | Basis Module | C Backend Functions (`file:line`) | Lean Law (`Mettapedia`) | Live Parity Test |
|---|---|---|---|---|
| `branch` | `Branch.module` (`Branch`, `BranchHE`, `BranchPeTTa2`) | `src/petta_search_machine.c:48649-48715`, `:50193`; `src/eval.c:119517-119779`; `src/prepared_pure_machine.c:8738,14966`; `src/open_equation_machine.c:4490,4883` | `GSLT/Compilation/BottomUp/OpenBranch.lean` (`compare_iff`, `safe_iff`) | `tests/langdef/basis/test_branch.metta`, `test_basis_selection.metta` |
| `sequence` | `Sequence.module` (`Sequence`, `SequenceHE`) | `src/petta_search_machine.c:48778-48858`, `:20146`; `src/eval.c:119780` (`let:120120`), `:120533` (`chain:120728`), `:53588` | `Languages/MeTTa/PeTTa/BetaInlining.lean` | `tests/langdef/basis/test_all_opcodes.metta`, `test_all_17_selected.metta` |
| `sequence-many` | `SequenceMany.module` (`SequenceMany`, `SequenceManyHE`) | `src/petta_search_machine.c:48860-49015`; `src/eval.c:119796`; `src/prepared_pure_machine.c:8850`; `src/open_equation_machine.c:4369,4794` | `Languages/MeTTa/PeTTa/DeclarativeSpec.lean` | `tests/langdef/basis/test_all_opcodes.metta`, `test_all_17_selected.metta` |
| `sequence-first` | `SequenceFirst.module` (`prog1`, PeTTa) | `src/petta_search_machine.c:49407-49430` (`cetta_control_operation_series_result`); `src/petta_semantics.c:45,5076` | `Languages/MeTTa/PeTTa/DeclarativeSpec.lean` | `tests/langdef/basis/test_all_opcodes.metta`, `test_all_17_selected.metta` |
| `sequence-last` | `SequenceLast.module` (`progn`, PeTTa) | `src/petta_search_machine.c:49407-49430`; `src/petta_semantics.c:45,5076`; `src/open_equation_machine.c:3679` | `Languages/MeTTa/PeTTa/DeclarativeSpec.lean` | `tests/langdef/basis/test_all_opcodes.metta`, `test_all_17_selected.metta` |
| `ordered-choice` | `OrderedChoice.module` (`superpose`) | `src/petta_search_machine.c:47830-47875`, `:21273,30845,31495`; `src/eval.c:118273` (`:118334`); `src/open_equation_machine.c:3548,3570,4953` | `Languages/MeTTa/PeTTa/BetaInliningSuperpose.lean` | `tests/langdef/basis/test_all_opcodes.metta`, `test_basis_selection.metta` |
| `collect` | `Collect.module` + `Listing.module` (`collapse`) | `src/petta_search_machine.c:47971-47981`, `:20576,31260`; `src/eval.c:118439`; `src/prepared_pure_machine.c:8872`; `src/open_equation_machine.c:3544,3571,4954` | `GSLT/Core/RegionQueries.lean`, `GSLT/Compilation/BottomUp/CursorObservations.lean` (`collection`) | `tests/langdef/basis/test_once_collect_syntax.metta`, `test_all_17_selected.metta` |
| `first-success` | `FirstSuccess.module` (`once`) | `src/petta_search_machine.c:47930-47942`, `:20999,50516`; `src/eval.c:120800` (`:120845-121265`); `src/open_equation_machine.c:3545,3572,4955` | `Machines/Cursor/FirstDemand.lean` (`First.moves`), `CursorObservations.lean` (`first_answer`) | `tests/langdef/basis/test_once_collect_syntax.metta`, `test_basis_selection.metta` |
| `failure` | `Failure.module` (`empty`) | `src/petta_search_machine.c:47927-47928`; `src/eval.c:984,101923`; `src/prepared_pure_machine.c:5279`; `src/open_equation_machine.c:4364,4879,4956` | `GSLT/Compilation/CanonicalHornSemantics.lean` | `tests/langdef/basis/test_all_opcodes.metta`, `test_all_17_selected.metta` |
| `match-branches` | `MatchBranches.module` (`case`, `switch`) | `src/petta_search_machine.c:48623-48636`, `:42718,40538,40568`; `src/eval.c:117378-118270` (`case:117616`, `switch:117918`, `:12404`); `src/open_equation_machine.c:4958,4964` | `Machines/Cursor/FirstDemand.lean` (`peek_dispatch`) | `tests/langdef/basis/test_basis_selection.metta`, `test_basis_engine_parity.metta` |
| `return-value` | `ReturnValue.module` (implicit value) | `src/petta_search_machine.c:47164-47169`, `:15063`; `src/eval.c:26304,102085`; `src/prepared_pure_machine.c:5142,8103,15701` | `GSLT/Compilation/CanonicalHornSemantics.lean` | `tests/langdef/basis/test_all_opcodes.metta`, `test_all_17_selected.metta` |
| `return-scope` | `ReturnScope.module` (`function` / `return`) | `src/petta_search_machine.c:47577-47599`, `:3572`; `src/eval.c:121266-121388`, `:53534-53580` (`petta_eval_function`), `:121364` (`he_minimal_run`) *(see §4.1)* | `GSLT/Compilation/BottomUp/PortMatching.lean` | `tests/langdef/basis/test_all_opcodes.metta`, `test_he_minimal.metta` |
| `force` | `Force.module` + `Evaluation.module` (`eval`) | `src/petta_search_machine.c:49208-49256`, `:53407`; `src/eval.c:125814-125950`; `src/prepared_pure_machine.c:8247,8721,14955` | `Languages/MeTTa/PeTTa/DeclarativeSpec.lean` | `tests/langdef/basis/test_all_opcodes.metta`, `test_outside.metta` |
| `invoke` | `Invoke.module` + `Expressions.module` | `src/petta_search_machine.c:45667`, `:47791`, `:44189`; `src/eval.c:101682`; `src/prepared_pure_machine.c:5461,8239,15730`; `src/open_equation_machine.c:1858,2245,3089` | `Languages/MeTTa/PeTTa/QuietHeads.lean` (`partial_iff_wait`) | `tests/langdef/basis/test_all_opcodes.metta`, `test_all_17_selected.metta` |
| `dispatch` | `Dispatch.module` (`reduce`, PeTTa) | `src/petta_search_machine.c:49208-49256`, `:53407`; `src/eval.c:116442-116465`; `src/open_equation_machine.c:4172` | `Languages/MeTTa/PeTTa/DeclarativeSpec.lean` | `tests/langdef/basis/test_all_opcodes.metta`, `test_all_17_selected.metta` |
| `construct` | `Construct.module` (data expr / `data`) | `src/petta_search_machine.c:47377-47399`, `:47644-47692`; `src/prepared_pure_machine.c:5144,8104,15730` | `GSLT/Compilation/CanonicalHornSemantics.lean` | `tests/langdef/basis/test_all_opcodes.metta`, `test_all_17_selected.metta` |
| `handle` | `Handle.module` + `Errors.module` (`catch`) | `src/petta_search_machine.c:49269-49297`, `:17877,50910,17760`; `src/eval.c:116442-116465`, `:4001` (`petta_eval_raise`) | `Languages/MeTTa/PeTTa/QuietCalls.lean` | `tests/langdef/basis/test_wrong.metta`, `test_outside.metta` |
| `scoped-commit` | *No language module* (`cut`, PeTTa) | `src/petta_search_machine.c:49396-49404`, `:51235` (`petta_choice_drop`); `src/open_equation_machine.c:4381,4957` | *Non-language operational search-tree cut (not an algebraic judgment)* | `tests/langdef/basis/test_basis_selection.metta` (`basis:verify-table`) |

## 2. Spaces, States, Atomic Commits, Cursors, and Zippers

| Basis Module / Theory | Scope | C Backend Functions (`file:line`) | Lean Law (`Mettapedia`) | Live Parity Test |
|---|---|---|---|---|
| `Spaces.module` (`SpacesOf`, `StateOf`, `AddAtomsOf`, `TransactionOf`) | `match`, `add-atom`, `remove-atom`, `add-reduct`, `add-atoms`, `get-atoms`, `new-space`, `get-state`, `change-state!`, `transaction` | `src/eval.c:114892` (`metta_storage_dispatch`), `:45756`, `:14058-14215`, `:55449` (`handle_match`), `:118904` (`metta_state_dispatch`), `:85144,85888,86428` (`petta_eval_transaction_*`); `src/petta_search_machine.c:17018,20867,50550` | `Languages/MeTTa/SpaceKindEngine.lean` | `tests/langdef/basis/test_goal8_9_phase2.metta`, `test_outside.metta`, `test_basis_engine_parity.metta` |
| `SpaceCommit.module` (`SpaceCommit`, `SpaceCommitHE`) | Atomic `read`/`take`/`absent`/`make` commits, persistent writes across failure, `Once` cut | `src/eval.c:45547`; `src/transform_core.c:7572` (`tf_commit`), `:9351,9399,9603,11022,11089`; `src/transform_tcalc.c:1045,1370`; `src/space.c:21794` (`space_admits_firing`); `src/petta_search_machine.c:21008-21056` | `Languages/ProcessCalculi/OccurrenceCommits/Independence.lean`, `GSLT/Core/RegionQueries.lean` | `tests/langdef/basis/test_goal4.metta`, `test_basis_engine_parity.metta` |
| `Cursor.module` · `PollingOf` | Pull protocol (`Progress`/`Item`/`Exhausted`/`Failed`), `First`/`All` demand, poll counts, `no_false_absence` | `src/space_match_backend.h:29-38` (`SpaceOccurrenceCursorStep`); `src/space.c:6993,7049,7072`; `src/space_match_backend.c:12820-12990` (`space_query_cursor_step_with_budget`); `native/tcalc/tcalc_find.h:16-94`; `native/tcalc/tcalc_core.c:2533,5167` | `Machines/Cursor/Polling.lean`, `GSLT/Compilation/BottomUp/CursorObservations.lean` | `tests/langdef/basis/test_cursor_zipper.metta`, `test_basis_engine_parity.metta` |
| `Cursor.module` · `PollingOccurrencesOf` & `PollingFusedOf` | Counted-key occurrence expansion `(key, ordinal)` (`Seek`/`Send`, 5 polls on `x*3`) and fused opening-visit expansion (`FSeek`/`FSend`, 4 polls `0,1,2,END`) | `native/tcalc/tcalc_core.c:2416-2437,2503-2508,5774-5832` (`View.copy` $O(1)$ ordinal table & `loose_copy`), `:2464-2481` (`cand_ground`), `:2533-2548` (`cand_visit`); `src/mork_space_bridge_runtime.c:366` + `src/space_match_backend.c:10700` (counted PathMap bridge) | `Machines/Cursor/PollingOccurrences.lean`, `PollingFused.lean` (`lift`, `split_price`, `screened`, `first`), `PollingFusedRanks.lean` (`Ranks.indexed`, `Ranks.prices`) | `tests/langdef/basis/test_cursor_zipper.metta`, `test_basis_engine_parity.metta`, `make test-tcalc-proof-frontier` |
| `Cursor.module` · `PollingProductOf` & `PollingProductSelectOf` | Lazy Cartesian pair cursor (`Outer`/`Inner`) and filter-before-cut selection (`keepPair`, rejected items become `PProg` preserving residual & late faults) | `native/tcalc/tcalc_core.c:5014-5209` (`open_probe`, `offer_atom`, `offer_view`, `plan_unify`, `plan_step`, `plan_go`); `src/transform_core.c:3065,3288,3457`; `src/space_match_backend.c:12820-12990` | `Machines/Cursor/PollingProduct.lean`, `PollingFusedSelection.lean` (`Reads.first_selected_iff`) | `tests/langdef/basis/test_cursor_zipper.metta`, `test_basis_engine_parity.metta` |
| `Cursor.module` · `SpacePlanOf` | `BagLaws` vs `LogLaws`, `engineCarries`, `BagPlan`/`SetPlan`/`OrderedMapPlan(Refuse\|Replace)`/`UnorderedMapPlan`, log vs swap erase | `src/space.h:222-283`, `src/space.c:16416-16435` (`space_kind_plans`), `:10804-10854` (`space_closes_up`, `space_occurrences_erase`), `:21567,21687,21794,26902,26918`; `src/space_match_backend.c:10645-10787` (`space_engine_carries`) | `Languages/MeTTa/SpaceKindEngine.lean`, `TypedSpacePlan.lean`, `TypedSpacePlanMap.lean` | `tests/langdef/basis/test_cursor_zipper.metta`, `test_basis_engine_parity.metta` |
| `Zipper.module` · `TrieZipperOf` & `TriePollingOf` | Byte-indexed Huet trie zipper (`descendByte`/`ascendStep`/`rebuild`/`currentPath`) + depth-first polling (`focusAt` vs `continueAt`, `2*nodes` polls) | **MORK/PathMap bridge:** `src/mork_space_bridge_runtime.c` (`cetta_mork_bridge_cursor_*`), `src/library.c:9282-9674`; **CHAMP trie:** `native/tcalc/tcalc_trie.c:441-463` (`trie_seek`), `:466-487` (`trie_next`) *(5-bit map cursor; no parent crumbs)* | `OSLF/PathMap/Trie/HuetZipper.lean`, `ZipperPolling.lean`, `ZipperPollingHuet.lean`, `ZipperPollingSpace.lean` | `tests/langdef/basis/test_cursor_zipper.metta`, `test_basis_engine_parity.metta` |
| `Zipper.module` · `TrieGapOf` | Negative gap observations `[lo, hi)`, productive `hasStoredVal`, `trieUnique`, phantom rejection | *No C implementation yet* (`src/space_path_index.c:309` `path_gap` is an LRU cache-eviction interval, not a trie gap footprint; `trie_seek` does not record negative footprints) | `Machines/Cursor/GapObservation.lean` (`nodeGap_seekChild`, `run_eq_of_valid`, `Controls.phantom`) | `tests/langdef/basis/test_cursor_zipper.metta` |
| `Zipper.module` · `ProductPolicy*` & `ProductMeasureOf` | Stitched MORK product zipper (`Tuples` vs `Prefixes` with strict `m < n`) + affine count monoid (`Summary`, `checkedApplyCap`) | `src/mork_space_bridge_runtime.h:269-364` (`cetta_mork_bridge_product_cursor_*`), `src/library.c:9676-10025` (`focus_factor`, `factor_count`, `next_val`, `val_count`) | `Languages/ProcessCalculi/MORK/BridgeProductLanguage.lean`, `BridgeProductMeasure.lean` | `tests/langdef/basis/test_cursor_zipper.metta`, `test_basis_engine_parity.metta` |
| `Zipper.module` · `AtomZipperOf` | Huet one-hole atom zipper (`descendChild`/`ascendAtom`/`replaceFocus`/`rebuildAtom`) | *No Huet `AtomCrumb` zipper in C* (CeTTa traverses `Atom` trees with index stacks / `AtomDeepCopySession`) | `Languages/ProcessCalculi/MORK/AtomZipper.lean` | `tests/langdef/basis/test_cursor_zipper.metta` |

## 3. Language Composition Modules

- **Core values, numbers, floats, strings, lists, sorting, types, errors, unknowns:** `ValueCore.module`, `Patterns.module`, `Quoting.module`, `Numbers.module`, `ArithmeticExt.module`, `Floats.module`, `MathConsts.module`, `MathFuncs.module`, `TruthOps.module`, `LogicOps.module`, `Lists.module`, `ListHigherOrder.module`, `Sorting.module`, `Repr.module`, `Text.module`, `StreamOps.module`, `BoundedStream.module`, `Lambda.module`, `TypeOf.module`, `Types.module`, `Wrong.module`, `Errors.module`, `Ends.module`, `Unknowns.module`, `UnknownsExt.module`, `Outside.module`, `Testing.module`, `PlainWords.module`, `ExtraOps.module`, `HostRuntime.module`, `TypedSpaces.module`, `BindState.module`, `EvalSpaces.module`.
- **Composed dialect languages:** `PeTTa.module` (`PeTTa`, `PeTTaWithIntegers`), `Host.module` (`Host`, `HostWithFloats`), `HE.module` (`HE`, `HEWithoutQuote`).
- **Higher-order checked calls (`Types.ArrowGuardsOf`, aligned with `Languages/MeTTa/PeTTa/PartialTypeResiduals.lean` `residuals_split` / `invocation_from_saved`):** extends `CheckedCallsCoreOf` and `HeldTypesOf` for functions whose declared signature returns an arrow type `(-> a1 ... ak out)`, polymorphic signatures, and open operands:
  - *Where it matters:* `(: add-to (-> Number (-> Number Number))) (= (add-to $k) (|-> ($x) (+ $k $x)))` — `(add-to 7)` returns a guarded closure `Guarded(Closure, [(-> Number Number)])`, so `((add-to 7) 2)` yields `9`, `(get-type (add-to 7))` yields `(-> Number Number)`, and `((add-to 7) "bad")` fails before running the body. Likewise, `(: cur (-> Number (-> Number Number))) (= (cur $x) (+ $x))` wraps the returned partial `(+ 1)` so `((cur 1) 2)` yields `3`, and open operand calls such as `(: part-open (-> PartBox PartBox %Undefined%))` enumerate every alpha-distinct instantiation of `(part-box $free)`.
  - *Where it does not matter:* `(: dbl (-> Number Number)) (= (dbl $x) (+ $x $x))` — a monomorphic signature with no arrow result and ground operands takes `CheckedInputGroundMono` and `CheckedOutputPlain` directly (`once accepts`, `once agrees`), adding no wrapper value and unfolding identically for Relay.
- **Non-unifying equality on unknowns (`Floats.NumEqualVarOf`):** extends `Floats.NumEqualOf` with `isEqVar` over `UnknownsExt.isUnknown` so `(== $x 2)` and `(== $x $y)` answer `False` without unifying `$x` or `$y`, while `(== $x $x)`, `(== 1 1.0)`, and `(== (f 1 $x) (f 1.0 $x))` answer `True`.
- **HE's own modules:** `HEAtoms.module` (atoms, and which expressions are values), `HENumbers.module` (arithmetic), `HEMatching.module` (when atoms are equal, and when they can be made equal), `HETypes.module` (the types of an atom), `HEValues.module` (the value of an atom where a type is asked for), `HEWords.module` (the words), `HEMinimal.module` (the instructions), `HELibrary.module` (names of HE's library that have a type and are data here). `Keeping.module` is for `HEWithoutQuote`: PeTTa's calls, except that what has no meaning stays as it is.
- **Structural selection & theory equality:** `basis_match.metta`, `basis_select.metta`.

## 4. Audited C Backend Divergences & Duplicated Laws

Every difference found between a basis module and CeTTa's C backend is recorded below with which side is right:

1. **Duplicated fallback for `function`/`return` (`src/eval.c`) and dialect policy distinction:**
   - PeTTa (`ReturnScope.module` and `petta_eval_function` at `src/eval.c:53537`) emits an **empty bag** on `(function (empty))`; HE (`HEMinimal.module` and `he_minimal_run` via `metta_function_dispatch` at `:121350-121366`) intentionally returns a `NoReturn` error (open detail: the HE reference puts the body `(Error (empty) NoReturn)` while CeTTa puts the whole call `(Error (function (empty)) NoReturn)`).
   - `metta_call_impl_core` calls `metta_function_dispatch` at `:125161` and returns immediately when handled, so normal 1-operand calls follow their respective dialect policies; the later inlined block at `:125525-125529` (directly below *"A body without an answer gives none"*) is a divergent source-level fallback duplicate rather than a demonstrated reachable PeTTa path.
2. **Fault collapse in `src/space_match_scan.h` (resolved):**
   - Previously `space_match_scan_step` collapsed all three distinct cursor failures (`INVALIDATED`, `CAPACITY`, `INCOMPLETE`) onto `SPACE_MATCH_SCAN_INVALIDATED`.
   - **Resolution:** `SpaceMatchScanStep` now separates `SPACE_MATCH_SCAN_INVALIDATED`, `SPACE_MATCH_SCAN_CAPACITY`, and `SPACE_MATCH_SCAN_INCOMPLETE` with one shared `space_match_scan_incompletion` mapping (`src/space_match_scan.h`, `src/space_match_scan.c`, `src/eval.c`, `src/petta_search_machine.c`, `src/tmetta_vm.c`), matching `Cursor.PollingOf`, `SpaceOccurrenceCursorStep`, and `Machines/Cursor/Polling.lean` (`Polling.FailureViews.one_code_iff`). Verified by `tests/test_space_match_scan_causes.c` and `make test-space-source-cursor`.
3. **Verbatim duplicated control dispatch in `src/eval.c`:**
   - `handle`/`dispatch` (`:116442-116465` and `:124323-124344`), `superpose`/`collapse` (`:118334-118550` and `:124691-124848`), and `chain` (`:120533-120780` and `:125175-125430`) appear twice in `src/eval.c`. One dispatcher should own each law.
4. **Duplicated map-key admission in `src/space.c` (resolved):**
   - Previously `space_map_admit`, `space_admits_firing`, and `space_replace_map_admits` each re-implemented the `HELD` / `REPLACE` / `REFUSE -> DuplicateKey` decision tree.
   - **Resolution:** Unified into one `static inline` helper `space_map_decide_key` (`src/space.c`) shared by all three callers, preserving `tests/petta/map_space.metta`, `tests/petta/transform_write_faults.metta`, and `tests/langdef/basis/test_basis_engine_parity.metta` with no instruction regression (`-0.09%` on 3,000 inserts + 3,000 replacements).
5. **Map `Refuse` error vs store-state projection (`Cursor.SpacePlanOf` vs `src/space.c:21705-21710`):**
   - On a conflicting key under `MapRefuse`, `SpacePlanOf` captures only the store-state invariant (store unchanged: `DNil`), whereas C additionally distinguishes silent `HELD` (same atom/alpha-variant) from raising `(Error ... DuplicateKey)` on a different atom with the same key.
   - **Verdict:** C is right for observable error reporting; `SpacePlanOf` states the store-state projection.
6. **`engineCarries` vs C `native_only` restriction (`src/space_match_backend.c:10785-10786`):**
   - `SpacePlanOf` admits `SetPlan` over any `BagLaws` engine (matching `SpaceKindEngine.set_instance`); C currently requires `!plan->native_only || !space_engine_uses_pathmap(engine)`, rejecting `SPACE_KIND_SET` and `SPACE_KIND_PRIORITY` on PathMap/MORK bridges.
   - **Verdict:** `SpacePlanOf` and `SpaceKindEngine.lean` state the true semantic law; C's `native_only` guard is a current bridge implementation boundary.
7. **`tcalc_trie.c` vs `Zipper.TriePollingOf` & `tcalc_core.c` vs `Cursor.PollingOccurrencesOf`:**
   - `native/tcalc/tcalc_trie.c` implements a 5-bit CHAMP map (`trie_seek:441`, `trie_next:466`), where `trie_next` loops internally over descent/ascent steps rather than exposing one `ZProg` reply per node.
   - `tcalc_core.c:2533-2548` (`cand_visit`) counts occurrence ordinals upward (`0 .. copies-1`) on a preopened entry (`x * 3` emits `0, 1, 2, END` = 4 transitions), whereas `Cursor.PollingOccurrencesOf` wraps a primary-key pull cursor and charges `Progress` for the primary seek plus `2, 1, 0, END` = 5 logical polls. Both produce identical `All`-mode bag/row projections, while `First`-mode stream observation and logical vs. physical poll charges remain distinct layers.
   - Byte-indexed Huet trie navigation (`mork_zipper_*`) and stitched product zippers (`mork_product_zipper_*`) live in `src/mork_space_bridge_runtime.c`.
8. **PeTTa vs HE `remove-atom` (`Spaces.module` vs `src/eval.c:14058-14215`):**
   - PeTTa removes all matching copies and returns `True`/`False` (`Spaces.module`); HE removes one copy and returns `()` (`HEWords.module`). Both are intentional dialect definitions.

## 5. Judgments That Only a Run Answers

A definition leaves open what only a run knows: whether a variable has a value, what a space holds, what is printed. Such a judgment is declared and has no inference. `lib/gslt/petta/outside.metta` answers those of `PeTTa.module`, and `lib/gslt/petta/outside_he.metta` those of `HE()`. Where a definition runs in Relay, `lib/gslt/petta/outside_in_relay.metta` answers what both languages ask, and `outside_he_in_relay.metta` and `outside_petta_in_relay.metta` beside it what one of them asks:

| Judgment of `HE()` | It says that |
|---|---|
| `isUnknown(a)` | the atom `a` is a variable that has no value yet (the same question as in `UnknownsExt.module`) |
| `unknown((Nil)) -> x` | `x` is a new variable (`Unknowns.module`) |
| `equation(here, ts) -> (ps, b)` | the space `here` has the equation `(= ps b)`, with new variables. One of which the run sees that the call `ts` does not meet `ps` can be left out |
| `declarations(here, a) -> ts` | `ts` are the types `t` of all `(: a t)` in the space, in their order |
| `supertypes(here, t) -> us` | `us` are the types `u` of all `(:< t u)` in the space, in their order |
| `isSpace(a)` | `a` is a space |
| `isModule(a)` | `a` is the program `&self` or a module: a space that has HE's library too |
| `atomOf(s, p) -> a` | the space `s` has the atom `a`, with new variables. One of which the run sees that it does not meet `p` can be left out |
| `heldIn(s) -> a` | the space `s` has the atom `a` |
| `added(s, a)` | the space `s` has `a` once more from now on |
| `taken(s, a)` | the space `s` has `a` once less from now on, up to the names of variables; it is no error if it had none |
| `freshSpace((Nil)) -> s` | `s` is a new space without atoms |
| `bound(n, a)` | the name `n` stands for `a` in every atom that is read from now on |
| `stateMade(a, t) -> s` | `s` is a new state that holds `a`, for values of the type `t` |
| `stateType(s) -> t` | the state `s` is for values of the type `t` |
| `stateRead(s) -> a` | the state `s` holds `a` |
| `stateChanged(s, a)` | the state `s` holds `a` from now on |
| `printed(a)`, `traced(a)` | `a` is printed, for `println!` and for `trace!` |
| `floatOf(w, f) -> g` | `g` is the value of the function `w` at the float `f`, for `sin-math`, `cos-math`, `tan-math`, `asin-math`, `acos-math`, `atan-math`, and for `log-math` the natural logarithm |
| `termRepr(a) -> x` | `x` is the atom `a` as text (`Repr.module`) |
| `textFormat(x, as) -> y` | `y` is the text `x` with an atom of `as` in the place of each `{}` (`PlainWords.module`) |
| `alphaSame(a, b)` | `a` is `b` up to the names of variables (`PlainWords.module`) |
| `sealedExcept(xs, a) -> b` | `b` is `a` with new variables in the place of all but `xs` |
| `spelled(w) -> x` | `x` is the word `w` as text |
| `saying(w, a) -> x` | `x` is the symbol that is spelled like the word `w` and the atom `a` after it, as some errors of HE are |
| `textParse(x) -> a` | `a` is the atom that the text `x` stands for (the same question as in `Text.module`); there is none if `x` is not one atom |
| `inOrder(xs) -> ys` | `ys` are the texts `xs` in the order of their characters |
| `report(es, gs, ms, xs) -> x` | `x` is what a test says that expects `es` and gets `gs`: `ms` are missing and `xs` are too many |
