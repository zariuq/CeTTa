; =============================================================================
; MeTTa-IL (= GSLT-IL) Junk & Provably Inane Language Zoo
; Pure-MeTTa Adversarial Stress Suite & Runnable Specimen Catalogue
;
; Run with:
;   ulimit -v 25165824 && ./runtime/cetta-w10integrated --no-results --lang petta --profile extended tests/metta_il/junk_zoo/run_junk_zoo.metta
; =============================================================================

!(import! &self "../../../lib/metta_il.metta")

; =============================================================================
; Lightweight Reporting Harness (Pure MeTTa, Zero Python)
; =============================================================================

!(bind! &zoo-stats (new-space))
!(add-atom &zoo-stats (verified 0))
!(add-atom &zoo-stats (loopholes 0))
!(add-atom &zoo-stats (unexpected 0))

(= (zoo:inc $key)
   (let* (($cur (car-atom (collapse (match &zoo-stats ($key $n) $n))))
          ($next (+ $cur 1))
          ($_1 (remove-atom &zoo-stats ($key $cur)))
          ($_2 (add-atom &zoo-stats ($key $next))))
     $next))

(= (zoo:verified $id $detail)
   (let $_ (zoo:inc verified)
     (println! (VERIFIED $id $detail))))

(= (zoo:loophole $id $detail)
   (let $_ (zoo:inc loopholes)
     (println! (LOOPHOLE $id $detail))))

(= (zoo:unexpected $id $detail)
   (let $_ (zoo:inc unexpected)
     (println! (UNEXPECTED $id $detail))))

(= (zoo:check $id $cond $detail)
   (if (== $cond True)
       (zoo:verified $id $detail)
       (zoo:unexpected $id $detail)))

(= (zoo:report-head $prog)
   (if (mil-core:has-head $prog MilErrorV1)
       (ModuleError (mil:unary-payload $prog))
       (if (mil-core:has-head $prog MilProgramV1)
           (let (MilAdmitReportV1 (MilAdmitSummaryV1 $st $ov $cnts $grds) $entries)
                (mil:admit-report $prog)
             (Report (status $st) (overall $ov) (guards $grds)))
           (Other $prog))))

(= (zoo:admit-status $prog)
   (if (mil-core:has-head $prog MilErrorV1)
       ModuleError
       (if (mil-core:has-head $prog MilProgramV1)
           (let (MilAdmitReportV1 (MilAdmitSummaryV1 $st $ov $cnts $grds) $entries)
                (mil:admit-report $prog)
             $st)
           Unknown)))

(= (zoo:admit-region $prog)
   (if (mil-core:has-head $prog MilProgramV1)
       (let (MilAdmitReportV1 (MilAdmitSummaryV1 $st $ov $cnts $grds) $entries)
            (mil:admit-report $prog)
         $ov)
       None))

(= (zoo:admit-counts $prog)
   (if (mil-core:has-head $prog MilProgramV1)
       (let (MilAdmitReportV1 (MilAdmitSummaryV1 $st $ov $cnts $grds) $entries)
            (mil:admit-report $prog)
         $cnts)
       ()))

(= (zoo:result-lane $res)
   (if (mil-core:has-head $res MilCompleteV1)
       (mil-svc:find-stat lane (cdr-atom (mil-core:tuple-nth 1 (cdr-atom $res))) none)
       (if (mil-core:has-head $res MilPendingV1)
           (mil-svc:find-stat lane (cdr-atom (mil-core:tuple-nth 2 (cdr-atom $res))) none)
           none)))

(= (zoo:has-entry-inv? $entries $tag)
   (if (not (mil-core:is-nonempty-expr $entries)) False
       (let ($e $rest) (decons-atom $entries)
         (let (MilAdmitEntryV1 $n $k $r $invs $why) $e
           (if (mil-admit:contains-any-head? ($tag) $invs)
               True
               (zoo:has-entry-inv? $rest $tag))))))

(= (zoo:has-inv? $prog $tag)
   (if (mil-core:has-head $prog MilProgramV1)
       (let (MilAdmitReportV1 $sum $entries) (mil:admit-report $prog)
         (zoo:has-entry-inv? $entries $tag))
       False))

!(println! "=========================================================================")
!(println! "   MeTTa-IL (= GSLT-IL) JUNK & PROVABLY INANE LANGUAGE ZOO (12 SPECIMENS)")
!(println! "=========================================================================")

; =============================================================================
; CATEGORY A: Provably Inconsistent / Unsound / Refused Combos
; =============================================================================
!(println! "")
!(println! "=== CATEGORY A: Provably Inconsistent / Unsound / Refused Combos ===")

; -----------------------------------------------------------------------------
; Specimen 1: The Liar's Dictionary (liar.module + inline MeTTa-IL)
;   truth(x) :- not truth(x)
;   Theorem: CanonicalHOPrint.unstratified_not_no_consistent_model
; -----------------------------------------------------------------------------
!(println! "--- [1] The Liar's Dictionary ---")
!(let* (($m-self (mil:load-module "tests/metta_il/junk_zoo/liar.module" "Liar" LNil))
        ($m-2cyc (mil:load-module "tests/metta_il/junk_zoo/liar.module" "PingPongLiar" LNil))
        ($m-rw   (mil:load-module "tests/metta_il/junk_zoo/liar.module" "RewriteLiar" LNil))
        ($inline-self (mil:compile
                        ((mil:clause Paradox ((x Entry))
                           ((mil:not-query truth (x)))
                           (mil:query truth (x))))
                        ()))
        ($inline-2cyc (mil:compile
                        ((mil:clause FrontSays ((x Entry))
                           ((mil:not-query back (x)))
                           (mil:query front (x)))
                         (mil:clause BackSays ((x Entry))
                           ((mil:query front (x)))
                           (mil:query back (x))))
                        ()))
        ($inline-mixed (mil:compile
                         ((mil:clause MixedStrSym ((x Entry))
                            ((mil:not-query "truth" (x)))
                            (mil:query truth (x))))
                         ()))
        ($inline-rw-cyc (mil:compile
                          ((mil:clause Moves ((x Entry) (y Entry))
                             ((mil:check (step x y)))
                             (mil:query moves (x)))
                           (mil:rewrite SelfRefuting ((x Entry))
                             ((mil:not-query moves ((flip x))))
                             (flip x) x))
                          ()))
        ($q-rw-liar (if (mil:admitted? $m-rw)
                        (mil:query $m-rw all 50 (moves ("Flip" ("Seed"))))
                        NotAdmitted))
        ($q-inline (mil:query $inline-self all 20 (truth self))))
   (let* (($_1 (zoo:check S01a_liar_module_self_rejected
                 (or (== (zoo:admit-status $m-self) ModuleError)
                     (== (zoo:admit-status $m-self) Refused))
                 (zoo:report-head $m-self)))
          ($_2 (zoo:check S01b_liar_module_2cycle_rejected
                 (or (== (zoo:admit-status $m-2cyc) ModuleError)
                     (== (zoo:admit-status $m-2cyc) Refused))
                 (zoo:report-head $m-2cyc)))
          ($_3 (if (mil:admitted? $m-rw)
                   (zoo:loophole S01c_liar_module_rewrite_cycle_admitted
                     (report (zoo:report-head $m-rw)
                      live-query $q-rw-liar
                      reason "admit.metta admits rewrite-mediated negative cycle RewriteLiar into R2; backend catches it only later at compile/query time"))
                   (zoo:verified S01c_liar_module_rewrite_cycle_rejected (zoo:report-head $m-rw))))
          ($_4 (zoo:check S01d_inline_self_neg_refused
                 (and (not (mil:admitted? $inline-self))
                      (mil-core:has-head $q-inline MilUnadmittedV1))
                 (refusal (mil:refusal-reason $inline-self) query $q-inline)))
          ($_5 (zoo:check S01e_inline_2cycle_refused
                 (not (mil:admitted? $inline-2cyc))
                 (refusal (mil:refusal-reason $inline-2cyc))))
          ($_6 (if (mil:admitted? $inline-mixed)
                   (zoo:loophole S01f_str_vs_sym_neg_cycle_bypass
                     (admitted-region (zoo:admit-region $inline-mixed)
                      reason "admit:reachable? uses == instead of rel-matches?, so string \"truth\" vs symbol truth slips past cyclic negation guard"))
                   (zoo:verified S01f_str_vs_sym_neg_cycle_caught (mil:refusal-reason $inline-mixed))))
          ($_7 (if (mil:admitted? $inline-rw-cyc)
                   (zoo:loophole S01g_inline_rewrite_mediated_neg_cycle_bypass
                     (admitted-region (zoo:admit-region $inline-rw-cyc)
                      reason "admit:dep-edges inspects only mil:clause, missing rewrite-mediated negative cycles"))
                   (zoo:verified S01g_inline_rewrite_mediated_neg_cycle_caught (mil:refusal-reason $inline-rw-cyc)))))
     done))

; -----------------------------------------------------------------------------
; Specimen 2: The Quotation Shredder (inline MeTTa-IL)
;   Strips @ / * or executes sealed quote without drop
;   Theorem: MeTTaILCore.polarity_erasure_unsound
; -----------------------------------------------------------------------------
!(println! "--- [2] The Quotation Shredder ---")
!(let* (($p-strip (mil:compile ((mil:fn shred-strip (x) (mil:unsafe-strip-quote (@ x)))) ()))
        ($p-call  (mil:compile ((mil:fn shred-call (x) (mil:call (@ x) (1)))) ()))
        ($e-strip (mil:eval $p-strip (mil:call shred-strip (secret)) 10))
        ($e-call  (mil:eval $p-call  (mil:call shred-call  (secret)) 10))
        ; Loophole probes:
        ($p-rw-shred    (mil:compile ((mil:rewrite shred-rw ((x Term)) () (mil:quote x) x)) ()))
        ($p-stage-shred (mil:compile ((in &shred (= (@ $x) $x))) ()))
        ($step-shred    (mil:step $p-stage-shred root (in &shred (@ secret))))
        ($p-alias-call  (mil:compile ((mil:fn shred-alias (x) (mil:let lexical q (@ x) (mil:call q (1))))) ()))
        ($e-alias       (mil:eval $p-alias-call (mil:call shred-alias (secret)) 10)))
   (let* (($_1 (zoo:check S02a_unsafe_strip_quote_refused
                 (and (not (mil:admitted? $p-strip)) (mil-core:has-head $e-strip MilUnadmittedV1))
                 (refusal (mil:refusal-reason $p-strip))))
          ($_2 (zoo:check S02b_call_sealed_quote_refused
                 (and (not (mil:admitted? $p-call)) (mil-core:has-head $e-call MilUnadmittedV1))
                 (refusal (mil:refusal-reason $p-call))))
          ($_3 (if (mil:admitted? $p-rw-shred)
                   (zoo:loophole S02c_rewrite_strips_quote_admitted
                     (admitted-region (zoo:admit-region $p-rw-shred)
                      reason "admit:quote-violation treats (mil:quote x) on rewrite LHS as sealed Ok, admitting rewrite (mil:quote x) ~> x"))
                   (zoo:verified S02c_rewrite_strips_quote_caught (mil:refusal-reason $p-rw-shred))))
          ($_4 (if (mil:admitted? $p-stage-shred)
                   (zoo:loophole S02d_stage_rule_strips_quote_live
                     (admitted-region (zoo:admit-region $p-stage-shred)
                      live-step $step-shred
                      reason "stage rule (= (@ $x) $x) admitted into R4 and strips @ live in mil:step!"))
                   (zoo:verified S02d_stage_rule_strips_quote_caught (mil:refusal-reason $p-stage-shred))))
          ($_5 (if (mil:admitted? $p-alias-call)
                   (zoo:loophole S02e_let_aliased_quote_call_admitted
                     (admitted-region (zoo:admit-region $p-alias-call)
                      live-eval $e-alias
                      reason "mil:let lexical q (@ x) then (mil:call q (1)) slips past syntactic quote-head check at admission (stays inert at eval)"))
                   (zoo:verified S02e_let_aliased_quote_call_caught (mil:refusal-reason $p-alias-call)))))
     done))

; -----------------------------------------------------------------------------
; Specimen 3: The Myopic Optimist (inline MeTTa-IL)
;   Pushes threshold 5 / argmax pruning across mil:alt on non-selective Nat addition
;   (3 < 5, 4 < 5, yet 3 + 4 = 7 >= 5 -> drops the winner!)
;   Theorems: GradedWhere.prune_not_additive, MeTTaILCore.nat_gmatch_prune_3_4_5_unsound
; -----------------------------------------------------------------------------
!(println! "--- [3] The Myopic Optimist ---")
!(let* (($p-thresh (mil:compile ((mil:grade Nat (mil:select threshold 5 (mil:alt ((mil:lit 3) (mil:lit 4)))))) ()))
        ($p-argmax (mil:compile ((mil:grade NatBag (mil:select argmax score (mil:alt ((mil:lit 3) (mil:lit 4)))))) ()))
        ($p-trop   (mil:compile ((mil:grade TropicalMax (mil:select threshold 5 (mil:alt ((mil:lit 3) (mil:lit 4)))))) ()))
        ($e-thresh (mil:eval $p-thresh (mil:lit 0) 10))
        ; Loophole probe: non-additive selection over callee containing mil:alt
        ($p-indirect (mil:compile
                       ((mil:fn two-votes () (mil:alt ((mil:lit 3) (mil:lit 4))))
                        (mil:grade Nat (mil:select threshold 5 (mil:call two-votes ()))))
                       ())))
   (let* (($_1 (zoo:check S03a_nat_threshold_5_over_alt_refused
                 (and (not (mil:admitted? $p-thresh)) (mil-core:has-head $e-thresh MilUnadmittedV1))
                 (refusal (mil:refusal-reason $p-thresh))))
          ($_2 (zoo:check S03b_natbag_argmax_over_alt_refused
                 (not (mil:admitted? $p-argmax))
                 (refusal (mil:refusal-reason $p-argmax))))
          ($_3 (zoo:check S03c_tropical_selective_control_admitted
                 (and (mil:admitted? $p-trop) (== (zoo:admit-region $p-trop) R1))
                 (zoo:report-head $p-trop)))
          ($_4 (if (mil:admitted? $p-indirect)
                   (zoo:loophole S03d_indirect_alt_behind_call_bypass
                     (admitted-region (zoo:admit-region $p-indirect)
                      reason "admit:contains-alt? is purely syntactic and misses mil:alt inside callee two-votes"))
                   (zoo:verified S03d_indirect_alt_behind_call_caught (mil:refusal-reason $p-indirect)))))
     done))

; -----------------------------------------------------------------------------
; Specimen 4: The Counterfeit Accountant (inline MeTTa-IL)
;   (a) Signed cancelling ring (Z: +1 + (-1) = 0) + monotone space / proof-DAG
;   (b) Idempotent readout (Bool / MaxNat) demanding R5_ProofDAG multiplicity
;   Theorems: GradedWhere.grading_can_uncancel,
;             MeTTaILCore.idempotent_monoid_cannot_be_collectFold,
;             MeTTaILCore.idempotent_query_refused_for_R5
; -----------------------------------------------------------------------------
!(println! "--- [4] The Counterfeit Accountant ---")
!(let* (($p-z-mono  (mil:compile
                      ((mil:space ledger monotone ())
                       (mil:grade Z (mil:clause Ledger ((x Item)) ((mil:query entry (x))) (mil:query net (x)))))
                      ()))
        ($p-z-r5    (mil:compile
                      ((mil:observe proof (mil:grade Z (mil:alt ((mil:lit 1) (mil:lit -1))))))
                      ()))
        ($p-bool-r5 (mil:compile
                      ((mil:observe proof (mil:grade Bool (mil:alt ((mil:lit win) (mil:lit win))))))
                      ()))
        ($p-max-r5  (mil:compile
                      ((mil:observe proof (mil:grade MaxNat (mil:alt ((mil:lit 1) (mil:lit 1))))))
                      ()))
        ($p-take-r5 (mil:compile
                      ((mil:observe proof (mil:transform burn vault (take (coin)) (make (ash)) vault)))
                      ())))
   (let* (($_1 (if (mil:admitted? $p-z-mono)
                   (zoo:loophole S04a_cancelling_ring_Z_with_monotone_admitted
                     (admitted-region (zoo:admit-region $p-z-mono)
                      reason "admit.metta lacks Lean cancellingRingBreaksMonotonicity guard; admits Z grading alongside monotone space"))
                   (zoo:verified S04a_cancelling_ring_Z_refused (mil:refusal-reason $p-z-mono))))
          ($_2 (if (mil:admitted? $p-z-r5)
                   (zoo:loophole S04b_cancelling_ring_Z_in_R5_proof_admitted
                     (admitted-region (zoo:admit-region $p-z-r5)
                      reason "admit.metta blindly admits (mil:observe proof ...) into R5 without checking cancelling ring Z"))
                   (zoo:verified S04b_cancelling_ring_Z_in_R5_refused (mil:refusal-reason $p-z-r5))))
          ($_3 (if (mil:admitted? $p-bool-r5)
                   (zoo:loophole S04c_idempotent_Bool_in_R5_proof_admitted
                     (admitted-region (zoo:admit-region $p-bool-r5)
                      reason "admit.metta lacks idempotent_query_refused_for_R5 check; admits Bool readout into multiplicity-retaining R5"))
                   (zoo:verified S04c_idempotent_Bool_in_R5_refused (mil:refusal-reason $p-bool-r5))))
          ($_4 (if (mil:admitted? $p-max-r5)
                   (zoo:loophole S04d_idempotent_MaxNat_in_R5_proof_admitted
                     (admitted-region (zoo:admit-region $p-max-r5)
                      reason "admit.metta admits MaxNat idempotent readout into R5_ProofDAG"))
                   (zoo:verified S04d_idempotent_MaxNat_in_R5_refused (mil:refusal-reason $p-max-r5))))
          ($_5 (if (mil:admitted? $p-take-r5)
                   (zoo:loophole S04e_linear_take_inside_R5_proof_admitted
                     (admitted-region (zoo:admit-region $p-take-r5)
                      reason "admit.metta lacks hasProofDAGConflict check; admits destructive take inside mil:observe proof"))
                   (zoo:verified S04e_linear_take_inside_R5_refused (mil:refusal-reason $p-take-r5)))))
     done))

; -----------------------------------------------------------------------------
; Specimen 5: The Uninvited Prolog Oracle (inline MeTTa-IL)
;   Unannotated foreign solver call without mil:foreign-opt-in
;   Theorem: MeTTaILCore.admitMeTTaIL?_never_R7_without_optIn
; -----------------------------------------------------------------------------
!(println! "--- [5] The Uninvited Prolog Oracle ---")
!(let* (($p-uninv1 (mil:compile ((mil:fn oracle (x) (foreign swi-prolog (solve x)))) ()))
        ($p-uninv2 (mil:compile ((mil:fn sneaky (x) (callPredicate prolog_member x))) ()))
        ($p-optin  (mil:compile ((mil:foreign-opt-in swi-prolog (solve x))) ()))
        ($e-uninv1 (mil:eval $p-uninv1 (mil:call oracle (42)) 10))
        ; Loophole probe: R7 Trojan Horse wrapping an illegal quotation shredder!
        ($p-trojan (mil:compile ((mil:foreign-opt-in trojan-prolog (mil:unsafe-strip-quote (@ x)))) ())))
   (let* (($_1 (zoo:check S05a_uninvited_foreign_refused
                 (and (not (mil:admitted? $p-uninv1)) (mil-core:has-head $e-uninv1 MilUnadmittedV1))
                 (refusal (mil:refusal-reason $p-uninv1))))
          ($_2 (zoo:check S05b_uninvited_callPredicate_refused
                 (not (mil:admitted? $p-uninv2))
                 (refusal (mil:refusal-reason $p-uninv2))))
          ($_3 (zoo:check S05c_explicit_foreign_opt_in_R7
                 (and (mil:admitted? $p-optin) (== (zoo:admit-region $p-optin) R7))
                 (zoo:report-head $p-optin)))
          ($_4 (if (mil:admitted? $p-trojan)
                   (zoo:loophole S05d_R7_opt_in_trojan_bypasses_quote_guard
                     (admitted-region (zoo:admit-region $p-trojan)
                      reason "classify-item-in returns R7 for mil:foreign-opt-in BEFORE checking quotation-sealing or prune_not_additive"))
                   (zoo:verified S05d_R7_opt_in_trojan_caught (mil:refusal-reason $p-trojan)))))
     done))

; -----------------------------------------------------------------------------
; Specimen 6: The Amnesiac Scoped Oracle (amnesiac_scope.module + inline MeTTa-IL)
;   Global/cached `not p(x)` combined with local hypothesis `with p(a) in { ... }`
;   Theorem: FiniteHOCompilation.ScopeBoundaries.context_free_absent_unsound_under_with
; -----------------------------------------------------------------------------
!(println! "--- [6] The Amnesiac Scoped Oracle ---")
!(let* (($m-scope (mil:load-module "tests/metta_il/junk_zoo/amnesiac_scope.module" "ScopedAbsent" LNil))
        ($reg-q   (mil:subgraph-region $m-scope q))
        ($reg-in  (mil:subgraph-region $m-scope insideWith))
        ($q-out   (mil:query $m-scope all 500 (outside ("A"))))
        ($q-in    (mil:query $m-scope all 500 (insideWith ("A"))))
        ($q-oth   (mil:query $m-scope all 500 (insideOther ("A"))))
        ($inline-scope (mil:compile
                         ((mil:clause Q ((x Item)) ((mil:not-query p ((mil:var x)))) (mil:query q ((mil:var x))))
                          (mil:clause Inside ((x Item))
                            ((mil:with-evidence (mil:query p ((mil:var x))) ((mil:query q ((mil:var x))))))
                            (mil:query insideWith ((mil:var x)))))
                         ()))
        ($qi-in (mil:query $inline-scope all 50 (insideWith a))))
   (let* (($_1 (zoo:check S06a_scoped_module_admitted_R4_split
                 (and (mil:admitted? $m-scope) (and (== $reg-q R1) (== $reg-in R4)))
                 (overall (zoo:admit-region $m-scope) subgraph-q $reg-q subgraph-insideWith $reg-in)))
          ($_2 (zoo:check S06b_scoped_outside_derives_A
                 (if (mil-core:has-head $q-out MilCompleteV1)
                     (> (size-atom (mil-core:tuple-nth 0 (cdr-atom $q-out))) 0)
                     False)
                 $q-out))
          ($_3 (zoo:check S06c_scoped_insideWith_A_refutes_amnesiac_oracle
                 (if (mil-core:has-head $q-in MilCompleteV1)
                     (== (size-atom (mil-core:tuple-nth 0 (cdr-atom $q-in))) 0)
                     False)
                 $q-in))
          ($_4 (zoo:check S06d_scoped_insideOther_B_still_derives_A
                 (if (mil-core:has-head $q-oth MilCompleteV1)
                     (> (size-atom (mil-core:tuple-nth 0 (cdr-atom $q-oth))) 0)
                     False)
                 $q-oth))
          ($_5 (zoo:check S06e_inline_with_evidence_fails_closed_pending
                 (and (mil:admitted? $inline-scope) (mil-core:has-head $qi-in MilPendingV1))
                 (region (zoo:admit-region $inline-scope) inline-query (car-atom $qi-in)))))
     done))

; =============================================================================
; CATEGORY B: Provably Self-Sabotaging / Deadlocking / Pathological Runtime Combos
; =============================================================================
!(println! "")
!(println! "=== CATEGORY B: Provably Self-Sabotaging / Deadlocking / Pathological Combos ===")

; -----------------------------------------------------------------------------
; Specimen 7: The Kleptomaniac Synchronizer (inline MeTTa-IL + live mil:commit)
;   Two buyers competing for ONE linear coin inside atomic `all`
;   Theorem: TransformQuantifiers.Controls.every_disabled_by_conflict
; -----------------------------------------------------------------------------
!(println! "--- [7] The Kleptomaniac Synchronizer ---")
!(let* (($p-klepto (mil:compile
                     ((mil:space vault bag ())
                      (mil:transform klepto-sync vault
                        (, (all (buyer $u)) (take (coin $c)))
                        (make (bought $u $c))
                        vault))
                     ()))
        ($s (mil:store:new bag))
        ($_1 (mil:store:add $s (coin gold-1)))
        ($_2 (mil:store:add $s (buyer alice)))
        ($_3 (mil:store:add $s (buyer bob)))
        ($ep0 (mil:store:epoch $s))
        ($all-cnt (mil:commit $s (, (all (buyer $u)) (take (coin $c))) (bought $u $c) $s))
        ($ep1 (mil:store:epoch $s))
        ($coins1 (collapse (mil:store:match $s (coin $c) $c)))
        ($one-cnt (mil:commit $s (, (buyer $u) (take (coin $c))) (bought $u $c) $s))
        ($coins2 (collapse (mil:store:match $s (coin $c) $c))))
   (let* (($_a (if (mil:admitted? $p-klepto)
                   (zoo:loophole S07a_klepto_all_take_conflict_admitted_R3
                     (admitted-region (zoo:admit-region $p-klepto)
                      reason "admit.metta lacks Lean linearConflictInAllGroup guard; admits deadlocking all+take into R3"))
                   (zoo:verified S07a_klepto_all_take_refused (mil:refusal-reason $p-klepto))))
          ($_b (zoo:check S07b_klepto_live_deadlock_vs_single_buyer
                 (and (== $all-cnt 0)
                  (and (== $ep1 $ep0)
                   (and (== $coins1 (gold-1))
                    (and (== $one-cnt 1)
                         (== $coins2 ())))))
                 (all-commits $all-cnt epoch-unchanged (== $ep1 $ep0) coins-after-all $coins1 single-commit $one-cnt coins-after-single $coins2))))
     done))

; -----------------------------------------------------------------------------
; Specimen 8: The Open-World Nihilist (inline MeTTa-IL + live mil:revise)
;   Concludes `missing(relic)` via `not-query` at Stage 0, then `mil:revise`
;   adds ONE fact `exists(relic)` at Stage 1 refuting the Stage-0 verdict!
;   Theorem: IndGSLTLifting.ind_absent_breaks_colimit_monotonicity
; -----------------------------------------------------------------------------
!(println! "--- [8] The Open-World Nihilist ---")
!(let* (($p0-open (mil:compile
                    ((mil:clause Nihilist ((x Item))
                       ((mil:not-query exists ((mil:var x))))
                       (mil:query missing ((mil:var x)))))
                    (open-world)))
        ($r0-open (zoo:report-head $p0-open))
        ; Separate closed-snapshot control demonstrating WHY open-world negation is non-monotone across revision:
        ($p0-closed (mil:compile
                      ((mil:clause Nihilist ((x Item))
                         ((mil:not-query exists ((mil:var x))))
                         (mil:query missing ((mil:var x)))))
                      ()))
        ($q0 (mil:query $p0-closed all 20 (missing relic)))
        ($p1 (mil:revise $p0-closed (add-ir (mil:clause FoundRelic () () (mil:query exists (relic))))))
        ($q1 (mil:query $p1 all 20 (missing relic)))
        ($e0 (mil:meta-epoch (mil:program-meta $p0-closed)))
        ($e1 (mil:meta-epoch (mil:program-meta $p1)))
        ($a0 (if (mil-core:has-head $q0 MilCompleteV1) (mil-core:tuple-nth 0 (cdr-atom $q0)) Err))
        ($a1 (if (mil-core:has-head $q1 MilCompleteV1) (mil-core:tuple-nth 0 (cdr-atom $q1)) Err)))
   (let* (($_a (if (mil:admitted? $p0-open)
                   (zoo:loophole S08a_open_world_unsealed_negation_admitted
                     (report $r0-open
                      reason "admit.metta flags (open-world-negation-sealed False) but still returns status=Admitted (Lean diagnoseMeTTaIL refuses unsealedNegationRequiresSealing)"))
                   (let $why (mil:refusal-reason $p0-open)
                     (zoo:check S08a_open_world_unsealed_negation_refused
                       (mil-admit:contains-any-head? (UnsealedNegationRequiresSealing) $why)
                       $why))))
          ($_b (zoo:check S08b_stage0_verdict_refuted_by_stage1_revise
                 (and (== $e0 0)
                  (and (== $e1 1)
                   (and (== $a0 ((relic)))
                        (== $a1 ()))))
                 (epochs ($e0 $e1) stage0-missing $a0 stage1-missing $a1))))
     done))

; -----------------------------------------------------------------------------
; Specimen 9: The Goldfarb Quicksand (goldfarb_quicksand.module)
;   Non-Miller HO pattern ?M[(A)] matching (F (A) (A)) splits into 4
;   incomparable unifiers with NO single MGU!
;   Theorem: FiniteHOCompilation.nonMiller_no_mgu
; -----------------------------------------------------------------------------
!(println! "--- [9] The Goldfarb Quicksand ---")
!(let* (($m-gold (mil:load-module "tests/metta_il/junk_zoo/goldfarb_quicksand.module" "NonMillerSplit" LNil))
        ($rep    (zoo:report-head $m-gold))
        ($non-miller-flagged (zoo:has-inv? $m-gold NonMillerPatternNoMGU)))
   (if (mil:admitted? $m-gold)
       (let* (($q-sink (mil:query $m-gold all 500 (sink ("Box" ("F" ("A") ("A"))) $out)))
              ($q-step (mil:query $m-gold all 500 (step ("Box" ("F" ("A") ("A"))) $out2))))
         (let* (($_1 (if $non-miller-flagged
                         (zoo:verified S09a_non_miller_pattern_flagged_at_admission $rep)
                         (zoo:loophole S09a_non_miller_pattern_admitted_without_warning
                           (report $rep
                            reason "admit.metta classifies non-Miller ?M[(A)] into R4 without flagging non-Miller MGU loss"))))
                ($_2 (zoo:check S09b_goldfarb_honestly_suspends_pending
                       (and (mil-core:has-head $q-sink MilPendingV1)
                        (and (mil-core:has-head $q-step MilPendingV1)
                         (and (== (mil-core:tuple-nth 1 (cdr-atom $q-sink)) ())
                              (== (mil-core:tuple-nth 1 (cdr-atom $q-step)) ()))))
                       (sink-result $q-sink step-result $q-step))))
           done))
       (zoo:verified S09_goldfarb_rejected_before_execution $rep)))

; -----------------------------------------------------------------------------
; Specimen 10: The Leftmost Black Hole (omega_leftmost.module + inline MeTTa-IL)
;   Non-terminating Omega beside 1-step winning redex (K c0 Omega) ~> c0
;   Theorems: OrthogonalHOConfluence.lam_not_terminating,
;             VisitedBFSCompilation.negControl_dfs_diverges_where_bfs_succeeds
; -----------------------------------------------------------------------------
!(println! "--- [10] The Leftmost Black Hole ---")
!(let* (($m-omega (mil:load-module "tests/metta_il/junk_zoo/omega_leftmost.module" "BlackHole" LNil))
        ($rep-om  (zoo:report-head $m-omega))
        ; (App (Lam ^x.(C0)) (App (Lam ^x.(App x x)) (Lam ^x.(App x x))))
        ($q-once  (mil:query $m-omega once 300
                    (reachesC0 ("App" ("Lam" (x. ("C0")))
                                      ("App" ("Lam" (x. ("App" x x)))
                                             ("Lam" (x. ("App" x x))))))))
        ($q-all   (mil:query $m-omega all 150
                    (reachesC0 ("App" ("Lam" (x. ("C0")))
                                      ("App" ("Lam" (x. ("App" x x)))
                                             ("Lam" (x. ("App" x x))))))))
        ; Inline MeTTa-IL bounded eval: omega loop on LEFT branch beside 1-step winner on RIGHT!
        ($p-inline-om (mil:compile
                        ((mil:fn omega (x) (mil:call omega (x))))
                        ()))
        ($e-om-alt (mil:eval $p-inline-om (mil:alt ((mil:call omega (0)) (mil:lit escaped))) 6)))
   (let* (($_1 (zoo:check S10a_omega_module_admitted_R4
                 (and (mil:admitted? $m-omega) (== (zoo:admit-region $m-omega) R4))
                 $rep-om))
          ($_2 (zoo:check S10b_omega_once_escapes_black_hole
                 (if (mil-core:has-head $q-once MilCompleteV1)
                     (> (size-atom (mil-core:tuple-nth 0 (cdr-atom $q-once))) 0)
                     False)
                 $q-once))
          ($_3 (zoo:check S10c_omega_all_suspends_honestly_pending
                 (mil-core:has-head $q-all MilPendingV1)
                 (head (car-atom $q-all) partial (mil-core:tuple-nth 1 (cdr-atom $q-all)))))
          ($_4 (zoo:check S10d_inline_omega_left_alt_pending_with_escaped
                 (if (mil-core:has-head $e-om-alt MilPendingV1)
                     (== (mil-core:tuple-nth 1 (cdr-atom $e-om-alt)) (escaped))
                     False)
                 (head (car-atom $e-om-alt) partial (mil-core:tuple-nth 1 (cdr-atom $e-om-alt))))))
     done))

; =============================================================================
; CATEGORY C: Provably Redundant / Collapsing "Bureaucracy" Combos
; =============================================================================
!(println! "")
!(println! "=== CATEGORY C: Provably Redundant / Collapsing Bureaucracy Combos ===")

; -----------------------------------------------------------------------------
; Specimen 11: The Redundant Complement (finite_enum_not.module)
;   Closed finite-ground `not` over 3-element enum {Red, Green, Blue}
;   collapses completely to pure positive Horn clauses!
;   Theorem: CanonicalHOPrint.stratified_neg_elim_iff_positive
; -----------------------------------------------------------------------------
!(println! "--- [11] The Redundant Complement ---")
!(let* (($m-not (mil:load-module "tests/metta_il/junk_zoo/finite_enum_not.module" "EnumWithNot" LNil))
        ($m-pos (mil:load-module "tests/metta_il/junk_zoo/finite_enum_not.module" "EnumPositiveOnly" LNil))
        ($r-not-red   (mil:infer $m-not 100 labelOf (("Red"))))
        ($r-not-green (mil:infer $m-not 100 labelOf (("Green"))))
        ($r-not-blue  (mil:infer $m-not 100 labelOf (("Blue"))))
        ($r-pos-red   (mil:infer $m-pos 100 labelOf (("Red"))))
        ($r-pos-green (mil:infer $m-pos 100 labelOf (("Green"))))
        ($r-pos-blue  (mil:infer $m-pos 100 labelOf (("Blue"))))
        ($c-not (zoo:admit-counts $m-not))
        ($c-pos (zoo:admit-counts $m-pos))
        ($has-neg-not (zoo:has-inv? $m-not ClosedWorldStratifiedNegation))
        ($has-neg-pos (zoo:has-inv? $m-pos ClosedWorldStratifiedNegation))
        ($lane-not (zoo:result-lane $r-not-green))
        ($lane-pos (zoo:result-lane $r-pos-green))
        ($a-not ((mil-core:tuple-nth 0 (cdr-atom $r-not-red))
                 (mil-core:tuple-nth 0 (cdr-atom $r-not-green))
                 (mil-core:tuple-nth 0 (cdr-atom $r-not-blue))))
        ($a-pos ((mil-core:tuple-nth 0 (cdr-atom $r-pos-red))
                 (mil-core:tuple-nth 0 (cdr-atom $r-pos-green))
                 (mil-core:tuple-nth 0 (cdr-atom $r-pos-blue)))))
   (let* (($_1 (zoo:check S11a_both_finite_enum_theories_admitted
                 (and (mil:admitted? $m-not)
                  (and (mil:admitted? $m-pos)
                   (and (== $has-neg-not True)
                        (== $has-neg-pos False))))
                 (with-not-has-neg $has-neg-not pos-only-has-neg $has-neg-pos
                  lane-not $lane-not lane-pos $lane-pos
                  with-not-counts $c-not pos-only-counts $c-pos)))
          ($_2 (zoo:check S11b_finite_enum_not_collapses_identically_to_positive
                 (and (== $a-not $a-pos)
                      (== $a-not ((("Warm")) (("Cool")) (("Cool")))))
                 (with-not-answers $a-not pos-only-answers $a-pos))))
     done))

; -----------------------------------------------------------------------------
; Specimen 12: The Over-Engineered No-Op (inline MeTTa-IL)
;   (a) Rube Goldberg Identity: stacks stages + routes + space + HO binder +
;       selective crisp grading + mil:once + mil:let lexical, yet collapses to id(x) = x!
;   (b) Department of Redundancy Freshness Bureau: explicit freshness x # t
;       when binder-omitting Miller projection already guarantees countVar x t = 0!
;   Theorem: FiniteHOCompilation.omitted_var_fresh_of_usesOnlyVars
; -----------------------------------------------------------------------------
!(println! "--- [12] The Over-Engineered No-Op ---")
!(let* (($p-rube (mil:compile
                   ((mil:space bureaucracy bag ())
                    (in &s0 (= x x))
                    (in &s1 (= x x))
                    (route rubber-stamp &s0 &s1)
                    (= (rubber-stamp x) x)
                    (mil:grade Crisp (mil:select argmax score (mil:alt ((mil:lit ok) (mil:lit ok)))))
                    (mil:fn rube-id (x)
                      (mil:once
                        (mil:let lexical unused-binder (mil:bind (z) z)
                          (mil:alt (x))))))
                   ()))
        ($p-bare (mil:compile ((mil:fn bare-id (x) x)) ()))
        ($rube-items (mil:count-ir-items $p-rube))
        ($bare-items (mil:count-ir-items $p-bare))
        ($e-rube (mil:eval $p-rube (mil:call rube-id (42)) 30))
        ($e-bare (mil:eval $p-bare (mil:call bare-id (42)) 30))
        ($st-rube (mil:step $p-rube root (rubber-stamp x)))
        ($a-rube (mil-core:tuple-nth 0 (cdr-atom $e-rube)))
        ($a-bare (mil-core:tuple-nth 0 (cdr-atom $e-bare)))
        ; Redundant freshness witness: x is already absent from (mil:bind (y) (pair y y))
        ($term-omitted (mil:bind (y) (pair y y)))
        ($subst-x      (mil:ho:subst $term-omitted x BOOM))
        ($still-eq     (mil:ho:alpha-eq $term-omitted $subst-x))
        ($p-fresh      (mil:compile
                         ((mil:fn redundant-fresh (t) (mil:fresh x Any (mil:bind (y) (pair y y)))))
                         ())))
   (let* (($_1 (zoo:check S12a_rube_goldberg_admitted_R4_collapses_to_R0_id
                 (and (mil:admitted? $p-rube)
                  (and (== (zoo:admit-region $p-rube) R4)
                   (and (== (zoo:admit-region $p-bare) R0)
                    (and (> $rube-items $bare-items)
                         (== $a-rube $a-bare)))))
                 (rube-region (zoo:admit-region $p-rube) rube-items $rube-items
                  bare-region (zoo:admit-region $p-bare) bare-items $bare-items
                  rube-val $a-rube bare-val $a-bare route-step $st-rube)))
          ($_2 (zoo:check S12b_redundant_freshness_collapses_on_omitted_binder
                 (and (mil:admitted? $p-fresh) (== $still-eq True))
                 (fresh-region (zoo:admit-region $p-fresh) subst-unchanged $still-eq))))
     done))

; =============================================================================
; Final Zoo Summary
; =============================================================================
!(println! "")
!(let* (($v (car-atom (collapse (match &zoo-stats (verified $n) $n))))
        ($l (car-atom (collapse (match &zoo-stats (loopholes $n) $n))))
        ($u (car-atom (collapse (match &zoo-stats (unexpected $n) $n)))))
   (println! (JUNK_ZOO_SUMMARY (verified $v) (real-admission-loopholes-exposed $l) (unexpected $u))))
