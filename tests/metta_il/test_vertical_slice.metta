; Comprehensive Live Verification Suite for MeTTa-IL (= GSLT-IL) Vertical Slice 1
; Run with:
;   ulimit -v 25165824 && ./runtime/cetta-w10integrated --no-results --lang petta --profile extended tests/metta_il/test_vertical_slice.metta

!(import! &self "../../lib/metta_il.metta")

; =============================================================================
; Strict Assertion Harness (Real Checks, Zero Fake Passes)
; =============================================================================

!(bind! &test-stats (new-space))
!(add-atom &test-stats (pass-count 0))
!(add-atom &test-stats (fail-count 0))

(= (test:inc $key)
   (let* (($cur (car-atom (collapse (match &test-stats ($key $n) $n))))
          ($next (+ $cur 1))
          ($_1 (remove-atom &test-stats ($key $cur)))
          ($_2 (add-atom &test-stats ($key $next))))
     $next))

(= (test:assert $label $cond $detail)
   (if (== $cond True)
       (let $_ (test:inc pass-count)
         (println! (PASS $label $detail)))
       (let $_ (test:inc fail-count)
         (println! (FAIL $label $detail)))))

(= (test:assert-eq $label $actual $expected)
   (if (== $actual $expected)
       (let $_ (test:inc pass-count)
         (println! (PASS $label $actual)))
       (let $_ (test:inc fail-count)
         (println! (FAIL $label (got $actual) (expected $expected))))))

; =============================================================================
; GROUP A: All 6 tests/gslt_il/ Behavioral Invariants + mil:revise
; =============================================================================
!(println! "=== GROUP A: Ind(GSLT) Two-Axis Stepper & Revision ===")

; A01: 01_two_axis_successors
!(let* (($p (mil:compile
              ((in &stage-0 (= ready done))
               (in &stage-1 (= mapped-ready mapped-done))
               (route grow &stage-0 &stage-1)
               (= (grow ready) mapped-ready)
               (= (grow done) mapped-done))
              (ind-gslt)))
        ($step (mil:step $p root (grow ready))))
   (test:assert-eq A01_two_axis_successors
     $step
     (MilStepV1 root ((grow done) (in &stage-1 mapped-ready)))))

; A02: 02_target_fibre_step
!(let* (($p (mil:compile
              ((in &stage-1 (= mapped-ready mapped-done)))
              (ind-gslt)))
        ($step (mil:step $p root (in &stage-1 mapped-ready))))
   (test:assert-eq A02_target_fibre_step
     $step
     (MilStepV1 &stage-1 ((in &stage-1 mapped-done)))))

; A03: 03_unregistered_route_inert
!(let* (($p (mil:compile
              ((in &stage-0 (= ready done))
               (route grow &stage-0 &stage-1)
               (= (grow ready) mapped-ready))
              (ind-gslt)))
        ($step (mil:step $p root (missing-route done))))
   (test:assert-eq A03_unregistered_route_inert
     $step
     (MilStepV1 root ())))

; A04: 04_duplicate_atoms (exact multiplicity = 2)
!(let* (($p (mil:compile
              ((in &stage-0 (= ready done))
               (in &stage-0 (= ready done)))
              (ind-gslt)))
        ($step (mil:step $p root (in &stage-0 ready))))
   (test:assert-eq A04_duplicate_atoms_multiplicity
     $step
     (MilStepV1 &stage-0 ((in &stage-0 done) (in &stage-0 done)))))

; A05: 05_one_step_boundary (a -> b, NOT c)
!(let* (($p (mil:compile
              ((in &stage-0 (= a b))
               (in &stage-0 (= b c)))
              (ind-gslt)))
        ($step (mil:step $p root (in &stage-0 a))))
   (test:assert-eq A05_one_step_boundary
     $step
     (MilStepV1 &stage-0 ((in &stage-0 b)))))

; A06: 06_declared_composite_route (explicit-only composition)
!(let* (($p (mil:compile
              ((route first &stage-0 &stage-1)
               (route second &stage-1 &stage-2)
               (route composed &stage-0 &stage-2)
               (= (first a) b)
               (= (second b) c)
               (= (composed a) c))
              (ind-gslt)))
        ($s-ok (mil:step $p root (composed a)))
        ($s-inert (mil:step $p root (undeclared-comp a))))
   (let* (($_1 (test:assert-eq A06a_declared_composite_route $s-ok (MilStepV1 root ((in &stage-2 c)))))
          ($_2 (test:assert-eq A06b_undeclared_composite_inert $s-inert (MilStepV1 root ()))))
     done))

; A07: mil:revise monotonic epoch bump & updated two-axis successors
!(let* (($p0 (mil:compile
               ((in &stage-0 (= ready done))
                (route grow &stage-0 &stage-1)
                (= (grow ready) mapped-ready))
               (ind-gslt)))
        ($e0 (mil:meta-epoch (mil:program-meta $p0)))
        ($p1 (mil:revise $p0 (add-stage-rule &stage-0 (= ready alt-done))))
        ($e1 (mil:meta-epoch (mil:program-meta $p1)))
        ($step1 (mil:step $p1 root (grow ready))))
   (let* (($_1 (test:assert A07a_revise_epoch_monotonic (and (== $e0 0) (== $e1 1)) (epochs $e0 $e1)))
          ($_2 (test:assert-eq A07b_revise_two_axis_updated $step1
                 (MilStepV1 root ((grow done) (grow alt-done) (in &stage-1 mapped-ready))))))
     done))

; =============================================================================
; GROUP B: Live .module Lowering + mil:admit-report + Rule-Count Collapse
; =============================================================================
!(println! "=== GROUP B: Live .module Lowering & Rule-Count Collapse vs steps.metta ===")

(= (report-summary-fields $prog)
   (let (MilAdmitReportV1 (MilAdmitSummaryV1 $status $overall $counts $guards) $entries)
        (mil:admit-report $prog)
     ($status $overall $counts $guards)))

(= (steps-rule-count $path $theory)
   (let $_ (mil-svc:ensure-tcalc! ordinary)
     (case (gslt:compile-transform $path $theory LNil)
       (((Compiled $rules $frames $text) (Pair $rules $frames))
        ($err (Pair -1 -1))))))

; B01: examples/IterPoll.module
!(let* (($p (mil:load-module "examples/IterPoll.module" "IterPoll" LNil))
        (($st $ov $cnts $grds) (report-summary-fields $p))
        ($mil-rules (mil:count-operational-rules $p))
        ($mil-xforms (mil:count-kind-in mil:transform (mil:program-ir $p)))
        ((Pair $s-rules $s-frames) (steps-rule-count "examples/IterPoll.module" "IterPoll")))
   (let* (($_1 (test:assert B01a_IterPoll_admitted_R3 (and (== $st Admitted) (== $ov R3)) (status $st overall $ov)))
          ($_2 (test:assert B01b_IterPoll_4_bag_transforms (== $mil-xforms 4)
                 (mil-transforms $mil-xforms mil-op-rules $mil-rules steps-rules $s-rules steps-frames $s-frames))))
     done))

; B02: examples/TwoVisits.module (A and B)
!(let* (($pa (mil:load-module "examples/TwoVisits.module" "A" LNil))
        (($sta $ova $cntsa $grdsa) (report-summary-fields $pa))
        ($ma (mil:count-operational-rules $pa))
        ((Pair $sa $fa) (steps-rule-count "examples/TwoVisits.module" "A"))
        ($pb (mil:load-module "examples/TwoVisits.module" "B" LNil))
        (($stb $ovb $cntsb $grdsb) (report-summary-fields $pb))
        ($mb (mil:count-operational-rules $pb))
        ((Pair $sb $fb) (steps-rule-count "examples/TwoVisits.module" "B")))
   (let* (($_1 (test:assert B02a_TwoVisitsA_admitted_R4 (and (== $sta Admitted) (and (== $ova R4) (< $ma (+ $sa $fa))))
                 (status $sta overall $ova mil-op-rules $ma steps-rules $sa steps-frames $fa)))
          ($_2 (test:assert B02b_TwoVisitsB_collapse (and (== $stb Admitted) (and (== $ovb R4) (and (== $mb 8) (== $sb 40))))
                 (status $stb overall $ovb mil-op-rules $mb steps-rules $sb steps-frames $fb))))
     done))

; B03: tests/tcalc/absent_judgments.module (WithoutNot and Table: 7 rules vs 25 and 100!)
!(let* (($pw (mil:load-module "tests/tcalc/absent_judgments.module" "WithoutNot" LNil))
        (($stw $ovw $cntsw $grdsw) (report-summary-fields $pw))
        ($mw (mil:count-operational-rules $pw))
        ((Pair $sw $fw) (steps-rule-count "tests/tcalc/absent_judgments.module" "WithoutNot"))
        ($pt (mil:load-module "tests/tcalc/absent_judgments.module" "Table" LNil))
        (($stt $ovt $cntst $grdst) (report-summary-fields $pt))
        ($mt (mil:count-operational-rules $pt))
        ($mt-items (mil:count-operational-items $pt))
        ((Pair $st-r $ft) (steps-rule-count "tests/tcalc/absent_judgments.module" "Table")))
   (let* (($_1 (test:assert B03a_WithoutNot_collapse (and (== $stw Admitted) (and (== $mw 7) (== $sw 25)))
                 (status $stw overall $ovw mil-op-rules $mw steps-rules $sw)))
          ($_2 (test:assert B03b_Table_100_to_7_collapse (and (== $stt Admitted) (and (== $mt 7) (== $st-r 100)))
                 (status $stt overall $ovt mil-op-rules $mt mil-op-items $mt-items steps-rules $st-r))))
     done))

; B04: langdef/relay/Dependent.module (Core)
!(let* (($pd (mil:load-module "langdef/relay/Dependent.module" "Core" LNil))
        (($std $ovd $cntsd $grdsd) (report-summary-fields $pd))
        ($md (mil:count-operational-rules $pd))
        ($mj (mil:count-kind-in mil:judgment (mil:program-ir $pd)))
        ((Pair $sd $fd) (steps-rule-count "langdef/relay/Dependent.module" "Core")))
   (test:assert B04_DependentCore_admitted_R4
     (and (== $std Admitted) (and (== $ovd R4) (and (== $md 157) (== $sd 173))))
     (status $std overall $ovd mil-clauses $md mil-judgments $mj steps-rules $sd)))

; =============================================================================
; GROUP C: Admission Guards (Positive & Negative Controls)
; =============================================================================
!(println! "=== GROUP C: MAM Admission Guards (Positive & Negative Controls) ===")

; C01: w6's 4-case @ / * quotation-vs-execution control
!(let* (($q1 (mil:quote-shape (* $k)))
        ($q2 (mil:quote-shape $k))
        ($q3 (mil:quote-shape (@ $k)))
        ($q4 (mil:quote-shape (* (@ $k))))
        ($t1 (car-atom (cdr-atom $q1)))
        ($t2 (car-atom (cdr-atom $q2)))
        ($t3 (car-atom (cdr-atom $q3)))
        ($t4 (car-atom (cdr-atom $q4)))
        ($s1 (mil:ho:subst (* $k) $k target))
        ($s2 (mil:ho:subst $k $k target))
        ($s3 (mil:ho:subst (@ $k) $k target))
        ($s4 (mil:ho:subst (* (@ $k)) $k target))
        ($bad-call (mil:compile ((mil:fn bad (x) (mil:call (@ x) (1)))) ()))
        ($bad-strip (mil:compile ((mil:fn bad2 (x) (mil:unsafe-strip-quote (@ x)))) ())))
   (let* (($_1 (test:assert C01a_quote_shapes_all_4_distinct
                 (and (== $t1 DropExec)
                  (and (== $t2 PlainValue)
                   (and (== $t3 SealedQuote)
                        (== $t4 DropOfSealedQuote))))
                 ($t1 $t2 $t3 $t4)))
          ($_2 (test:assert C01b_subst_4_case_sealing
                 (and (mil:is-drop-expr? $s1)
                  (and (== (mil:unary-payload $s1) target)
                   (and (== $s2 target)
                    (and (mil:is-quote-expr? $s3)
                     (and (is-var (mil:unary-payload $s3))
                      (and (mil:is-drop-expr? $s4)
                       (and (mil:is-quote-expr? (mil:unary-payload $s4))
                            (is-var (mil:unary-payload (mil:unary-payload $s4))))))))))
                 ($s1 $s2 $s3 $s4)))
          ($_3 (test:assert C01c_refuse_execute_sealed_quote (not (mil:admitted? $bad-call))
                 (mil:refusal-reason $bad-call)))
          ($_4 (test:assert C01d_refuse_strip_quote (not (mil:admitted? $bad-strip))
                 (mil:refusal-reason $bad-strip))))
     done))

; C02: prune_not_additive admission guard + fail-closed execution
!(let* (($p-bad-argmax (mil:compile ((mil:grade NatBag (mil:select argmax score (mil:alt (a b))))) ()))
        ($p-bad-sample (mil:compile ((mil:grade Prob (mil:select sample 1 (mil:alt (a b))))) ()))
        ($p-bad-unann (mil:compile ((mil:select threshold 2 (mil:alt (a b)))) ()))
        ($p-ok-crisp (mil:compile ((mil:grade Crisp (mil:select argmax score (mil:alt (a b))))) ()))
        ($p-ok-trop (mil:compile ((mil:grade TropicalMax (mil:select threshold 2 (mil:alt (a b))))) ()))
        ($p-ok-cert (mil:compile ((mil:grade (certified selective_sum CustomMax) (mil:select argmax score (mil:alt (a b))))) ()))
        ($eval-refused (mil:eval $p-bad-argmax (mil:lit 1) 10)))
   (let* (($_1 (test:assert C02a_refuse_argmax_over_NatBag (not (mil:admitted? $p-bad-argmax)) (mil:refusal-reason $p-bad-argmax)))
          ($_2 (test:assert C02b_refuse_sample_over_Prob (not (mil:admitted? $p-bad-sample)) (mil:refusal-reason $p-bad-sample)))
          ($_3 (test:assert C02c_refuse_threshold_unannotated (not (mil:admitted? $p-bad-unann)) (mil:refusal-reason $p-bad-unann)))
          ($_4 (test:assert C02d_admit_Crisp (mil:admitted? $p-ok-crisp) Crisp))
          ($_5 (test:assert C02e_admit_TropicalMax (mil:admitted? $p-ok-trop) TropicalMax))
          ($_6 (test:assert C02f_admit_certified_selective_sum (mil:admitted? $p-ok-cert) selective_sum))
          ($_7 (test:assert C02g_fail_closed_eval_refused (mil-core:has-head $eval-refused MilUnadmittedV1) $eval-refused)))
     done))

; C03: Negative-observation sealing guard (open-world unsealed refusal vs sealed vs closed-world vs cyclic refusal)
!(let* (($p-open (mil:compile
                   ((mil:clause Default ((n Name)) ((mil:not-query listed (n))) (mil:query kindOf (n Other))))
                   (open-world)))
        (($st-o $ov-o $c-o $g-o) (report-summary-fields $p-open))
        ($p-open-sealed (mil:compile
                          ((mil:clause Default ((n Name)) ((mil:not-query listed (n))) (mil:query kindOf (n Other))))
                          (open-world (sealed (listed)))))
        (($st-os $ov-os $c-os $g-os) (report-summary-fields $p-open-sealed))
        ($p-closed (mil:compile
                     ((mil:clause Default ((n Name)) ((mil:not-query listed (n))) (mil:query kindOf (n Other))))
                     (closed-world)))
        (($st-c $ov-c $c-c $g-c) (report-summary-fields $p-closed))
        ($p-cycle (mil:compile
                    ((mil:clause P ((x T)) ((mil:not-query q (x))) (mil:query p (x)))
                     (mil:clause Q ((x T)) ((mil:query p (x))) (mil:query q (x))))
                    ())))
   (let* (($_1 (test:assert C03a_open_world_neg_unsealed_refused
                 (and (== $st-o Refused) (mil-core:tuple-member (open-world-negation-sealed False) $g-o))
                 ($st-o $g-o (mil:refusal-reason $p-open))))
          ($_1b (test:assert C03a2_open_world_neg_explicitly_sealed_admitted
                  (and (== $st-os Admitted) (mil-core:tuple-member (open-world-negation-sealed True) $g-os))
                  ($st-os $g-os)))
          ($_2 (test:assert C03b_closed_world_neg_sealed
                 (and (== $st-c Admitted) (mil-core:tuple-member (open-world-negation-sealed True) $g-c))
                 $g-c))
          ($_3 (test:assert C03c_cyclic_negation_refused (not (mil:admitted? $p-cycle))
                 (mil:refusal-reason $p-cycle))))
     done))

; C04: Anti-Prolog regional priority + strict opt-in R7 + deterministic R6 par
!(let* (($e-r0 (mil:classify-item (mil:fn inc (x) (mil:arith petta + (x 1)))))
        ($e-r2 (mil:classify-item (mil:clause Edge ((x N) (y N)) ((mil:query edge (x y))) (mil:query path (x y)))))
        ($e-r3 (mil:classify-item (mil:transform step room (, (take (a)) (absent (b))) (make (c)) room)))
        ($e-r4 (mil:classify-item (mil:fn lam (x) (mil:bind (y) (pair x y)))))
        ($e-r5 (mil:classify-item (mil:observe proof (has Zero Nat))))
        ($e-r6-ok (mil:classify-item (mil:par ((mil:lit 1) (mil:lit 2)))))
        ($e-r6-bad (mil:classify-item (mil:par ((mil:transform t s (take (a)) (make (b)) s) (mil:lit 2)))))
        ($e-r7-bad (mil:classify-item (mil:fn f (x) (foreign raw-call x))))
        ($e-r7-ok (mil:classify-item (mil:foreign-opt-in c-blas (gemm a b)))))
   (let* (($r0 (mil-core:tuple-nth 2 (cdr-atom $e-r0)))
          ($r2 (mil-core:tuple-nth 2 (cdr-atom $e-r2)))
          ($r3 (mil-core:tuple-nth 2 (cdr-atom $e-r3)))
          ($r4 (mil-core:tuple-nth 2 (cdr-atom $e-r4)))
          ($r5 (mil-core:tuple-nth 2 (cdr-atom $e-r5)))
          ($r6-ok (mil-core:tuple-nth 2 (cdr-atom $e-r6-ok)))
          ($r6-bad (mil-core:tuple-nth 2 (cdr-atom $e-r6-bad)))
          ($r7-bad (mil-core:tuple-nth 2 (cdr-atom $e-r7-bad)))
          ($r7-ok (mil-core:tuple-nth 2 (cdr-atom $e-r7-ok))))
     (test:assert C04_MAM_regions_anti_prolog_and_R7_optin
       (and (== $r0 R0)
        (and (== $r2 R2)
         (and (== $r3 R3)
          (and (== $r4 R4)
           (and (== $r5 R5)
            (and (== $r6-ok R6)
             (and (== $r6-bad Refused)
              (and (== $r7-bad Refused)
                   (== $r7-ok R7)))))))))
       ((R0 $r0) (R2 $r2) (R3 $r3) (R4 $r4) (R5 $r5) (R6ok $r6-ok) (R6bad $r6-bad) (R7auto $r7-bad) (R7opt $r7-ok)))))

; =============================================================================
; GROUP D: Store Hooks (Duplicates, PeTTa remove-all vs HE remove-one, Monotonic Epoch)
; =============================================================================
!(println! "=== GROUP D: Store Hooks, Removal Polarities & Monotonic Epochs ===")

!(let* (($s (mil:store:new bag))
        ($e0 (mil:store:epoch $s))
        ($e1 (mil:store:add $s (tok a)))
        ($e2 (mil:store:add $s (tok a)))
        ($e3 (mil:store:add $s (tok b)))
        ($head-hits (sort-atom (collapse (mil:store:lookup-head $s tok 1))))
        ; HE remove-one: hit removes exactly ONE copy and returns (), bumping epoch
        ($rm1 (mil:store:remove-one $s (tok a)))
        ($e4 (mil:store:epoch $s))
        ($after-rm1 (sort-atom (collapse (mil:store:match $s (tok $x) $x))))
        ; HE remove-one: open var MUST NOT unify & delete ground atoms, epoch unchanged
        ($rm-var (mil:store:remove-one $s (tok $z)))
        ($e5 (mil:store:epoch $s))
        ; HE remove-one: miss returns (), epoch unchanged
        ($rm-miss (mil:store:remove-one $s (tok nope)))
        ($e6 (mil:store:epoch $s))
        ; PeTTa remove-all: removes ALL matching copies
        ($_d1 (mil:store:add $s (dup x)))
        ($_d2 (mil:store:add $s (dup x)))
        ($ra (mil:store:remove-all $s (dup x)))
        ($left-dup (collapse (mil:store:match $s (dup $v) $v)))
        ; Monotonic epoch: add -> remove -> re-add STILL invalidates earlier epoch!
        ($ek1 (mil:store:add $s (item k)))
        ($_rk (mil:store:remove-one $s (item k)))
        ($ek2 (mil:store:add $s (item k)))
        ($valid-old (mil:store:valid-epoch $s $ek1))
        ($valid-cur (mil:store:valid-epoch $s $ek2))
        ; Latest keyed map hook
        ($_k1 (mil:store:add $s (kv mode fast)))
        ($_k2 (mil:store:add $s (kv mode safe)))
        ($latest-mode (collapse (mil:store:latest $s mode))))
   (let* (($_1 (test:assert D01_store_init_and_add_epoch (and (== $e0 0) (and (== $e1 1) (== $e3 3))) ($e0 $e1 $e2 $e3)))
          ($_2 (test:assert-eq D02_lookup_head_multiplicity $head-hits ((tok a) (tok a) (tok b))))
          ($_3 (test:assert D03a_HE_remove_one_hit (and (== $rm1 ()) (and (== $e4 4) (== $after-rm1 (a b)))) ($rm1 $e4 $after-rm1)))
          ($_4 (test:assert D03b_HE_remove_one_no_unify_and_miss (and (== $rm-var ()) (and (== $e5 4) (and (== $rm-miss ()) (== $e6 4)))) ($e5 $e6)))
          ($_5 (test:assert D04_PeTTa_remove_all (and (== $ra True) (== $left-dup ())) ($ra $left-dup)))
          ($_6 (test:assert D05_monotonic_epoch_remove_readd (and (> $ek2 $ek1) (and (== $valid-old False) (== $valid-cur True))) ($ek1 $ek2 $valid-old $valid-cur)))
          ($_7 (test:assert-eq D06_store_latest $latest-mode (safe))))
     done))

; =============================================================================
; GROUP E: w10 PeTTa-CBV Interface Controls (Raw Atom Params, Held cond, Dialect Arith)
; =============================================================================
!(println! "=== GROUP E: w10 PeTTa-CBV Controls (Raw Match, Held Cond, Dialect Arith) ===")

; E01: Active exploding rules on pattern/template heads MUST NOT fire eagerly!
(= (boom-edge $x $y) (BOOM-EDGE $x $y))
(= (boom-pair $x $y) (BOOM-PAIR $x $y))
!(let* (($s (mil:store:new bag))
        ($_1 (mil:store:add $s (boom-edge a b)))
        ($_2 (mil:store:add $s (boom-edge b c)))
        ($matched (sort-atom (collapse (mil:store:match $s (boom-edge $x $y) (boom-pair $y $x))))))
   (test:assert-eq E01_raw_atom_match_no_eager_eval (repr $matched) "((boom-pair b a) (boom-pair c b))"))

; E02: Held conditional mil:cond NEVER evaluates untaken branch (side effect + div0 trap!)
!(bind! &cond-trap (new-space))
!(add-atom &cond-trap (hits 0))
(= (fire-cond-trap)
   (let* (($_1 (remove-atom &cond-trap (hits 0)))
          ($_2 (add-atom &cond-trap (hits 99))))
     (/ 1 0)))
!(let* (($r-true (mil:cond True (+ 10 20) (fire-cond-trap)))
        ($r-false (mil:cond False (fire-cond-trap) (+ 3 4)))
        ($trap-hits (car-atom (collapse (match &cond-trap (hits $n) $n)))))
   (test:assert E02_held_cond_never_runs_dead_branch
     (and (== $r-true 30) (and (== $r-false 7) (== $trap-hits 0)))
     ($r-true $r-false $trap-hits)))

; E03: Dialect-aware mil:arith:eval (petta vs he, evaluated payloads, errors)
!(let* (($a-add (mil:arith:eval petta + (2 3)))
        ($a-pdiv (mil:arith:eval petta / (7 2)))
        ($a-hdiv (mil:arith:eval he / (7 2)))
        ($a-pdiv0 (mil:arith:eval petta / (1 0)))
        ($a-hdiv0 (mil:arith:eval he / (1 0)))
        ($imin (- (- 0 9223372036854775807) 1))
        ($a-hovf (mil:arith:eval he / ($imin -1)))
        ($a-pfovf (mil:arith:eval petta * (1e308 10.0)))
        ($a-hfovf (mil:arith:eval he * (1e308 10.0)))
        ($a-pbool (mil:arith:eval petta < (1 2)))
        ($a-hbool (mil:arith:eval he < (1 2)))
        ($a-badty (mil:arith:eval petta + ("abc" 1)))
        ($a-badop (mil:arith:eval petta unknown-op (1 2))))
   (let* (($_1 (test:assert-eq E03a_arith_evaluated_add $a-add (MilValV1 5)))
          ($_2 (test:assert E03b_arith_div_dialects (and (== $a-pdiv (MilValV1 3.5)) (== $a-hdiv (MilValV1 3))) ($a-pdiv $a-hdiv)))
          ($_3 (test:assert E03c_arith_div0 (and (mil-core:has-head $a-pdiv0 MilErrV1)
                                             (and (== (mil-core:tuple-nth 0 (cdr-atom $a-pdiv0)) DivisionByZero)
                                                  (== (mil-core:tuple-nth 0 (cdr-atom $a-hdiv0)) DivisionByZero)))
                 ($a-pdiv0 $a-hdiv0)))
          ($_4 (test:assert E03d_arith_he_int_overflow (and (mil-core:has-head $a-hovf MilErrV1)
                                                            (== (mil-core:tuple-nth 0 (cdr-atom $a-hovf)) IntegerOverflow))
                 $a-hovf))
          ($_5 (test:assert E03e_arith_float_overflow_dialect_split
                 (and (and (mil-core:has-head $a-pfovf MilErrV1) (== (mil-core:tuple-nth 0 (cdr-atom $a-pfovf)) FloatOverflow))
                      (and (mil-core:has-head $a-hfovf MilValV1) (isinf-math (car-atom (cdr-atom $a-hfovf)))))
                 ($a-pfovf $a-hfovf)))
          ($_6 (test:assert E03f_arith_bools_and_errors
                 (and (== $a-pbool (MilValV1 true))
                  (and (== $a-hbool (MilValV1 True))
                   (and (== (mil-core:tuple-nth 0 (cdr-atom $a-badty)) BadArgType)
                        (== (mil-core:tuple-nth 0 (cdr-atom $a-badop)) UnsupportedOp))))
                 ($a-pbool $a-hbool $a-badty $a-badop))))
     done))

; =============================================================================
; GROUP F: HO Polarity (seal-except vs seal-only), Capture Avoidance, Alpha-Eq
; =============================================================================
!(println! "=== GROUP F: HO Binding Polarity, Capture-Avoiding Subst & Alpha-Eq ===")

; F01: HE seal-except vs PeTTa seal-only
!(let* (($se (mil:ho:seal-except ($x) (p $x $y $x)))
        (($sh $sa1 $sa2 $sa3) $se)
        ($so (mil:ho:seal-only ($x) (p $x $y $x)))
        (($oh $oa1 $oa2 $oa3) $so))
   (let* (($_1 (test:assert F01_HE_seal_except
                 (and (== $sh p)
                  (and (is-var $sa1)
                   (and (== $sa1 $x)
                    (and (== $sa3 $x)
                     (and (is-var $sa2) (not (== $sa2 $y)))))))
                 $se))
          ($_2 (test:assert F02_PeTTa_seal_only
                 (and (== $oh p)
                  (and (is-var $oa1)
                   (and (not (== $oa1 $x))
                    (and (== $oa1 $oa3)
                     (and (is-var $oa2) (== $oa2 $y))))))
                 $so)))
     done))

; F03: Capture-avoiding subst & alpha-equivalence
!(let* (($cap-var (mil:ho:subst (mil:bind ($y) (pair $x $y)) $x $y))
        ((mil:bind ($bv) (pair $p1 $p2)) $cap-var)
        ($cap-sym (mil:ho:subst (mil:bind (y) (pair x y)) x y))
        ((mil:bind ($sbv) (pair $sp1 $sp2)) $cap-sym)
        ($shadow (mil:ho:subst (mil:bind (x) (pair x z)) x 99))
        ($aeq1 (mil:ho:alpha-eq (mil:bind (x) (f x y)) (mil:bind (z) (f z y))))
        ($aeq2 (mil:ho:alpha-eq (mil:bind (x) (f x y)) (mil:bind (z) (f z w))))
        ($aeq3 (mil:ho:alpha-eq (@ $k) $k)))
   (let* (($_1 (test:assert F03a_capture_avoiding_metta_vars
                 (and (is-var $bv) (and (not (== $bv $y)) (and (== $p1 $y) (== $p2 $bv))))
                 $cap-var))
          ($_2 (test:assert F03b_capture_avoiding_sym_vars
                 (and (not (== $sbv y)) (and (== $sp1 y) (== $sp2 $sbv)))
                 $cap-sym))
          ($_3 (test:assert-eq F03c_shadowed_subst_unchanged $shadow (mil:bind (x) (pair x z))))
          ($_4 (test:assert F03d_alpha_eq_controls (and (== $aeq1 True) (and (== $aeq2 False) (== $aeq3 False))) ($aeq1 $aeq2 $aeq3))))
     done))

; =============================================================================
; GROUP G: Choice (once vs bag), Bounded Work on Infinite Stream, Linear Coin, Let Modes
; =============================================================================
!(println! "=== GROUP G: Choice, Bounded Infinite Stream, Linear Coin & Let Modes ===")

(= (three-choices) a)
(= (three-choices) b)
(= (three-choices) c)
(= (nats-stream $n) $n)
(= (nats-stream $n) (nats-stream (+ $n 1)))

; G01: once vs unordered bag
!(let* (($bag (sort-atom (mil:choice:bag (three-choices))))
        ($one (mil:choice:once (three-choices))))
   (test:assert G01_once_vs_bag (and (== $bag (a b c)) (== (size-atom $one) 1)) (bag $bag once $one)))

; G02: Real bounded work stream on INFINITE recursive stream (nats-stream 0) + finite completion
!(let* (($inf1 (mil:choice:budget 3 (nats-stream 0)))
        ((MilPendingV1 $ic1 $iv1 $is1) $inf1)
        ($inf2 (mil:choice:resume $inf1 2))
        ((MilPendingV1 $ic2 $iv2 $is2) $inf2)
        ($fin1 (mil:choice:budget 2 (three-choices)))
        ((MilPendingV1 $fc1 $fv1 $fs1) $fin1)
        ($fin2 (mil:choice:resume $fin1 5))
        ((MilCompleteV1 $fv2 $fs2) $fin2))
   (let* (($_1 (test:assert G02a_infinite_stream_bounded_resume (and (== $iv1 (0 1 2)) (== $iv2 (3 4))) ($iv1 $iv2)))
          ($_2 (test:assert G02b_finite_stream_pending_to_complete (and (== (size-atom $fv1) 2) (== (size-atom $fv2) 1)) ($fv1 $fv2))))
     done))

; G03: Linear coin conflict refusal under `all` via mil:commit
!(let* (($m (mil:store:new bag))
        ($_1 (mil:store:add $m (coin c1)))
        ($_2 (mil:store:add $m (wants u1)))
        ($_3 (mil:store:add $m (wants u2)))
        ($ep-before (mil:store:epoch $m))
        ; Two buyers both trying to take ONE coin under `all`: refused as a whole!
        ($all-cnt (mil:commit $m (, (all (wants $u)) (take (coin $c))) (bought $u $c) $m))
        ($ep-after-refuse (mil:store:epoch $m))
        ($coins-after-refuse (collapse (mil:store:match $m (coin $c) $c)))
        ; Single buyer succeeds once, second attempt fails!
        ($one-cnt (mil:commit $m (, (wants $u) (take (coin $c))) (bought $u $c) $m))
        ($two-cnt (mil:commit $m (, (wants $u) (take (coin $c))) (bought $u $c) $m))
        ($coins-after-buy (collapse (mil:store:match $m (coin $c) $c)))
        ($bought (collapse (mil:store:match $m (bought $u $c) $u))))
   (test:assert G03_linear_coin_all_conflict_refusal
     (and (== $all-cnt 0)
      (and (== $ep-after-refuse $ep-before)
       (and (== $coins-after-refuse (c1))
        (and (== $one-cnt 1)
         (and (== $two-cnt 0)
          (and (== $coins-after-buy ())
               (== (size-atom $bought) 1)))))))
     (all $all-cnt one $one-cnt two $two-cnt coins $coins-after-buy bought $bought)))

; G04: mil:let unify (non-shadowing -> empty) vs lexical (shadowing -> 2)
!(let* (($p (mil:compile () ()))
        ($r-unify-conflict (mil:eval $p (mil:let unify x 1 (mil:let unify x 2 x)) 20))
        ($r-unify-agree (mil:eval $p (mil:let unify x 1 (mil:let unify x 1 x)) 20))
        ($r-lexical-shadow (mil:eval $p (mil:let lexical x 1 (mil:let lexical x 2 x)) 20))
        ((MilCompleteV1 $a1 $_s1) $r-unify-conflict)
        ((MilCompleteV1 $a2 $_s2) $r-unify-agree)
        ((MilCompleteV1 $a3 $_s3) $r-lexical-shadow))
   (test:assert G04_mil_let_unify_vs_lexical
     (and (== $a1 ()) (and (== $a2 (1)) (== $a3 (2))))
     (unify-conflict $a1 unify-agree $a2 lexical-shadow $a3)))

; =============================================================================
; GROUP H: Dependent.module (Core) Proof Service & AbsentJudgments Query
; =============================================================================
!(println! "=== GROUP H: Dependent.module (Core) Prove/Resume/Check/Infer & Table Query ===")

!(let* (($dep (mil:load-module "langdef/relay/Dependent.module" "Core" LNil))
        ; H01: Cut Pending (budget=1 cuts search cleanly)
        ($cut (mil:prove $dep 1 (has ("Zero") $T)))
        ; H02: Recover Complete via mil:resume with budget=5000!
        ($rec (mil:resume $cut 5000))
        ((MilProofV1 (MilCompleteV1 $rec-ans $rec-stats) $proof) $rec)
        ; H03: Good Checked (verify the real generated proof against ("Zero") : ("Nat"))
        ($good (mil:check $dep 5000 (claim has ("proof:AtHome" ("proof:Initial" ("Here"))) ("Zero") ("Nat"))))
        ((MilCompleteV1 $good-ans $_gs) $good)
        ; H04: Wrong NoAnswer (verify the same proof against wrong type ("Bool"))
        ($wrong (mil:check $dep 5000 (claim has ("proof:AtHome" ("proof:Initial" ("Here"))) ("Zero") ("Bool"))))
        ((MilCompleteV1 $wrong-ans $_ws) $wrong)
        ; H05: HO lambda type inference via mil:infer
        ($lam (mil:infer $dep 5000 has (("Lam" ("Nat") (x. x)))))
        ((MilCompleteV1 $lam-ans $_ls) $lam))
   (let* (($_1 (test:assert H01_Dependent_Cut_Pending (mil-core:has-head $cut MilPendingV1) $cut))
          ($_2 (test:assert H02_Dependent_Recover_Complete
                 (and (== $rec-ans (("Nat"))) (== $proof ("proof:AtHome" ("proof:Initial" ("Here")))))
                 (ans $rec-ans proof $proof)))
          ($_3 (test:assert-eq H03_Dependent_Good_Checked $good-ans (Checked)))
          ($_4 (test:assert-eq H04_Dependent_Wrong_NoAnswer $wrong-ans (NoAnswer)))
          ($_5 (test:assert-eq H05_Dependent_HO_Lam_Infer $lam-ans (("Pi" ("Nat") (x. ("Nat")))))))
     done))

; H06: absent_judgments.module Table query with stratified negation
!(let* (($tbl (mil:load-module "tests/tcalc/absent_judgments.module" "Table" LNil))
        ($qa (mil:query $tbl all 5000 (kindOf ("A"))))
        ($qc (mil:query $tbl all 5000 (kindOf ("C"))))
        ((MilCompleteV1 $aa $_sa) $qa)
        ((MilCompleteV1 $ac $_sc) $qc))
   (test:assert H06_Table_stratified_negation_query
     (and (== $aa (("One"))) (== $ac (("Other"))))
     (A $aa C $ac)))

; =============================================================================
; GROUP I: Strict Unfinished/Cyclic Precedence Controls (Frozen Fixture Suite)
; =============================================================================
!(println! "=== GROUP I: Strict Unfinished/Cyclic Precedence (No False Success!) ===")

; I01: Frozen two-wave bounded_plans.module "Plans" exact partial/complete regression (native-R2!):
;   budget=2  -> MilPendingV1 (3 partial Wave-1 plans, finished=false, lane=native-R2)
;   resume 3  -> MilPendingV1 (8 uncertified plans, finished=false, lane=native-R2)
;   resume 50 -> MilCompleteV1 (all 8 plans, finished=true, lane=native-R2)
!(let* (($bp (mil:load-module "tests/metta_il/fixtures/bounded_plans.module" "Plans" LNil))
        ($r2 (mil:infer $bp 2 plans ()))
        ($r3 (mil:resume $r2 3))
        ($r50 (mil:resume $r2 50))
        ($q-all-2 (mil:query $bp all 2 (plans $x)))
        ($q-once-2 (mil:query $bp once 2 (plans $x)))
        ($q-at2-2 (mil:query $bp (at-most 2) 2 (plans $x)))
        ($q-at6-2 (mil:query $bp (at-most 6) 2 (plans $x))))
   (let* (($_1 (test:assert I01a_BoundedPlans_b2_Pending_3_partial
                 (if (mil-core:has-head $r2 MilPendingV1)
                     (let (MilPendingV1 $c1 $p1 $s1) $r2
                       (if (== (size-atom $p1) 3)
                           (if (== (mil-svc:find-stat finished (cdr-atom $s1) true) false)
                               (== (mil-svc:find-stat lane (cdr-atom $s1) none) native-R2)
                               False)
                           False))
                     False)
                 (head (car-atom $r2) partial-count (size-atom (mil-core:tuple-nth 1 (cdr-atom $r2))))))
          ($_2 (test:assert I01b_BoundedPlans_resume_b3_still_Pending_8
                 (if (mil-core:has-head $r3 MilPendingV1)
                     (let (MilPendingV1 $c2 $p2 $s2) $r3
                       (if (== (size-atom $p2) 8)
                           (== (mil-svc:find-stat finished (cdr-atom $s2) true) false)
                           False))
                     False)
                 (head (car-atom $r3) partial-count (size-atom (mil-core:tuple-nth 1 (cdr-atom $r3))))))
          ($_3 (test:assert I01c_BoundedPlans_resume_b50_Complete_8
                 (if (mil-core:has-head $r50 MilCompleteV1)
                     (let (MilCompleteV1 $a3 $s3) $r50
                       (if (== (size-atom $a3) 8)
                           (if (== (mil-svc:find-stat finished (cdr-atom $s3) false) true)
                               (== (mil-svc:find-stat lane (cdr-atom $s3) none) native-R2)
                               False)
                           False))
                     False)
                 (head (car-atom $r50) answer-count (size-atom (mil-core:tuple-nth 0 (cdr-atom $r50))))))
          ($_4 (test:assert I02a_query_all_unfinished_Pending_3
                 (if (mil-core:has-head $q-all-2 MilPendingV1)
                     (== (size-atom (mil-core:tuple-nth 1 (cdr-atom $q-all-2))) 3)
                     False)
                 (car-atom $q-all-2)))
          ($_5 (test:assert I02b_query_once_completes_early
                 (if (mil-core:has-head $q-once-2 MilCompleteV1)
                     (== (size-atom (mil-core:tuple-nth 0 (cdr-atom $q-once-2))) 1)
                     False)
                 (car-atom $q-once-2)))
          ($_6 (test:assert I02c_query_at_most_2_completes_at_2
                 (if (mil-core:has-head $q-at2-2 MilCompleteV1)
                     (== (size-atom (mil-core:tuple-nth 0 (cdr-atom $q-at2-2))) 2)
                     False)
                 (car-atom $q-at2-2)))
          ($_7 (test:assert I02d_query_at_most_6_Pending_when_only_3_found
                 (if (mil-core:has-head $q-at6-2 MilPendingV1)
                     (== (size-atom (mil-core:tuple-nth 1 (cdr-atom $q-at6-2))) 3)
                     False)
                 (car-atom $q-at6-2))))
     done))

; I03: Unbounded / cyclic search negative controls on mil:query, mil:check, mil:prove
!(let* (($srch (mil:load-module "tests/tcalc/absent_judgments.module" "Searches" LNil))
        ($q-endless (mil:query $srch all 200 (endless ("Zero"))))
        ($c-endless (mil:check $srch 200 (endless ("Zero"))))
        ($p-found (mil:prove $srch 200 (found ("Zero")))))
   (let* (($_1 (test:assert I03a_unbounded_query_returns_Pending (mil-core:has-head $q-endless MilPendingV1) (car-atom $q-endless)))
          ($_2 (test:assert I03b_unbounded_check_no_false_NoAnswer (mil-core:has-head $c-endless MilPendingV1) (car-atom $c-endless)))
          ($_3 (test:assert I03c_unbounded_prove_returns_Pending_not_truncated_Proof (mil-core:has-head $p-found MilPendingV1) (car-atom $p-found))))
     done))

; I04: mil:eval step-budget cutoff returns MilPendingV1 (never false MilCompleteV1 ()), resumes cleanly!
!(let* (($p-cnt (mil:compile
                  ((mil:fn countdown (n)
                     (mil:if (mil:arith petta == (n 0))
                             (mil:lit done)
                             (mil:call countdown ((mil:arith petta - (n 1)))))))
                  ()))
        ($e-cut (mil:eval $p-cnt (mil:call countdown (5)) 3))
        ($e-ok (mil:resume $e-cut 40)))
   (let* (($_1 (test:assert I04a_eval_step_cutoff_Pending (mil-core:has-head $e-cut MilPendingV1) (car-atom $e-cut)))
          ($_2 (test:assert I04b_eval_resume_Complete
                 (if (mil-core:has-head $e-ok MilCompleteV1)
                     (== (mil-core:tuple-nth 0 (cdr-atom $e-ok)) (done))
                     False)
                 $e-ok)))
     done))

; =============================================================================
; GROUP J: Hardened Invariant Controls (Alpha-Eq, Capture, Store/Commit, Soundness, Ground Outputs)
; =============================================================================
!(println! "=== GROUP J: Hardened Invariant Controls ===")

; J01: Symmetric nearest-binder alpha-eq shadowing in both directions -> false, false
!(let* (($ab (mil:ho:alpha-eq (mil:bind (a) (mil:bind (b) a)) (mil:bind (x) (mil:bind (x) x))))
        ($ba (mil:ho:alpha-eq (mil:bind (x) (mil:bind (x) x)) (mil:bind (a) (mil:bind (b) a))))
        ($ok (mil:ho:alpha-eq (mil:bind (a) (mil:bind (b) b)) (mil:bind (x) (mil:bind (x) x)))))
   (test:assert J01_alpha_eq_shadowing_symmetric (if (not $ab) (if (not $ba) $ok False) False) ($ab $ba $ok)))

; J02: mil:ho:subst avoids capturing pre-existing generated-looking free name (e.g. y_mil_<next>)!
!(let* (($next-id (+ (car-atom (collapse (match &mil-fresh-space (fresh-seq $n) $n))) 1))
        ($trap (str:string->symbol (format-args "y_mil_{}" ($next-id))))
        ($body (mil:bind (y) (p x y $trap)))
        ($res (mil-ho:subst-impl $body x y)))
   (test:assert J02_subst_avoids_preexisting_fresh_name
     (if (mil-core:has-head $res mil:bind)
         (let* (($bv (car-atom (mil-core:tuple-nth 0 (cdr-atom $res))))
                ($inner (mil-core:tuple-nth 1 (cdr-atom $res))))
           (if (not (== $bv $trap))
               (== $inner (p y $bv $trap))
               False))
         False)
     (trap $trap res $res)))

; J03: mil:store:remove-one never unifies open row (tok $x) when deleting (tok a)
!(let* (($s (mil:store:new bag))
        ($_1 (mil:store:add $s (tok $x)))
        ($_2 (mil:store:add $s (tok a)))
        ($_3 (mil:store:remove-one $s (tok a)))
        ($rem (collapse (mil:store:lookup-head $s tok 1))))
   (test:assert J03_remove_one_preserves_open_row
     (if (== (size-atom $rem) 1)
         (let $r0 (car-atom $rem)
           (if (mil-core:has-head $r0 tok)
               (is-var (car-atom (cdr-atom $r0)))
               False))
         False)
     $rem))

; J04: mil:store:latest resyncs cleanly after remove-one and remove-all
!(let* (($s (mil:store:new bag))
        ($_1 (mil:store:add $s (kv k 1)))
        ($_2 (mil:store:add $s (kv k 2)))
        ($l0 (collapse (mil:store:latest $s k)))
        ($_3 (mil:store:remove-one $s (kv k 2)))
        ($l1 (collapse (mil:store:latest $s k)))
        ($_4 (mil:store:remove-all $s (kv k $v)))
        ($l2 (collapse (mil:store:latest $s k))))
   (test:assert J04_latest_resyncs_on_removals
     (if (== $l0 (2)) (if (== $l1 (1)) (== $l2 ()) False) False)
     ($l0 -> $l1 -> $l2)))

; J05: mil:commit read-only epoch stability, raw-dest source sync, set-dest dedup & latest
!(let* (($src (mil:store:new bag))
        ($raw (new-space))
        ($_1 (mil:store:add $src (kv k 1)))
        ($e0 (mil:store:epoch $src))
        ($ro (mil:commit $src (read (kv k $v)) $v caller))
        ($e1 (mil:store:epoch $src))
        ($mv (mil:commit $src (take (kv k $v)) (kv k $v) $raw))
        ($e2 (mil:store:epoch $src))
        ($sl (collapse (mil:store:latest $src k)))
        ($sh (collapse (mil:store:lookup-head $src kv 2)))
        ($src2 (mil:store:new bag))
        ($setd (mil:store:new set))
        ($_2 (mil:store:add $setd (kv k 1)))
        ($de0 (mil:store:epoch $setd))
        ($_3 (mil:store:add $src2 (go 1)))
        ($cdup (mil:commit $src2 (read (go 1)) (kv k 1) $setd))
        ($de1 (mil:store:epoch $setd))
        ($set-h1 (collapse (mil:store:lookup-head $setd kv 2)))
        ($cnew (mil:commit $src2 (take (go 1)) (kv k 2) $setd))
        ($de2 (mil:store:epoch $setd))
        ($set-lat (collapse (mil:store:latest $setd k))))
   (let* (($_a (test:assert J05a_commit_readonly_no_epoch_bump (if (== $ro (1)) (== $e0 $e1) False) ($e0 $e1 $ro)))
          ($_b (test:assert J05b_commit_raw_dest_syncs_source (if (> $e2 $e1) (if (== $sl ()) (== $sh ()) False) False) ($e2 $sl $sh)))
          ($_c (test:assert J05c_commit_set_dest_dedup_and_latest
                 (if (== $de0 $de1)
                     (if (== $set-h1 ((kv k 1)))
                         (if (> $de2 $de1) (== $set-lat (2)) False)
                         False)
                     False)
                 (dup ($de0 $de1 $set-h1) new ($de2 $set-lat)))))
     done))

; J06: Unsound premise control — (mil:check False) MUST fail check/prove/query!
!(let* (($p-bad (mil:compile ((mil:clause Wrong () ((mil:check False)) (mil:query red (A)))) ()))
        ($c-bad (mil:check $p-bad 100 (red A)))
        ($pr-bad (mil:prove $p-bad 100 (red A)))
        ($q-bad (mil:query $p-bad all 100 (red A)))
        ($p-ok (mil:compile ((mil:clause Right () ((mil:check True)) (mil:query red (A)))) ()))
        ($c-ok (mil:check $p-ok 100 (red A))))
   (test:assert J06_check_False_premise_never_verifies
     (if (if (mil-core:has-head $c-bad MilCompleteV1) (== (mil-core:tuple-nth 0 (cdr-atom $c-bad)) (NoAnswer)) False)
         (if (if (mil-core:has-head $pr-bad MilCompleteV1) (== (mil-core:tuple-nth 0 (cdr-atom $pr-bad)) (NoAnswer)) False)
             (if (if (mil-core:has-head $q-bad MilCompleteV1) (== (mil-core:tuple-nth 0 (cdr-atom $q-bad)) ()) False)
                 (if (mil-core:has-head $c-ok MilCompleteV1) (== (mil-core:tuple-nth 0 (cdr-atom $c-ok)) (Checked)) False)
                 False)
             False)
         False)
     (c-bad $c-bad pr-bad $pr-bad)))

; J07: mil:query enforces ground output constraints (both declared .module & inline!)
!(let* (($tbl (mil:load-module "tests/tcalc/absent_judgments.module" "Table" LNil))
        ($q-mis (mil:query $tbl all 1000 (kindOf ("A") ("Two"))))
        ($q-hit (mil:query $tbl all 1000 (kindOf ("A") ("One"))))
        ($pi (mil:compile ((mil:clause r1 () () (mil:query red (A)))) ()))
        ($qi-mis (mil:query $pi all 1000 (red B)))
        ($qi-hit (mil:query $pi all 1000 (red A)))
        ($qi-var (mil:query $pi all 1000 (red $x))))
   (test:assert J07_query_enforces_ground_outputs
     (if (== (mil-core:tuple-nth 0 (cdr-atom $q-mis)) ())
         (if (== (mil-core:tuple-nth 0 (cdr-atom $q-hit)) (("One")))
             (if (== (mil-core:tuple-nth 0 (cdr-atom $qi-mis)) ())
                 (if (== (mil-core:tuple-nth 0 (cdr-atom $qi-hit)) ((A)))
                     (== (mil-core:tuple-nth 0 (cdr-atom $qi-var)) (A))
                     False)
                 False)
             False)
         False)
     (mod-mis (mil-core:tuple-nth 0 (cdr-atom $q-mis)) inl-mis (mil-core:tuple-nth 0 (cdr-atom $qi-mis)) inl-var (mil-core:tuple-nth 0 (cdr-atom $qi-var)))))

; =============================================================================
; GROUP K: Round-2 Adversarial & HO Binder / Store / Resume Regression Controls
; =============================================================================
!(println! "=== GROUP K: Round-2 Adversarial & HO Binder Controls ===")

; K01: mil:ho:subst de Bruijn (mil:bvar k) shifts across mil:bind (inner bvar 0 untouched!)
!(let $r (mil:ho:subst (mil:bind (y) (pair (mil:bvar 0) (mil:bvar 1))) (mil:bvar 0) (mil:lit arg))
   (test:assert K01_bvar_shift_across_mil_bind
     (== $r (mil:bind (y) (pair (mil:bvar 0) (mil:lit arg))))
     $r))

; K02: mil-step:subst-env is capture-avoiding over mil:bind (shadows bound & avoids free capture!)
!(let* (($r-cap (mil-step:subst-env (mil:bind (y) (pair x y)) ((bind x y))))
        ($r-shd (mil-step:subst-env (mil:bind (y) (pair y y)) ((bind y 99)))))
   (test:assert K02_subst_env_capture_avoiding
     (and (mil:ho:alpha-eq $r-cap (mil:bind (z) (pair y z)))
          (and (not (== $r-cap (mil:bind (y) (pair y y))))
               (== $r-shd (mil:bind (y) (pair y y)))))
     (cap $r-cap shd $r-shd)))

; K03: mil:ho:seal-except never renames bound variables inside mil:bind
!(let $r (mil:ho:seal-except () (pair (mil:var x) (mil:bind (x) (mil:var x))))
   (test:assert K03_seal_except_preserves_bound_var
     (let (pair (mil:var $outer) $inner) $r
       (and (not (== $outer x))
            (== $inner (mil:bind (x) (mil:var x)))))
     $r))

; K04: mil:ho:alpha-eq resets binder env across @ and mil:quote
!(let* (($a1 (mil:ho:alpha-eq (mil:bind (x) (@ x)) (mil:bind (y) (@ y))))
        ($a2 (mil:ho:alpha-eq (mil:bind (x) (mil:quote x)) (mil:bind (y) (mil:quote x))))
        ($a3 (mil:ho:alpha-eq (mil:bind (x) (@ x)) (mil:bind (y) (@ x)))))
   (test:assert K04_alpha_eq_resets_across_quote
     (and (not $a1) (and $a2 $a3))
     ($a1 $a2 $a3)))

; K05: mil:quote-shape treats binary multiplication (* 3 4) as PlainValue, NOT DropExec!
!(let* (($q-bin (mil:quote-shape (* 3 4)))
        ($q-uni (mil:quote-shape (* $k))))
   (test:assert K05_quote_shape_binary_mul_is_plain
     (and (== (car-atom (cdr-atom $q-bin)) PlainValue)
          (== (car-atom (cdr-atom $q-uni)) DropExec))
     (bin $q-bin uni $q-uni)))

; K06: Role-explicit quotation substitution (subst-guest vs default subst vs subst-with-quotes)
!(let* (($sg (mil:ho:subst-guest (pair (@ x) (mil:quote x)) x v))
        ($sd (mil:ho:subst (pair (@ x) (mil:quote x)) x v))
        ($sw (mil:ho:subst-with-quotes (myq) (pair (myq x) (@ x)) x v)))
   (test:assert K06_role_explicit_quotation_subst
     (and (== $sg (pair (@ v) (mil:quote x)))
          (and (== $sd (pair (@ x) (mil:quote x)))
               (== $sw (pair (myq x) (@ v)))))
     (guest $sg def $sd custom $sw)))

; K07: Bounded Plans once / (at-most 2) / (at-most 5) resume 0 -> 1 -> 2 -> 50 with $x and _ wildcard
!(let* (($bp (mil:load-module "tests/metta_il/fixtures/bounded_plans.module" "Plans" LNil))
        ($o0 (mil:query $bp once 0 (plans _)))
        ($o1 (mil:resume $o0 1))
        ($o50 (mil:resume $o1 50))
        ($m0 (mil:query $bp (at-most 2) 0 (plans $x)))
        ($m1 (mil:resume $m0 1))
        ($m50 (mil:resume $m1 50))
        ($w0 (mil:query $bp (at-most 5) 0 (plans _)))
        ($w2 (mil:resume $w0 2))
        ($w50 (mil:resume $w2 50)))
   (test:assert K07_bounded_plans_once_atmost_resume_and_wildcard
     (if (and (mil-core:has-head $o0 MilPendingV1) (mil-core:has-head $o1 MilPendingV1))
         (if (and (mil-core:has-head $o50 MilCompleteV1) (== (size-atom (mil-core:tuple-nth 0 (cdr-atom $o50))) 1))
             (if (and (mil-core:has-head $m0 MilPendingV1) (and (mil-core:has-head $m1 MilPendingV1)
                      (and (mil-core:has-head $m50 MilCompleteV1) (== (size-atom (mil-core:tuple-nth 0 (cdr-atom $m50))) 2))))
                 (and (mil-core:has-head $w0 MilPendingV1) (and (mil-core:has-head $w2 MilPendingV1)
                      (and (mil-core:has-head $w50 MilCompleteV1) (== (size-atom (mil-core:tuple-nth 0 (cdr-atom $w50))) 5))))
                 False)
             False)
         False)
     (o50 $o50 m50 $m50 w50 $w50)))

; K08: Callee local variable standardization-apart (renaming callee local x -> y is invariant!)
!(let* (($pA (mil:compile
               ((mil:clause H1 () () (mil:query fact (B)))
                (mil:clause Help () ((mil:query fact ((mil:var x)))) (mil:query helper (A)))
                (mil:clause Call () ((mil:query helper ((mil:var x)))) (mil:query caller ((mil:var x)))))
               ()))
        ($pB (mil:compile
               ((mil:clause H1 () () (mil:query fact (B)))
                (mil:clause Help () ((mil:query fact ((mil:var y)))) (mil:query helper (A)))
                (mil:clause Call () ((mil:query helper ((mil:var x)))) (mil:query caller ((mil:var x)))))
               ()))
        ($cA (mil:check $pA 50 (caller A)))
        ($cB (mil:check $pB 50 (caller A))))
   (test:assert K08_callee_local_var_standardization_apart
     (and (mil-core:has-head $cA MilCompleteV1)
          (and (== (mil-core:tuple-nth 0 (cdr-atom $cA)) (Checked))
               (and (mil-core:has-head $cB MilCompleteV1)
                    (== (mil-core:tuple-nth 0 (cdr-atom $cB)) (Checked)))))
     (cA $cA cB $cB)))

; K09: mil:arith distributes over mil:alt (returns BOTH 11 and 12!)
!(let* (($p (mil:compile () ()))
        ($r (mil:eval $p (mil:arith petta + ((mil:alt (1 2)) 10)) 20)))
   (test:assert K09_arith_distributes_over_alt
     (and (mil-core:has-head $r MilCompleteV1)
          (== (mil-core:tuple-nth 0 (cdr-atom $r)) ((MilValV1 11) (MilValV1 12))))
     $r))

; K10: Compiled cache isolation across distinct pid / epoch (mil:revise bumps epoch & pid!)
!(let* (($p0 (mil:load-module "tests/tcalc/absent_judgments.module" "Table" LNil))
        ($p1 (mil:revise $p0 (add-flag cache-rev-tag)))
        ((Pair $pid0 $ep0) (mil-svc:prog-pid-epoch $p0))
        ((Pair $pid1 $ep1) (mil-svc:prog-pid-epoch $p1)))
   (test:assert K10_compiled_cache_pid_epoch_distinct
     (and (not (== $pid0 $pid1)) (> $ep1 $ep0))
     (p0 ($pid0 $ep0) p1 ($pid1 $ep1))))

; K11: mil:store:remove-one preserves variable-head row ($h 1) and removes 1 copy of (tok 1)
!(let* (($s (mil:store:new bag))
        ($e1 (mil:store:add $s ($h 1)))
        ($e2 (mil:store:add $s (tok 1)))
        ($e3 (mil:store:add $s (tok 1)))
        ($_rm (mil:store:remove-one $s (tok 1)))
        ($e4 (mil:store:epoch $s))
        ($rem (collapse (mil:store:match $s $row $row)))
        ($n-tok (size-atom (collapse (let $r (superpose $rem) (if (if (mil-core:is-nonempty-expr $r) (if (not (mil-core:is-var? (car-atom $r))) (== $r (tok 1)) False) False) hit (empty)))))))
   (test:assert K11_remove_one_preserves_variable_head_row
     (and (== $e4 4) (and (== (size-atom $rem) 2) (== $n-tok 1)))
     (ep $e4 rem $rem n-tok $n-tok)))

; =============================================================================
; GROUP L: Slice 2B.1 Surgical Store, Binder, Quotation & Multi-Space Controls
; =============================================================================
!(println! "=== GROUP L: Slice 2B.1 Store, Binder, Quotation & Multi-Space Controls ===")

; L01 (Item #2): Atomic unforgeable Space marker in mil:store:remove-one preserves ($h 1) in BOTH raw space and $hidx!
!(let* (($s (mil:store:new bag))
        ($_a1 (mil:store:add $s ($h 1)))
        ($_a2 (mil:store:add $s (tok 1)))
        ($_rm (mil:store:remove-one $s (tok 1)))
        ($ep (mil:store:epoch $s))
        ($raw-rows (collapse (mil:store:match $s $r $r)))
        ((MilStoreV1 $_k $sp $_ep $hidx $_lidx) $s)
        ($hidx-rows (collapse (get-atoms $hidx)))
        ($tok-in-sp (_minimal-space-contains-exact $sp (tok 1)))
        ($tok-in-hi (_minimal-space-contains-exact $hidx (head-entry tok 1 (tok 1)))))
   (test:assert L01_remove_one_atomic_marker_preserves_var_head_in_space_and_hidx
     (and (== $ep 3)
          (and (== (size-atom $raw-rows) 1)
               (and (== (size-atom $hidx-rows) 1)
                    (and (not $tok-in-sp) (not $tok-in-hi)))))
     (ep $ep raw $raw-rows hidx $hidx-rows tok-sp $tok-in-sp tok-hi $tok-in-hi)))

; L02 (Item #3): Named substitution under mil:bind lifts free (mil:bvar 0) in $val to (mil:bvar 1)!
!(let $res (mil:ho:subst (mil:bind (y) (pair (mil:var x) (mil:bvar 0))) (mil:var x) (mil:bvar 0))
   (test:assert L02_named_subst_lifts_bvar_under_mil_bind
     (== $res (mil:bind (y) (pair (mil:bvar 1) (mil:bvar 0))))
     $res))

; L03 (Item #4): seal-except & seal-only recurse into expression heads AND avoid existing binder names!
!(let* (($se-hd (mil:ho:seal-except () ((mil:var x) (mil:var x))))
        ($so-hd (mil:ho:seal-only ((mil:var x)) ((mil:var x) (mil:var x))))
        ($probe-n (+ (car-atom (collapse (match &mil-fresh-space (fresh-seq $n) $n))) 1))
        ($trap (str:string->symbol (format-args "x_mil_{}" ($probe-n))))
        ($term-so (mil:bind ($trap) (pair (mil:var x) (mil:var $trap))))
        ($res-so (mil:ho:seal-only ((mil:var x)) $term-so))
        ($probe2 (+ (car-atom (collapse (match &mil-fresh-space (fresh-seq $n) $n))) 1))
        ($trap2 (str:string->symbol (format-args "x_mil_{}" ($probe2))))
        ($term-se (mil:bind ($trap2) (pair (mil:var x) (mil:var $trap2))))
        ($res-se (mil:ho:seal-except () $term-se)))
   (test:assert L03_seal_except_and_only_expr_heads_and_avoid_binders
     (let* ((((mil:var $a1) (mil:var $a2)) $se-hd)
            (((mil:var $b1) (mil:var $b2)) $so-hd)
            ((mil:bind ($tb1) (pair (mil:var $nx1) (mil:var $tb1b))) $res-so)
            ((mil:bind ($tb2) (pair (mil:var $nx2) (mil:var $tb2b))) $res-se))
       (and (and (not (== $a1 x)) (== $a1 $a2))
            (and (and (not (== $b1 x)) (== $b1 $b2))
                 (and (and (== $tb1 $trap) (and (== $tb1b $trap) (and (not (== $nx1 x)) (not (== $nx1 $trap)))))
                      (and (== $tb2 $trap2) (and (== $tb2b $trap2) (and (not (== $nx2 x)) (not (== $nx2 $trap2)))))))))
     (se-hd $se-hd so-hd $so-hd res-so $res-so res-se $res-se)))

; L04 (Item #5): Multi-space mil:commit syncs head/latest index & epoch on secondary managed store $b
; while leaving untouched managed store $c unchanged!
!(let* (($a (mil:store:new bag))
        ($b (mil:store:new bag))
        ($c (mil:store:new bag))
        ($dest (mil:store:new bag))
        ($_1 (mil:store:add $a (go 1)))
        ($eb0 (mil:store:add $b (extra 2)))
        ($ec0 (mil:store:add $c (keep 3)))
        ((MilStoreV1 $_bk $bsp $_bep $_bhi $_bli) $b)
        ($_cm (mil:commit $a (, (take (go $x)) (take $bsp (extra $y))) (done $x $y) $dest))
        ($b-head (collapse (mil:store:lookup-head $b extra 1)))
        ($b-valid (mil:store:valid-epoch $b $eb0))
        ($c-valid (mil:store:valid-epoch $c $ec0))
        ($d-done (collapse (mil:store:lookup-head $dest done 2))))
   (test:assert L04_multi_space_commit_syncs_secondary_store
     (and (== $b-head ())
          (and (not $b-valid)
               (and $c-valid (== $d-done ((done 1 2))))))
     (b-head $b-head b-valid $b-valid c-valid $c-valid d-done $d-done)))

; L05 (Item #6): Unary-only @ / mil:quote arity consistency across quote-shape, subst, alpha-eq, and admit!
!(let* (($qs2 (mil:quote-shape (@ x y)))
        ($sub2 (mil:ho:subst (@ x y) x v))
        ($aeq2 (mil:ho:alpha-eq (mil:bind (x) (@ x y)) (mil:bind (z) (@ z y))))
        ($p-bad2 (mil:compile ((mil:fn bad (x) (@ (mil:unsafe-strip-quote (@ x)) second))) ())))
   (test:assert L05_unary_quote_arity_consistency
     (and (== $qs2 (MilQuoteShapeV1 PlainValue (@ x y)))
          (and (== $sub2 (@ v y))
               (and $aeq2 (not (mil:admitted? $p-bad2)))))
     (qs2 $qs2 sub2 $sub2 aeq2 $aeq2 adm (mil:admitted? $p-bad2))))

; =============================================================================
; GROUP M: Slice 2C Precision Audit Controls (Raw Set Dest, Let Quote Alias,
;          subst-env Bvar Lift, Shared Cursor-Alias Forwarding)
; =============================================================================
!(println! "=== GROUP M: Slice 2C Precision Audit Controls ===")

; M01 (Item #4): Raw $sp dest alias of a managed set store in mil:commit enforces
; uniqueness, indexes, and epoch preservation identically to passing $b directly!
!(let* (($a (mil:store:new bag))
        ($b (mil:store:new set))
        ($_1 (mil:store:add $a (go 1)))
        ($eb0 (mil:store:add $b (extra 2)))
        ((MilStoreV1 $_bk $bsp $_bep $_bhi $_bli) $b)
        ($added (mil:commit $a (read (go 1)) (extra 2) $bsp))
        ($b-rows (collapse (mil:store:match $b $r $r)))
        ($b-valid (mil:store:valid-epoch $b $eb0)))
   (test:assert M01_commit_raw_managed_set_dest_enforces_uniqueness_and_epoch
     (and (== $added 0) (and (== $b-rows ((extra 2))) $b-valid))
     (added $added rows $b-rows valid $b-valid)))

; M02 (Item #5): Admission mil:let lexical quote-alias tracking unwraps (mil:var q)
; AND clears q when lexically shadowed by a non-quoted RHS!
!(let* (($p-ref1 (mil:compile ((mil:fn bad1 () (mil:let lexical q (mil:quote x) (mil:call (mil:var q) ())))) ()))
        ($p-ref2 (mil:compile ((mil:fn bad2 () (mil:let lexical (mil:var q) (mil:quote x) (mil:call (mil:var q) ())))) ()))
        ($p-shd1 (mil:compile ((mil:fn ok1 () (mil:let lexical q (mil:quote x) (mil:let lexical q good (mil:call q ()))))) ()))
        ($p-shd2 (mil:compile ((mil:fn ok2 () (mil:let lexical q (mil:quote x) (mil:let lexical q good (mil:call (mil:var q) ()))))) ())))
   (test:assert M02_admit_let_lexical_quote_alias_unwrap_and_shadow
     (and (not (mil:admitted? $p-ref1))
          (and (not (mil:admitted? $p-ref2))
               (and (mil:admitted? $p-shd1) (mil:admitted? $p-shd2))))
     (r1 (mil:admitted? $p-ref1) r2 (mil:admitted? $p-ref2) s1 (mil:admitted? $p-shd1) s2 (mil:admitted? $p-shd2))))

; M03 (Item #8): mil-step:subst-env lifts free (mil:bvar 0) -> (mil:bvar 1) under mil:bind
; for BOTH bare variable $x and explicit (mil:var x)!
!(let* (($p-var (mil:compile ((in s (= (f $x) (mil:bind (y) (pair $x (mil:bvar 0)))))) ()))
        ($p-mvr (mil:compile ((in s (= (f (mil:var x)) (mil:bind (y) (pair (mil:var x) (mil:bvar 0)))))) ()))
        ($s1 (mil:step $p-var s (in s (f (mil:bvar 0)))))
        ($s2 (mil:step $p-mvr s (in s (f (mil:bvar 0))))))
   (test:assert M03_subst_env_lifts_bvar_under_mil_bind
     (and (== $s1 (MilStepV1 s ((in s (mil:bind (y) (pair (mil:bvar 1) (mil:bvar 0)))))))
          (== $s2 (MilStepV1 s ((in s (mil:bind (y) (pair (mil:bvar 1) (mil:bvar 0))))))))
     (s1 $s1 s2 $s2)))

; M04 (Item #9): Shared cursor-alias forwarding in mil:resume — resuming an earlier
; pending alias $p0 after $p0 -> $p1 -> $p2 (complete) returns $p2 immediately,
; and resuming $q0 after $q0 -> $q1 (pending) advances from $q1's frontier!
!(let* (($bp (mil:load-module "tests/metta_il/fixtures/bounded_plans.module" "Plans" LNil))
        ($p0 (mil:query $bp (at-most 2) 0 (plans $x)))
        ($p1 (mil:resume $p0 1))
        ($p2 (mil:resume $p1 50))
        ($p0-again (mil:resume $p0 0))
        ($p-r3 (mil:compile
                 ((mil:space s bag ())
                  (mil:transform t1 s (take (a)) (make (b)) s)
                  (mil:transform t2 s (take (b)) (make (c)) s)
                  (mil:transform t3 s (take (c)) (make (d)) s))
                 ()))
        ($r0 (mil:eval $p-r3 ((a)) 1))
        ($r1 (mil:resume $r0 1))
        ($r0-fwd (mil:resume $r0 2)))
   (test:assert M04_shared_cursor_alias_forwarding_across_resumes
     (and (and (mil-core:has-head $p0 MilPendingV1) (mil-core:has-head $p1 MilPendingV1))
          (and (and (mil-core:has-head $p2 MilCompleteV1) (== $p0-again $p2))
               (and (mil-core:has-head $r0 MilPendingV1)
                    (and (mil-core:has-head $r1 MilPendingV1)
                         (and (mil-core:has-head $r0-fwd MilCompleteV1)
                              (== (mil-core:tuple-nth 0 (cdr-atom $r0-fwd)) (((d)))))))))
     (p0-again $p0-again r0-fwd $r0-fwd)))

; =============================================================================
; Final Summary Tally
; =============================================================================
!(let* (($passes (car-atom (collapse (match &test-stats (pass-count $p) $p))))
        ($fails (car-atom (collapse (match &test-stats (fail-count $f) $f)))))
   (let $_ (println! (SUMMARY (passed $passes) (failed $fails)))
     (if (> $fails 0) (Error VerticalSliceTestsFailed $fails) (AllVerticalSliceTestsPassed $passes))))
