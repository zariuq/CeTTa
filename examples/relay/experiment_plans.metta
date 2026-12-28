; Typed guest language of experiment plans with reply binders, sequencing,
; branching decisions, and capture-avoiding rewrites.
; Run: ./cetta --quiet --lang relay --relay-text source examples/relay/ExperimentPlans.module examples/relay/experiment_plans.metta
!(import! &self guest)
!(import! &self mathematics)
!(import! &self routes)
!(import! &self derive)

!(bind! &m (mathematics:freeze))
!(bind! &book (guest:book (document:text &source)))
(= (open-lab $name)
   (let (Book $pick) &book ($pick (quote (Open $name)))))
!(bind! &strict  (open-lab "StrictLab"))
!(bind! &lenient (open-lab "LenientLab"))

(= (run-outcome $res)
   (case $res
     (((Inferred $_k (settle $_q $w) $_p) $w)
      ($other $other))))

; Ordinary Relay client: typecheck first, replay typing under the revised
; policy, then execute under StrictLab, attempt proof replay under LenientLab,
; and execute afresh under LenientLab.
(= (review-plan $plan)
   (let* (((Guest $a $va $before) &strict)
          ((Guest $b $vb $after)  &lenient)
          ($tq (quote (planType $plan)))
          ($rq (quote (settle $plan))))
     (case ($before (quote (Query Infer $tq 60000)))
       (((Inferred $tid (planType $tp-plan $ty) $tproof)
         (let* (($trep ($after (quote (Query (Replay $tproof) (planType $tp-plan $ty) 60000))))
                ($tsurv (== $trep (Checked $b)))
                ($r1 ($before (quote (Query Infer $rq 60000)))))
           (case $r1
             (((Inferred $rid (settle $rp-plan $v1) $rproof)
               (let* (($rrep ($after (quote (Query (Replay $rproof) (settle $rp-plan $v1) 60000))))
                      ($rsurv (if (== $rrep (Checked $b)) Accepted $rrep))
                      ($r2 ($after (quote (Query Infer $rq 60000)))))
                 (Review (SameRules (== $a $b)) (SameFields (== $va $vb))
                         (Ty $ty $tsurv) (Before $v1) (Replay $rsurv) (After (run-outcome $r2)))))
              ($unsettled (Unsettled $unsettled))))))
        ((NotDerived $sig) (TypeUnproved NotDerived))
        ($ill (TypeUnproved $ill))))))

; 1. High-dose plan (dose 2): avoids SenseBorder, so both proofs survive.
!(bind! &plan-safe
   (quote (Let (succ zero) (fn d
     (Measure (succ d) (fn r
       (Decide r (Return (Pair d r)) (Return (Pair zero Fail)))))))))
!(review-plan &plan-safe)

; 2. Untaken boundary branch: SenseBorder lies only in the dead Fail branch,
;    so the execution proof still survives the policy change.
!(bind! &plan-untaken
   (quote (Measure (succ (succ zero)) (fn r
     (Decide r (Return (succ zero)) (Measure (succ zero) (fn s (Return zero))))))))
!(review-plan &plan-untaken)

; 3. Adaptive two-stage experiment: boundary reply chooses the next dose via
;    Decide and passes it across Seq into a second Measure. Typing survives,
;    execution result changes, and the old execution proof fails replay.
!(bind! &plan-stage2
   (quote (Seq (Measure (succ zero) (fn r
                 (Decide r (Return (succ (succ zero))) (Return zero))))
               (fn next-dose
                 (Measure next-dose (fn verdict
                   (Return (Pair next-dose verdict))))))))
!(review-plan &plan-stage2)

; 4. Convergent branching escalation: StrictLab fails dose 1 and escalates to
;    dose 2; LenientLab passes dose 1 directly. Both return 2, yet the old
;    proof fails replay because the policies took different branches.
!(bind! &plan-converge
   (quote (Measure (succ zero) (fn r
     (Decide r
       (Return (succ (succ zero)))
       (Measure (succ (succ zero)) (fn r2
         (Decide r2 (Return (succ (succ zero))) (Return zero)))))))))
!(review-plan &plan-converge)

; 5. Ill-typed plan: branches disagree on result type (TCount vs TBit). The
;    typed Relay client refuses it before execution.
!(bind! &plan-illtyped (quote (Decide Pass (Return zero) (Return Fail))))
!(review-plan &plan-illtyped)

; 6. Typed but aborted plan: Abort TCount typechecks (typing survives),
;    and the Fail branch has an explicit Halted derivation.
!(bind! &plan-abort (quote (Decide Fail (Return zero) (Abort TCount))))
!(review-plan &plan-abort)

; 7. Policy-gated termination: well-typed TCount in both policies; aborts on
;    StrictLab's Fail branch yet produces (succ zero) under LenientLab.
!(bind! &plan-border-abort
   (quote (Measure (succ zero) (fn r (Decide r (Return (succ zero)) (Abort TCount))))))
!(review-plan &plan-border-abort)

; 8. The measurement happened even when the first plan halted.
; No value reaches the second plan. Its absence is not the proof.
!(review-plan (quote (Seq (Measure (succ zero) (fn x (Abort TCount)))
                          (fn v (Return zero)))))

; Capture-avoiding substitution under colliding reply binders (outer r vs inner r):
; substituting outer r across inner Measure binder r must keep outer r distinct
; from the inner binder and preserve both static type and dynamic behavior.
!(let* (((Guest $a $va $before) &strict)
        ((Guest $b $vb $after)  &lenient)
        ($src (quote (Measure (succ zero) (fn r
                (Seq (Return r) (fn x
                  (Measure (succ (succ zero)) (fn r (Return (Pair x r))))))))))
        ($ok  (quote (Measure (succ zero) (fn r
                (Measure (succ (succ zero)) (fn y (Return (Pair r y))))))))
        ($cap (quote (Measure (succ zero) (fn r
                (Measure (succ (succ zero)) (fn r (Return (Pair r r))))))))
        ((Proved $pid $w) ($before (quote (Proof Find "Plan" $src ~> $ok 60000))))
        ($rep-ok  ($before (quote (Proof (Replay $w) "Plan" $src ~> $ok 60000))))
        ($rep-cap ($before (quote (Proof (Replay $w) "Plan" $src ~> $cap 60000))))
        ($fnd-cap ($before (quote (Proof Find "Plan" $src ~> $cap 60000))))
        ((Inferred $_1 (planType $_p1 $t1) $_a1) ($before (quote (Query Infer (planType $src) 60000))))
        ((Inferred $_2 (planType $_p2 $t2) $_a2) ($before (quote (Query Infer (planType $ok)  60000))))
        ((Inferred $_3 (run $_r1 $s1) $_b1) ($before (quote (Query Infer (run $src) 60000))))
        ((Inferred $_4 (run $_r2 $s2) $_b2) ($before (quote (Query Infer (run $ok)  60000))))
        ((Inferred $_5 (run $_r3 $l1) $_c1) ($after  (quote (Query Infer (run $src) 60000))))
        ((Inferred $_6 (run $_r4 $l2) $_c2) ($after  (quote (Query Infer (run $ok)  60000)))))
   (Capture (ProofOk (== $rep-ok (Checked $a)))
            (CaptureReplay $rep-cap)
            (CaptureFind (car-atom $fnd-cap))
            (PreservesTy (== $t1 $t2) $t1)
            (PreservesRun (== $s1 $s2) $s1 (== $l1 $l2) $l1)))

; Structural route proof on Plan does not depend on SenseBorder and survives
; replay between StrictLab and LenientLab.
!(let* (((Guest $old $left $before) &strict)
        ((Guest $new $right $after) &lenient)
        ((Directions $model $first $last) (routes:directions $left () "Plan"))
        ($instance (derive:prove &m $left () "Plan" $model $last &plan-stage2 120000))
        ($result   (derive:replay &m $right () "Plan" $model &plan-stage2 $instance 120000)))
   (case $result
     (((CheckedInstance $fields $sort) (RouteSurvives $sort))
      ($bad $bad))))
