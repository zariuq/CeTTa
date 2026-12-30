; Full 17/17 primary + variant op-code selection and live execution parity test:
;   1. Verifies ZERO `AdmittedNoEmitter` across all 17 primary op-codes + 3 PeTTa
;      variants on `petta` (20/20 `NativeOpcode`) and all 12 HE-supported op-codes
;      on `he` (12/12 `NativeOpcode`, with `handle` honestly `EquationFallback`).
;   2. Compiles `SmallPeTTaValue` (all 16 value op-codes replaced via
;      `basis:selected-program`), `SmallPeTTaErrors` (`handle` replaced), and
;      `SmallHEValue` (all 12 HE value op-codes replaced), then executes live
;      queries for every op-code and verifies exact bag parity on both hosts!
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self (library collection))
!(import! &self system)

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (println! (PASS $name))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (plan-tag $p)
   (case $p
     (((BasisPlanV1 $tag $_op $_var $_c $_st $_eqn $_cm) $tag)
      ((BasisPlanV1 $tag $_op $_var $_c $_st $_cm) $tag)
      ((BasisPlanV1 $tag $_r $_c) $tag)
      ($_ Unknown))))

(= (plan-op-name $p)
   (case $p
     (((BasisPlanV1 NativeOpcode $op $_var $_c $_st $_eqn $_cm) $op)
      ($_ None))))

(= (selected-prog-of (SelectedProgramV1 $_plans $prog)) $prog)
(= (selected-plans-of (SelectedProgramV1 $plans $_prog)) $plans)

(= (check-all-native $label $plans)
   (case $plans
     ((LNil (println! (PASS $label)))
      ((LCons (BasisPlanV1 NativeOpcode $op $_var $c $_st $_eqn $_cm) $rest)
        (let $_ (println! (PASS ($label $op $c)))
          (check-all-native $label $rest)))
      ((LCons $bad $_rest)
        (let $_ (println! (FAIL $label got $bad expected NativeOpcode))
          (system:exit 1))))))

; ---- Top-level installation via `basis:selected-program` (single table preload per theory!) ----
!(let* (($f "langdef/basis/SmallPeTTaExtended.module")
        ($ctors ("If" "Empty" "Superpose" "Bind" "LetStar" "Eval" "Function"
                 "Prog1" "Progn" "Case" "Call" "Data" "ReduceApp" "ReduceHeld"
                 "Lit" "Collapse" "Once"))
        ($base (gslt:to-metta $f "SmallPeTTaValue" LNil))
        ($sel  (basis:selected-program $f "SmallPeTTaValue" "value" $ctors petta $base))
        ($_ok  (check-all-native petta-16-value-native (selected-plans-of $sel))))
   (gslt:define &self (selected-prog-of $sel)))

!(let* (($f "langdef/basis/SmallPeTTaExtended.module")
        ($base (gslt:to-metta $f "SmallPeTTaErrors" LNil))
        ($sel  (basis:selected-program $f "SmallPeTTaErrors" "eval" ("Catch") petta $base))
        ($_ok  (check-all-native petta-handle-native (selected-plans-of $sel))))
   (gslt:define &self (selected-prog-of $sel)))

!(let* (($f "langdef/basis/SmallPeTTaExtended.module")
        ($ctors ("If" "Empty" "Superpose" "Bind" "LetStar" "Eval" "Function"
                 "Case" "Call" "Data" "Lit" "Collapse" "Once"))
        ($base (gslt:to-metta $f "SmallHEValue" LNil))
        ($sel  (basis:selected-program $f "SmallHEValue" "value" $ctors he $base))
        ($_ok  (check-all-native he-13-value-native (selected-plans-of $sel))))
   (gslt:define &self (selected-prog-of $sel)))

; Concrete host clauses for open extension ports (`call`, `apply`) to exercise
; live execution through native `Invoke` (`Call`) and `Dispatch` (`ReduceApp`, `ReduceHeld`),
; targeting `-normal-raw` under HE (so `binding:answered` stays intact) and `-normal` under PeTTa.
!(let $suf (if (== (gslt:dialect) he) "-normal-raw" "-normal")
   (gslt:define &self
     (Beside 3
       (LCons (gslt:formatted "(= (SmallPeTTaValue:call{} (\"Red\") (\"Cons\" (\"Quote\" $x) (\"Nil\"))) $x)" ($suf))
       (LCons (gslt:formatted "(= (SmallPeTTaValue:apply{} (\"Blue\") (\"Cons\" $x (\"Nil\"))) $x)" ($suf))
       (LCons (gslt:formatted "(= (SmallHEValue:call{} (\"Red\") (\"Cons\" $x (\"Nil\"))) $x)" ($suf))
              LNil))))))

; ---- Part 1: Remaining variants (`BranchOnly`, `InvokeHeld`) & HE `handle` fallback ----
!(let* (($he (gslt:read-theory-in "langdef/basis/SmallPeTTaExtended.module" "SmallHEErrors" LNil))
        ($bo (gslt:read-theory-in "langdef/basis/Branch.module" "BranchOnly" LNil))
        ($ih (gslt:read-theory-in "langdef/basis/Invoke.module" "InvokeHeld" LNil)))
   (let* (($_18 (check-eq petta-native-branch-only (plan-tag (basis:plan-op branch "P" $bo "value" "IfOnly" petta)) NativeOpcode))
          ($_19 (check-eq petta-native-invoke-held (plan-tag (basis:plan-op invoke "P" $ih "value" "CallHeld" petta)) NativeOpcode))
          ($_34 (check-eq he-fallback-handle       (plan-tag (basis:plan-op handle "H" $he "eval" "Catch" he)) EquationFallback)))
     (println! (PART_1_ALL_17_NATIVE_PLANS_OK))))

; ---- Part 2: Live execution through all 17 selected native op-codes ---------
!(let* (($_01 (check-eq run-branch-true
                (collapse (SmallPeTTaValue:value ("If" ("True") ("Red") ("Loop"))))
                (("Red"))))
        ($_02 (check-eq run-branch-nonbool
                (collapse (SmallPeTTaValue:value ("If" ("Red") ("Loop") ("Blue"))))
                (("Blue"))))
        ($_03 (check-eq run-failure
                (collapse (SmallPeTTaValue:value ("Empty")))
                ()))
        ($_04 (check-eq run-ordered-choice
                (collapse (SmallPeTTaValue:value ("Superpose" ("Cons" ("Red") ("Cons" ("Blue") ("Nil"))))))
                (("Red") ("Blue"))))
        ($_05 (check-eq run-sequence-held
                (collapse (SmallPeTTaValue:value ("Bind" ("Quote" ("If" ("True") ("Red") ("Blue"))) (binding:scope (idx 0)))))
                (("If" ("True") ("Red") ("Blue")))))
        ($_06 (check-eq run-sequence-many
                (collapse (SmallPeTTaValue:value ("LetStar" ("BindNext" ("Red") (binding:scope ("BindDone" (idx 0)))))))
                (("Red"))))
        ($_07 (check-eq run-force
                (collapse (SmallPeTTaValue:value ("Eval" ("Quote" ("If" ("False") ("Red") ("Blue"))))))
                (("Blue"))))
        ($_08 (check-eq run-return-scope-hit
                (collapse (SmallPeTTaValue:value ("Function" ("Return" ("Red")))))
                (("Red"))))
        ($_09 (check-eq run-return-scope-miss
                (collapse (SmallPeTTaValue:value ("Function" ("Blue"))))
                (("NoReturn" ("Blue") ("Blue")))))
        ($_10 (check-eq run-sequence-first
                (collapse (SmallPeTTaValue:value ("Prog1" ("Cons" ("Red") ("Cons" ("Blue") ("Nil"))))))
                (("Red"))))
        ($_11 (check-eq run-sequence-first-empty
                (collapse (SmallPeTTaValue:value ("Prog1" ("Nil"))))
                ()))
        ($_12 (check-eq run-sequence-last
                (collapse (SmallPeTTaValue:value ("Progn" ("Cons" ("Red") ("Cons" ("Blue") ("Nil"))))))
                (("Blue"))))
        ($_13 (check-eq run-match-branches-hit
                (collapse (SmallPeTTaValue:value ("Case" ("Red") ("MatchArm" ("Red") ("Blue") ("NoArms")))))
                (("Blue"))))
        ($_14 (check-eq run-match-branches-empty
                (collapse (SmallPeTTaValue:value ("Case" ("Empty") ("EmptyArm" ("Red") ("NoArms")))))
                (("Red"))))
        ($_15 (check-eq run-invoke
                (collapse (SmallPeTTaValue:value ("Call" ("Red") ("Cons" ("Blue") ("Nil")))))
                (("Blue"))))
        ($_16 (check-eq run-construct
                (collapse (SmallPeTTaValue:value ("Data" ("Red") ("Cons" ("If" ("True") ("Blue") ("Red")) ("Nil")))))
                (("Data" ("Red") ("Cons" ("Blue") ("Nil"))))))
        ($_17 (check-eq run-dispatch-app
                (collapse (SmallPeTTaValue:value ("ReduceApp" ("Blue") ("Cons" ("Red") ("Nil")))))
                (("Red"))))
        ($_18 (check-eq run-dispatch-held
                (collapse (SmallPeTTaValue:value ("ReduceHeld" ("Quote" ("App" ("Blue") ("Cons" ("Red") ("Nil")))))))
                (("Red"))))
        ($_19 (check-eq run-return-value
                (collapse (SmallPeTTaValue:value ("Lit" ("Red"))))
                (("Lit" ("Red")))))
        ($_20 (check-eq run-collect
                (collapse (SmallPeTTaValue:value ("Collapse" ("Superpose" ("Cons" ("Red") ("Cons" ("Blue") ("Nil")))))))
                ((collection:of "Bag" (collection:bag (("Red") ("Blue")))))))
        ($_21 (check-eq run-first-success
                (collapse (SmallPeTTaValue:value ("Once" ("Superpose" ("Cons" ("Red") ("Cons" ("Blue") ("Nil")))))))
                (("Red"))))
        ($_22 (check-eq run-handle-catch-abort
                (collapse (SmallPeTTaErrors:eval ("Catch" ("Either" ("Raise" ("BadAdd")) ("Loop")))))
                (("ResDone" ("VCons" ("ErrVal" ("BadAdd")) ("VNil"))))))
        ; SmallHEValue native op-code contrasts (undecided `If`, single-step `Eval`, raw-`u` `Bind`):
        ($_23 (check-eq run-he-branch-undecided
                (collapse (SmallHEValue:value ("If" ("Red") ("Blue") ("True"))))
                (("If" ("Red") ("Blue") ("True")))))
        ($_24 (check-eq run-he-force-single-step
                (collapse (SmallHEValue:value ("Eval" ("If" ("True") ("Red") ("Blue")))))
                (("Red"))))
        ($_25 (check-eq run-he-force-nested-held
                (collapse (SmallHEValue:value ("Eval" ("If" ("If" ("True") ("True") ("False")) ("Red") ("Blue")))))
                (("If" ("If" ("True") ("True") ("False")) ("Red") ("Blue")))))
        ($_26 (check-eq run-he-sequence-reeval
                (collapse (SmallHEValue:value ("Bind" ("Quote" ("If" ("True") ("Red") ("Blue"))) (binding:scope (idx 0)))))
                (("Red"))))
        ($_27 (check-eq run-he-invoke-raw
                (collapse (SmallHEValue:value ("Call" ("Red") ("Cons" ("Blue") ("Nil")))))
                (("Blue")))))
   (println! (PART_2_ALL_17_EXECUTION_OK)))

; ---- Part 3: Two named copies isolation (`PrefixMismatch` refusal & 7-arg `$called`) ----
!(let* (($f "langdef/basis/SmallPeTTaExtended.module")
        ($d (gslt:dialect))
        ($copy-b (gslt:to-metta "NamedCopyB" $d $f "SmallPeTTaValue" LNil))
        ; 6-arg call with default prefix `"SmallPeTTaValue"` MUST refuse `"NamedCopyB"` without polluting `SmallPeTTaValue`!
        ((SelectedProgramV1 $bad-plans $bad-prog)
         (basis:selected-program $f "SmallPeTTaValue" "value" ("If") petta $copy-b))
        ($_r1 (check-eq renamed-mismatch-refused $bad-plans (LCons (BasisPlanV1 EquationFallback PrefixMismatch "If") LNil)))
        ($_r2 (check-eq renamed-mismatch-unchanged (binding:same $bad-prog $copy-b) True))
        ($_r3 (gslt:define &self $bad-prog))
        ; Original `SmallPeTTaValue` stays single-answer (never doubled by installing `NamedCopyB`)!
        ($_r4 (check-eq orig-not-doubled-after-mismatch
                (collapse (SmallPeTTaValue:value ("If" ("True") ("Red") ("Blue"))))
                (("Red"))))
        ($_r5 (check-eq copy-b-runs-cleanly
                (collapse (NamedCopyB:value ("If" ("True") ("Red") ("Blue"))))
                (("Red"))))
        ; 7-arg call with explicit `"NamedCopyC"` selects `NativeOpcode` under `"NamedCopyC"` and keeps `SmallPeTTaValue` untouched!
        ($copy-c (gslt:to-metta "NamedCopyC" $d $f "SmallPeTTaValue" LNil))
        ((SelectedProgramV1 $ok-plans $ok-prog)
         (basis:selected-program "NamedCopyC" $f "SmallPeTTaValue" "value" ("If") petta $copy-c))
        ($_r6 (check-all-native renamed-copy-c-native $ok-plans))
        ($_r7 (gslt:define &self $ok-prog))
        ($_r8 (check-eq orig-not-doubled-after-copy-c
                (collapse (SmallPeTTaValue:value ("If" ("True") ("Red") ("Blue"))))
                (("Red"))))
        ($_r9 (check-eq copy-c-single-answer
                (collapse (NamedCopyC:value ("If" ("True") ("Red") ("Blue"))))
                (("Red")))))
   (println! (PART_3_NAMED_COPIES_ISOLATION_OK)))

!(println! (ALL_17_SELECTED_PASSED))
