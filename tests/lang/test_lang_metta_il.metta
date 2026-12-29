; End-to-end test for the unified lang: surface across:
;  1. .module pages (LangPageV1) + lang:use + lang:at + lang:parse/repr/show
;  2. Inline MeTTa-IL programs (MilProgramV1) via lang:compile/eval/run/resume
;  3. Interactive step-explorer UX (lang:step, lang:steps, lang:apply, lang:show-steps)
;  4. Relational services (lang:query, lang:infer, lang:check, lang:prove)
;  5. Pure revision (lang:revise preserves lang:use state purity and page notation)
;  6. Capture-avoiding HO substitution & alpha-eq (lang:subst, lang:alpha-eq)
;  7. Admission inspection across both MeTTa-IL and portable packages (CHR)
!(import! &self lang)

; ---- 1. Portable package coexistence & structured native admit report --------

!(let $chr (lang:load CHR)
   (test (lang:admit-report $chr)
     (LangNativeAdmitReportV1
       (Profile "prepared-port-v1")
       (Language "petta")
       (HostProfile "extended")
       (Observation "final-constraint-multiset")
       (Compiler "metta-v1"))))

!(test (lang:eval (lang:load CHR)
         ":- chr_constraint minimum/1.\nminimum_remove @ minimum(X) \\ minimum(Y) <=> X =< Y | true.\n?- minimum(4),minimum(2),minimum(9).\n")
       (LangCompleteV1 ((minimum 2))))

; ---- 2. .module page (LangPageV1) unified with MeTTa-IL execution ------------

!(lang:use arith "langdef/definitions/ho/BinArithText.module" "ArithText")

; Notation + lang:at compose directly with execution queries and proofs.
!(let* (($digits (lang:at arith ("Digits")))
        ($one (lang:parse $digits "Odd Zero"))
        ($two (lang:parse $digits "Even (Odd Zero)")))
   (let* (($_1 (test $one ("Odd" ("Zero"))))
          ($_2 (test $two ("Even" ("Odd" ("Zero")))))
          ($_3 (test (lang:repr $digits $one) "Odd Zero"))
          ($_4 (test (case (lang:admit-report arith)
                       (((MilAdmitReportV1 (MilAdmitSummaryV1 $status $region $counts $guards) $entries)
                         ($status $region))))
                     (Admitted R2)))
          ($_5 (test (case (lang:compile arith)
                       (((MilProgramV1 $m $sp $ir $ad) Compiled)))
                     Compiled))
          ($_6 (test (case (lang:infer arith following ($one))
                       (((MilCompleteV1 $answers $stats) $answers)))
                     ($two)))
          ($_7 (test (case (lang:infer arith 5000 following ($one))
                       (((MilCompleteV1 $answers $stats) $answers)))
                     ($two)))
          ($_8 (test (case (lang:query arith (following $one $out))
                       (((MilCompleteV1 $answers $stats) $answers)))
                     ($two)))
          ($_9 (test (case (lang:query arith once (following $one $out))
                       (((MilCompleteV1 $answers $stats) $answers)))
                     ($two)))
          ($_10 (test (case (lang:query arith once 5000 (following $one $out))
                        (((MilCompleteV1 $answers $stats) $answers)))
                      ($two)))
          ($_11 (test (case (lang:check arith (following $one $two))
                        (((MilCompleteV1 $answers $stats) $answers)))
                      (Checked)))
          ($_12 (test (case (lang:check arith (following $one $one))
                        (((MilCompleteV1 $answers $stats) $answers)))
                      (NoAnswer)))
          ($_13 (test (case (lang:prove arith (following $one $out))
                        (((MilProofV1 (MilCompleteV1 $answers $stats) $proof) ($answers $proof))))
                      (($two) ("proof:FollowingOdd" ("proof:FollowingZero"))))))
     ok))

; ---- 3. Inline MeTTa-IL: compile, eval, run, budget-0 resume, step-explorer --

!(let* (($prog (lang:compile MeTTaIL
                 (quote ((in s0 (= (tick $x) (tock $x)))
                         (in s0 (= (tick $x) (alt $x)))
                         (route lift s0 s1)
                         (= (lift (tick $x)) (lifted $x))
                         (= (dbl $n) (mil:arith petta + ($n $n)))))))
        ($_1 (test (case (lang:admit-report $prog)
                     (((MilAdmitReportV1 (MilAdmitSummaryV1 $status $region $counts $guards) $entries)
                       $status)))
                   Admitted))
        ; Isolated eval (default budget and explicit budget)
        ($_2 (test (case (lang:eval $prog (mil:call dbl (21)))
                     (((MilCompleteV1 $answers $stats) $answers)))
                   ((MilValV1 42))))
        ($_3 (test (case (lang:eval $prog (mil:arith petta + (19 23)) 200)
                     (((MilCompleteV1 $answers $stats) $answers)))
                   ((MilValV1 42))))
        ; Explicit publication via lang:run into chosen output space
        ($pub (new-space))
        ($_4 (test (case (lang:run $prog $pub (mil:alt ((mil:lit alpha) (mil:lit beta))))
                     (((MilCompleteV1 $answers $stats) $answers)))
                   (alpha beta)))
        ($_5 (test (sort-atom (collapse (get-atoms $pub))) (alpha beta)))
        ; Budget 0 yields MilPendingV1; lang:resume completes it cleanly
        ($pending (lang:eval $prog (mil:call dbl (21)) 0))
        ($_6 (test (case $pending (((MilPendingV1 $cur $part $st) Pending))) Pending))
        ($_7 (test (case (lang:resume $pending 100)
                     (((MilCompleteV1 $answers $stats) $answers)))
                   ((MilValV1 42))))
        ; Interactive step-explorer: lang:step, lang:steps, lang:apply, lang:show-steps
        ($_8 (test (lang:step $prog s0 (tick 5))
                   (MilStepV1 s0 ((in s0 (tock 5)) (in s0 (alt 5))))))
        ($_9 (test (lang:step $prog (tick 5))
                   (MilStepV1 s0 ((in s0 (tock 5)) (in s0 (alt 5))))))
        ($_10 (test (lang:steps $prog (tick 5))
                    ((0 (in s0 (tock 5))) (1 (in s0 (alt 5))))))
        ($_11 (test (lang:steps (lang:at $prog s0) (tick 5))
                    ((0 (in s0 (tock 5))) (1 (in s0 (alt 5))))))
        ($_12 (test (lang:apply $prog (tick 5) 0) (in s0 (tock 5))))
        ($_13 (test (lang:apply $prog (tick 5) 1) (in s0 (alt 5))))
        ($_14 (test (lang:apply $prog s0 (tick 5) 1) (in s0 (alt 5))))
        ($_15 (test (lang:apply $prog (tick 5) 5) (LangStepOutOfRangeV1 5 2)))
        ($_16 (test (lang:show-steps $prog (tick 5))
                    ((0 "(in s0 (tock 5))") (1 "(in s0 (alt 5))"))))
        ; Pure lang:revise (unquoted delta!) leaves original $prog unchanged
        ($prog2 (lang:revise $prog (add-stage-rule s0 (= (tick $x) (extra $x)))))
        ($_17 (test (lang:steps $prog2 (tick 5))
                    ((0 (in s0 (tock 5))) (1 (in s0 (alt 5))) (2 (in s0 (extra 5))))))
        ($_18 (test (lang:apply $prog2 (tick 5) 2) (in s0 (extra 5))))
        ($_19 (test (lang:steps $prog (tick 5))
                    ((0 (in s0 (tock 5))) (1 (in s0 (alt 5)))))))
   ok)

; ---- 4. Pure lang:revise on lang:use-bound page preserves state & notation ---

!(let* (($before (get-state arith))
        ($rev (lang:revise arith (add-stage-rule "Digits" (= ("Odd" ("Zero")) ("Even" ("Odd" ("Zero")))))))
        ($after (get-state arith))
        ; Bound state atom `arith` is NOT silently mutated!
        ($_1 (test (== $before $after) True))
        ($_2 (test (== $before $rev) False))
        ; Revised handle still supports page notation (lang:at / lang:parse / lang:repr / lang:show-steps)!
        ($rev-digits (lang:at $rev ("Digits")))
        ($one (lang:parse $rev-digits "Odd Zero"))
        ($_3 (test (lang:repr $rev-digits $one) "Odd Zero"))
        ($_4 (test (lang:steps $rev-digits $one)
                   ((0 (in "Digits" ("Even" ("Odd" ("Zero"))))))))
        ($_5 (test (lang:apply $rev-digits $one 0)
                   (in "Digits" ("Even" ("Odd" ("Zero"))))))
        ($_6 (test (lang:show-steps $rev-digits $one)
                   ((0 (lang:show $rev-digits (in "Digits" ("Even" ("Odd" ("Zero")))))))))
        ($_6b (test (repr (lang:show-steps $rev-digits $one))
                    "((0 (in \"Digits\" arith#\"Even Odd Zero\"#)))"))
        ; Original `arith` does NOT have the added rule!
        ($_7 (test (lang:steps (lang:at arith ("Digits")) $one) ())))
   ok)

; ---- 5. Automatic capture-avoiding HO substitution & alpha-eq on lang: -------

!(test (lang:subst arith (pair x y) y z) (pair x z))
; Sealed across @ / mil:quote:
!(test (lang:subst arith (mil:quote (f x)) x (g)) (mil:quote (f x)))
; Bound variable shadowing leaves bound variable untouched:
!(test (lang:subst arith (mil:bind (x) (pair x y)) x z) (mil:bind (x) (pair x y)))
; Alpha-equivalence across distinct binder names:
!(test (lang:alpha-eq arith (mil:bind (x) (f x)) (mil:bind (y) (f y))) True)
!(test (lang:alpha-eq arith (mil:bind (x) (f x)) (mil:bind (y) (f z))) False)

; ---- 6. Defense-in-depth: unfinished/cyclic searches never complete/publish --

!(test (lang-internal:stats-incomplete? (stats (work 10) (finished false) (cycle false))) True)
!(test (lang-internal:stats-incomplete? (stats (work 10) (finished true) (cycle true))) True)
!(test (lang-internal:stats-incomplete? (stats (work 10) (finished true) (cycle false))) False)
!(test (lang-internal:guard-completion
         (MilCompleteV1 (partial-a) (stats (work 10) (finished false) (cycle false)))
         retry-tok)
       (MilPendingV1 retry-tok (partial-a) (stats (work 10) (finished false) (cycle false))))
!(test (lang-internal:guard-completion
         (MilCompleteV1 (partial-b) (stats (work 10) (finished true) (cycle true)))
         retry-tok)
       (MilPendingV1 retry-tok (partial-b) (stats (work 10) (finished true) (cycle true))))
!(test (lang-internal:guard-completion
         (MilProofV1 (MilCompleteV1 (partial-c) (stats (work 10) (finished false) (cycle false))) pf)
         retry-tok)
       (MilPendingV1 retry-tok (partial-c) (stats (work 10) (finished false) (cycle false))))

; lang:run with budget 0 returns MilPendingV1 and publishes NOTHING until resumed
; to completion; resuming again after deleting the published atom returns the cached
; completion WITHOUT republishing!
!(let* (($prog (lang:compile MeTTaIL (quote ((= (id $x) $x)))))
        ($out (new-space))
        ($pend (lang:run $prog $out 0 (mil:alt ((mil:lit p1) (mil:lit p2)))))
        ($_1 (test (case $pend (((MilPendingV1 $c $p $s) Pending))) Pending))
        ($_2 (test (collapse (get-atoms $out)) ()))
        ($done (lang:resume $pend 100))
        ($_3 (test (case $done (((MilCompleteV1 $ans $st) $ans))) (p1 p2)))
        ($_4 (test (sort-atom (collapse (get-atoms $out))) (p1 p2)))
        ; Exact no-republish-after-delete check
        ($o2 (new-space))
        ($r (lang:run $prog $o2 0 (mil:lit hello)))
        ($a (lang:resume $r 1))
        ($rm (remove-atom $o2 hello))
        ($b (lang:resume $r 1))
        ($_5 (test (case $a (((MilCompleteV1 $ans $st) $ans))) (hello)))
        ($_6 (test (== $a $b) True))
        ($_7 (test (collapse (get-atoms $o2)) ())))
   ok)

; Frozen BinArithText.module truncated-budget regression across infer/query/check/prove:
; truncated budget with (finished false) MUST return MilPendingV1 (never false
; MilCompleteV1 / MilProofV1), and lang:resume with sufficient budget completes!
!(let* (($one ("Odd" ("Zero")))
        ($two ("Even" ("Odd" ("Zero"))))
        ; lang:infer budget=1 -> MilPendingV1 -> resume 5000 -> MilCompleteV1
        ($p1 (lang:infer arith 1 following ($one)))
        ($_1 (test (case $p1
                     (((MilPendingV1 $cur $partial $stats)
                       (Pending (lang-internal:stats-incomplete? $stats)))))
                   (Pending True)))
        ($p1-done (lang:resume $p1 5000))
        ($_2 (test (case $p1-done
                     (((MilCompleteV1 $answers $stats)
                       (Complete $answers (lang-internal:stats-incomplete? $stats)))))
                   (Complete ($two) False)))
        ; lang:query budget=1 -> MilPendingV1 -> resume 5000 -> MilCompleteV1
        ($q1 (lang:query arith all 1 (following $one $out)))
        ($_3 (test (case $q1
                     (((MilPendingV1 $cur $partial $stats)
                       (Pending (lang-internal:stats-incomplete? $stats)))))
                   (Pending True)))
        ($q1-done (lang:resume $q1 5000))
        ($_4 (test (case $q1-done
                     (((MilCompleteV1 $answers $stats)
                       (Complete $answers (lang-internal:stats-incomplete? $stats)))))
                   (Complete ($two) False)))
        ; lang:check budget=1 -> MilPendingV1 -> resume 5000 -> MilCompleteV1 (Checked)
        ($c1 (lang:check arith 1 (following $one $two)))
        ($_5 (test (case $c1
                     (((MilPendingV1 $cur $partial $stats)
                       (Pending (lang-internal:stats-incomplete? $stats)))))
                   (Pending True)))
        ($c1-done (lang:resume $c1 5000))
        ($_6 (test (case $c1-done
                     (((MilCompleteV1 $answers $stats)
                       (Complete $answers (lang-internal:stats-incomplete? $stats)))))
                   (Complete (Checked) False)))
        ; lang:prove budget=5 -> MilPendingV1 -> resume 5000 -> MilProofV1
        ($pr5 (lang:prove arith 5 (following $one $out)))
        ($_7 (test (case $pr5
                     (((MilPendingV1 $cur $partial $stats)
                       (Pending (lang-internal:stats-incomplete? $stats)))))
                   (Pending True)))
        ($pr5-done (lang:resume $pr5 5000))
        ($_8 (test (case $pr5-done
                     (((MilProofV1 (MilCompleteV1 $answers $stats) $proof)
                       (Proved $answers $proof (lang-internal:stats-incomplete? $stats)))))
                   (Proved ($two) ("proof:FollowingOdd" ("proof:FollowingZero")) False))))
   ok)

; BoundedPlans fixture regression (w10 Catch II.2):
; Bounded-existential modes `once` and `(at-most 2)` must complete cleanly
; once target answers arrive (even if exhaustive saturation stopped early with
; `(finished false)`), and MUST NOT get stuck at work=2 on resume 0 -> 2 -> 50;
; exhaustive mode `all` still stays pending at 0 and 2 and finishes with all 8 at 50!
!(lang:use bp "tests/metta_il/fixtures/bounded_plans.module" "Plans")

!(let* (($d-once (lang:query bp once 50 (plans _)))
        ($direct-once-ans (case $d-once (((MilCompleteV1 $a1 $s1) $a1) ($o1 (bad $o1)))))
        ($_0a (test (size-atom $direct-once-ans) 1))
        ; once: 0 -> pending, resume 2 -> complete (matching direct 50!)
        ($once-0 (lang:query bp once 0 (plans _)))
        ($_1 (test (case $once-0 (((MilPendingV1 $c $p $s) pending) ($other (bad $other)))) pending))
        ($once-2 (lang:resume $once-0 2))
        ($once-final (case $once-2
                       (((MilPendingV1 $c2 $p2 $s2) (lang:resume $once-2 50))
                        ($done2 $done2))))
        ($_2 (test (case $once-2 (((MilCompleteV1 $a $s) (Complete $a)) ($other (not-complete $other))))
                   (Complete $direct-once-ans)))
        ($_3 (test (case $once-final (((MilCompleteV1 $a $s) (Complete $a)) ($other (not-complete $other))))
                   (Complete $direct-once-ans)))
        ; once: 0 -> 1 -> 50 (pending at 0 and 1, completes at 50)
        ($once-0b (lang:query bp once 0 (plans _)))
        ($once-1b (lang:resume $once-0b 1))
        ($_4 (test (case $once-1b (((MilPendingV1 $c $p $s) pending) ($other (bad $other)))) pending))
        ($once-50b (lang:resume $once-1b 50))
        ($_5 (test (case $once-50b (((MilCompleteV1 $a $s) (Complete $a)) ($other (not-complete $other))))
                   (Complete $direct-once-ans))))
   ok)

!(let* (($d-at2 (lang:query bp (at-most 2) 50 (plans _)))
        ($direct-at2-ans (case $d-at2 (((MilCompleteV1 $a1 $s1) $a1) ($o1 (bad $o1)))))
        ($_0b (test (size-atom $direct-at2-ans) 2))
        ; (at-most 2): 0 -> pending, resume 2 -> complete (matching direct 50!)
        ($at2-0 (lang:query bp (at-most 2) 0 (plans _)))
        ($_6 (test (case $at2-0 (((MilPendingV1 $c $p $s) pending) ($other (bad $other)))) pending))
        ($at2-2 (lang:resume $at2-0 2))
        ($at2-final (case $at2-2
                      (((MilPendingV1 $c2 $p2 $s2) (lang:resume $at2-2 50))
                       ($done2 $done2))))
        ($_7 (test (case $at2-2 (((MilCompleteV1 $a $s) (Complete $a)) ($other (not-complete $other))))
                   (Complete $direct-at2-ans)))
        ($_8 (test (case $at2-final (((MilCompleteV1 $a $s) (Complete $a)) ($other (not-complete $other))))
                   (Complete $direct-at2-ans)))
        ; (at-most 2): 0 -> 1 -> 50 (pending at 0 and 1, completes at 50)
        ($at2-0b (lang:query bp (at-most 2) 0 (plans _)))
        ($at2-1b (lang:resume $at2-0b 1))
        ($_9 (test (case $at2-1b (((MilPendingV1 $c $p $s) pending) ($other (bad $other)))) pending))
        ($at2-50b (lang:resume $at2-1b 50))
        ($_10 (test (case $at2-50b (((MilCompleteV1 $a $s) (Complete $a)) ($other (not-complete $other))))
                    (Complete $direct-at2-ans))))
   ok)

; exhaustive `all`: 0 -> pending, 2 -> STILL pending (finished=false), 50 -> complete with all 8!
!(let* (($d-all (lang:query bp all 50 (plans _)))
        ($_0c (test (case $d-all (((MilCompleteV1 $a $s) (size-atom $a)) ($other -1))) 8))
        ($all-0 (lang:query bp all 0 (plans _)))
        ($all-2 (lang:resume $all-0 2))
        ($_11 (test (case $all-2
                      (((MilPendingV1 $c $p $s) (Pending (lang-internal:stats-incomplete? $s)))
                       ($other (bad $other))))
                    (Pending True)))
        ($all-50 (lang:resume $all-2 50))
        ($_12 (test (case $all-50
                      (((MilCompleteV1 $a $s) (Complete (size-atom $a) (lang-internal:stats-incomplete? $s)))
                       ($other (bad $other))))
                    (Complete 8 False))))
   ok)

; Unit checks on guard-query-completion (negative controls for false completion!)
!(let $inc-stats (stats (work 2) (finished false) (cycle false))
   (let* (($_13 (test (case (lang-internal:guard-query-completion once (MilCompleteV1 () $inc-stats) retry-tok)
                        (((MilPendingV1 $c () $s) pending-empty) ($other (bad $other))))
                      pending-empty))
          ($_14 (test (case (lang-internal:guard-query-completion (at-most 2) (MilCompleteV1 (("P1")) $inc-stats) retry-tok)
                        (((MilPendingV1 $c (("P1")) $s) pending-short) ($other (bad $other))))
                      pending-short))
          ($_15 (test (case (lang-internal:guard-query-completion all (MilCompleteV1 (("P1") ("P2")) $inc-stats) retry-tok)
                        (((MilPendingV1 $c (("P1") ("P2")) $s) pending-all) ($other (bad $other))))
                      pending-all))
          ($_16 (test (case (lang-internal:guard-query-completion once (MilCompleteV1 (("P1")) $inc-stats) retry-tok)
                        (((MilCompleteV1 (("P1")) $s) ok-once) ($other (bad $other))))
                      ok-once))
          ($_17 (test (case (lang-internal:guard-query-completion (at-most 2) (MilCompleteV1 (("P1") ("P2")) $inc-stats) retry-tok)
                        (((MilCompleteV1 (("P1") ("P2")) $s) ok-at2) ($other (bad $other))))
                      ok-at2)))
     ok))

; Shared cursor-alias forwarding regression (w10 Catch #8):
; $p (pending 0) -> $q (resume $p 2 -> pending 3) -> $s_mid (resume $p 0 -> latest pending 3)
; -> $r (resume $q 50 -> Complete 5) -> $s (resume $p 0 -> Complete 5, matching $r)!
!(lang:use planset "tests/metta_il/fixtures/bounded_plans.module" "Plans")
!(let* (($p (lang:query planset (at-most 5) 0 (plans $x)))
        ($_1 (test (case $p (((MilPendingV1 $c $part $st) (Pending (size-atom $part))) ($o (bad $o))))
                   (Pending 0)))
        ($q (lang:resume $p 2))
        ($_2 (test (case $q (((MilPendingV1 $c $part $st) (Pending (size-atom $part))) ($o (bad $o))))
                   (Pending 3)))
        ($s-mid (lang:resume $p 0))
        ($_3 (test (case $s-mid (((MilPendingV1 $c $part $st) (Pending (size-atom $part))) ($o (bad $o))))
                   (Pending 3)))
        ($r (lang:resume $q 50))
        ($_4 (test (case $r (((MilCompleteV1 $ans $st) (Complete (size-atom $ans))) ($o (bad $o))))
                   (Complete 5)))
        ($s (lang:resume $p 0))
        ($_5 (test (case $s (((MilCompleteV1 $ans $st) (Complete (size-atom $ans))) ($o (bad $o))))
                   (Complete 5)))
        ($_6 (test (== $r $s) True)))
   ok)

; ---- 7. Budget / argument validation and explicit-input-space refusal ---------

!(let* (($prog (lang:compile MeTTaIL (quote ((= (id $x) $x)))))
        ($in (new-space))
        ($_add (add-atom $in (Fact 1)))
        ($out (new-space))
        ($_e3 (test (case (lang:eval $prog $in (mil:lit 1))
                      (((MilUnadmittedV1 (UnsupportedExplicitInputSpace lang:eval $sp)) ok)
                       ($other (bad $other))))
                    ok))
        ($_e4 (test (case (lang:eval $prog $in 200 (mil:lit 1))
                      (((MilUnadmittedV1 (UnsupportedExplicitInputSpace lang:eval $sp)) ok)
                       ($other (bad $other))))
                    ok))
        ($_r4 (test (case (lang:run $prog $in $out (mil:lit 1))
                      (((MilUnadmittedV1 (UnsupportedExplicitInputSpace lang:run $sp)) ok)
                       ($other (bad $other))))
                    ok))
        ($_r5 (test (case (lang:run $prog $in $out 200 (mil:lit 1))
                      (((MilUnadmittedV1 (UnsupportedExplicitInputSpace lang:run $sp)) ok)
                       ($other (bad $other))))
                    ok))
        ($_empty (test (collapse (get-atoms $out)) ())))
   ok)

!(test (lang:eval arith &self -1 (mil:lit 1)) (LangArgumentErrorV1 NaturalWorkAllowance -1))
!(test (lang:query arith all -1 (following ("Zero") $x)) (LangArgumentErrorV1 NaturalWorkAllowance -1))
!(test (lang:resume not-a-cursor 5) (LangArgumentErrorV1 Continuation not-a-cursor))
!(println! (LangMettaILUnifiedPassed))
