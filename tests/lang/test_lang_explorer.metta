; End-to-end test for Slice 2B: Pure Functional Interactive Language Explorer
; (lang:explore, lang:explore-cmd, lang:explore-script) across:
;  1. .module pages with bidirectional notation (BinArithText.module, examples/IterPoll.module)
;  2. Inline higher-order MeTTa-IL programs (colliding capture-avoiding subst,
;     @/mil:quote sealing, live revise expanding enabled steps, history & back)
;  3. Fail-closed out-of-range (apply 99), root back, bad syntax, unknown commands
!(import! &self lang)

; ---- 1. .module page explorer: BinArithText.module ("ArithText") -------------

!(lang:use arith "langdef/definitions/ho/BinArithText.module" "ArithText")

; Auto-parsing text via 2-arg (lang:at ...) and 3-arg (lang:explore $lang $stage $text),
; plus fail-closed refusal on invalid syntax.
!(let* (($digits (lang:at arith ("Digits")))
        ($s0 (lang:explore $digits "Odd Zero"))
        ($s0-3arg (lang:explore arith "Digits" "Odd Zero"))
        ($_1 (test (case $s0 (((LangExplorerV1 $l $st $cur $h) ($st $cur $h))))
                   ("Digits" ("Odd" ("Zero")) ())))
        ($_2 (test (case $s0-3arg (((LangExplorerV1 $l $st $cur $h) ($st $cur $h))))
                   ("Digits" ("Odd" ("Zero")) ())))
        ($_3 (test (case (lang:explore $digits "not-valid-digits-syntax!!!")
                     (((LangTextRefusedV1 $msg) Refused)))
                   Refused))
        ; Snapshot global lang:use state to prove explorer (revise ...) is pure.
        ($arith-before (get-state arith))
        ; Step-by-step interactive session via lang:explore-cmd
        ((LangExploreResultV1 $out-show $s1) (lang:explore-cmd $s0 show))
        ($_4 (test $out-show "Odd Zero"))
        ((LangExploreResultV1 $out-term $s2) (lang:explore-cmd $s1 term))
        ($_5 (test $out-term ("Odd" ("Zero"))))
        ((LangExploreResultV1 $out-admit $s3) (lang:explore-cmd $s2 admit))
        ($_6 (test (case $out-admit
                     (((MilAdmitReportV1 (MilAdmitSummaryV1 $status $reg $cnt $g) $es) ($status $reg))))
                   (Admitted R2)))
        ; Pure revision inside explorer adds a transition in stage "Digits"
        ((LangExploreResultV1 $out-rev $s4)
          (lang:explore-cmd $s3
            (revise (add-stage-rule "Digits" (= ("Odd" ("Zero")) ("Even" ("Odd" ("Zero"))))))))
        ($_7 (test (case $out-rev
                     (((MilAdmitReportV1 (MilAdmitSummaryV1 $status $reg $cnt $g) $es) ($status $reg))))
                   (Admitted R3)))
        ; Global lang:use state is completely untouched!
        ($_8 (test (== $arith-before (get-state arith)) True))
        ; Numbered steps render with bidirectional quasiquotation!
        ((LangExploreResultV1 $out-steps $s5) (lang:explore-cmd $s4 steps))
        ($_9 (test (repr $out-steps) "((0 (in \"Digits\" arith#\"Even Odd Zero\"#)))"))
        ; Apply transition 0
        ((LangExploreResultV1 $out-app0 $s6) (lang:explore-cmd $s5 (apply 0)))
        ($_10 (test $out-app0 (in "Digits" ("Even" ("Odd" ("Zero"))))))
        ((LangExploreResultV1 $out-show2 $s7) (lang:explore-cmd $s6 show))
        ($_11 (test (repr $out-show2) "(in \"Digits\" arith#\"Even Odd Zero\"#)"))
        ; History shows visited states in chronological order
        ((LangExploreResultV1 $out-hist $s8) (lang:explore-cmd $s7 history))
        ($_12 (test (repr $out-hist) "(\"Odd Zero\" (in \"Digits\" arith#\"Even Odd Zero\"#))"))
        ; Negative control: out-of-range (apply 99) fails closed with session UNCHANGED
        ((LangExploreResultV1 $out-oob $s9) (lang:explore-cmd $s8 (apply 99)))
        ($_13 (test $out-oob (LangStepOutOfRangeV1 99 0)))
        ($_14 (test (== $s9 $s8) True))
        ; Back pops previous state cleanly; second back hits root fail-closed
        ((LangExploreResultV1 $out-back1 $s10) (lang:explore-cmd $s9 back))
        ($_15 (test $out-back1 ("Odd" ("Zero"))))
        ((LangExploreResultV1 $out-show3 $s11) (lang:explore-cmd $s10 show))
        ($_16 (test $out-show3 "Odd Zero"))
        ((LangExploreResultV1 $out-back2 $s12) (lang:explore-cmd $s11 back))
        ($_17 (test $out-back2 (LangExploreAtRootV1)))
        ($_18 (test (== $s12 $s11) True))
        ; Relational query & proof directly inside explorer session
        ((LangExploreResultV1 $out-q1 $s13)
          (lang:explore-cmd $s12 (query (following ("Odd" ("Zero")) $out))))
        ($_19 (test (case $out-q1 (((MilCompleteV1 $ans $st) $ans)))
                    (("Even" ("Odd" ("Zero"))))))
        ((LangExploreResultV1 $out-q2 $s14)
          (lang:explore-cmd $s13 (query once 5000 (following ("Odd" ("Zero")) $out))))
        ($_20 (test (case $out-q2 (((MilCompleteV1 $ans $st) $ans)))
                    (("Even" ("Odd" ("Zero"))))))
        ((LangExploreResultV1 $out-pr $s15)
          (lang:explore-cmd $s14 (prove (following ("Odd" ("Zero")) $out))))
        ($_21 (test (case $out-pr
                      (((MilProofV1 (MilCompleteV1 $ans $st) $pf) ($ans $pf))))
                    ((("Even" ("Odd" ("Zero")))) ("proof:FollowingOdd" ("proof:FollowingZero")))))
        ; Unknown command stays structured and leaves session unchanged
        ((LangExploreResultV1 $out-unk $s16) (lang:explore-cmd $s15 not-a-command))
        ($_22 (test $out-unk (LangExploreUnknownCmdV1 not-a-command)))
        ($_23 (test (== $s16 $s15) True)))
   ok)

; ---- 2. .module page explorer: examples/IterPoll.module ----------------------

!(lang:use poll "examples/IterPoll.module" "IterPoll")
!(let* (($room (lang:at poll ("Room")))
        ($sp (lang:explore $room "{poll, task, phase focus, fresh yes}"))
        ((LangExploreScriptV1 $outs $final)
          (lang:explore-script $sp (term admit show)))
        ($t0 (car-atom $outs))
        ($r1 (cdr-atom $outs))
        ($admit0 (car-atom $r1))
        ($shown0 (car-atom (cdr-atom $r1)))
        ($_1 (test $t0 ("RoomBag" ("Poll") ("Task") ("Phase" ("Focus")) ("Fresh" ("Yes")))))
        ($_2 (test (case $admit0
                     (((MilAdmitReportV1 (MilAdmitSummaryV1 $status $reg $cnt $g) $es) ($status $reg))))
                   (Admitted R3)))
        ($_3 (test (langdef:host-value? "string" $shown0) True)))
   ok)

; ---- 3. Inline HO MeTTa-IL session: colliding subst, @-sealing, live revise --

!(let* (($prog (lang:compile MeTTaIL
                 (quote ((in s0 (= (tick $x) (tock $x)))
                         (in s0 (= (tick $x) (alt $x)))))))
        ; 3a. Colliding capture-avoiding substitution + history + back
        ($sh0 (lang:explore $prog (mil:bind (x) (pair x y))))
        ((LangExploreResultV1 $sub1 $sh1) (lang:explore-cmd $sh0 (subst y x)))
        ; Bound x must be alpha-renamed away from free x (no capture!)
        ($bvar (case $sub1 (((mil:bind ($v) $body) $v) ($o $o))))
        ($_1 (test (== $bvar x) False))
        ($_2 (test (lang:alpha-eq $prog $sub1 (mil:bind (z) (pair z x))) True))
        ; Back restores original term cleanly
        ((LangExploreResultV1 $restored $sh2) (lang:explore-cmd $sh1 back))
        ($_3 (test $restored (mil:bind (x) (pair x y))))
        ; 3b. Quotation sealing across @ / mil:quote
        ($sq0 (lang:explore $prog (mil:quote (f x))))
        ((LangExploreResultV1 $sealed $sq1) (lang:explore-cmd $sq0 (subst x g)))
        ($_4 (test $sealed (mil:quote (f x))))
        ; 3c. Full lang:explore-script: live revise changes available steps, apply 2, history, back
        ($st0 (lang:explore $prog (tick 5)))
        ((LangExploreScriptV1 $script-outs $st-end)
          (lang:explore-script $st0
            (steps
             (apply 2)
             (revise (add-stage-rule s0 (= (tick $x) (extra $x))))
             steps
             (apply 2)
             history
             back
             term)))
        ; Unpack script outputs in order
        ($o0 (car-atom $script-outs))
        ($t1 (cdr-atom $script-outs))
        ($o1 (car-atom $t1))
        ($t2 (cdr-atom $t1))
        ($o2 (car-atom $t2))
        ($t3 (cdr-atom $t2))
        ($o3 (car-atom $t3))
        ($t4 (cdr-atom $t3))
        ($o4 (car-atom $t4))
        ($t5 (cdr-atom $t4))
        ($o5 (car-atom $t5))
        ($t6 (cdr-atom $t5))
        ($o6 (car-atom $t6))
        ($o7 (car-atom (cdr-atom $t6)))
        ($_5 (test $o0 ((0 "(in s0 (tock 5))") (1 "(in s0 (alt 5))"))))
        ($_6 (test $o1 (LangStepOutOfRangeV1 2 2)))
        ($_7 (test (case $o2
                     (((MilAdmitReportV1 (MilAdmitSummaryV1 $status $reg $cnt $g) $es) $status)))
                   Admitted))
        ($_8 (test $o3 ((0 "(in s0 (tock 5))") (1 "(in s0 (alt 5))") (2 "(in s0 (extra 5))"))))
        ($_9 (test $o4 (in s0 (extra 5))))
        ($_10 (test $o5 ("(tick 5)" "(in s0 (extra 5))")))
        ($_11 (test $o6 (tick 5)))
        ($_12 (test $o7 (tick 5)))
        ; Original $prog was NOT mutated by explorer (revise ...)
        ($_13 (test (lang:steps $prog (tick 5))
                    ((0 (in s0 (tock 5))) (1 (in s0 (alt 5)))))))
   ok)

!(println! (LangExplorerPassed))
