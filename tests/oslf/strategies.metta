; Selected execution extends the guest with ordinary typed control states.
(= (control:page $file) (str:concat "tests/tcalc/modules/cek/" $file))
(= (control:opts $mode) ((str:concat "strategy=" $mode)))
(= (control:run $bin $file $mode $rows)
   (exam:batch $bin (control:page $file) (control:opts $mode) $rows))

(= (control:result $run $result ($t $v $answer))
   ((format-args "(reach ({} {}))" ($result $v))
    (format-args "({} {})" ($run $t)) 48 $answer))
(= (control:outputs $bin $file $mode $sort $rows)
   (let* (($text (exam:run $bin (append ("--ntt" (control:page $file)) (control:opts $mode))))
          ($ports (json:array-items (json:parse-at $text ("strategies" "ports"))))
          (($port) (filter-atom $ports $p (== (json:get $p "sort") $sort)))
          ($run (json:get $port "run")) ($result (json:get $port "result")))
     (control:run $bin $file $mode (map-atom $rows $row (control:result $run $result $row)))))

(= (control:source $bin $dir)
   (let* (($file (control:page "LocalStrategies.module"))
          ($discard "(App (Lam (lam x Ok)) (App Ok Ok))")
          ($nested "(App (App (Lam (lam x (Lam (lam y Ok)))) Ok) Ok)")
          ($run (format-args "(RunTerm {})" ($discard)))
          ($q "(reach (ResultTerm Ok))")
          ($_base (exam:batch $bin $file () (("(reach Ok)" $discard 8 "established") ("(reach Ok)" $nested 8 "refuted"))))
          ($_named (control:run $bin "ImportedStrategies.module" "ImportedCBN"
                     (("(dia (under Act1_0 (rule Beta)) top)" $run 8 "established"))))
          ($_spare (control:run $bin "LocalStrategies.module#Spare" "ByName"
                     (("(dia (is (ResultValue Stop)))" "(RunValue Stop)" 8 "established"))))
          ($_decide (exam:batch $bin "tests/tcalc/absent_judgments.module#Kernel" ()
                     (("(judges (runs ? Text))" "(The Name)" 8 "established")
                      ("(judges (runs ? Text))" "(Untyped Name)" 8 "established")
                      ("(judges (runs ? Text))" "(New One)" 8 "refuted")
                      ("(judges (type ? Text))" "Name" 8 "refuted")))))
     (map-atom ("ByName" "ByValue") $key
       (let* (($lazy (== $key "ByName"))
              ($opts (control:opts $key))
              ($identity "(RunTerm (App (Lam (lam x x)) Ok))")
              ($rows (exam:batch $bin $file $opts
                      (($q $run 8 (exam:verdict $lazy))
                       ($q (format-args "(RunTerm {})" ($nested)) 8 "established")
                       ($q $identity 8 "established")
                       ("(dia (is (ResultTerm Ok)))" "(RunTerm Ok)" 8 "established")
                       ("(dia top)" "(ResultTerm Ok)" 8 "refuted")
                       ("(box bot)" "(RunTerm (App Ok Ok))" 8 "established")
                       ($q "(RunTerm (App Ok Ok))" 8 "refuted")
                       ("(dia (is (RunTerm (Lam (lam z Ok)))))"
                        "(RunTerm (Lam (lam x (App (Lam (lam y Ok)) x))))" 8 "refuted"))))
              ($proof (index-atom $rows 2))
              (ok (exam:reject-old $bin $file (control:opts (if $lazy "ByValue" "ByName")) $q $identity 8 $proof))
              (ok (exam:reject-old $bin $file () $q $identity 8 $proof))
              (ok (exam:refuse $bin (append ($file "(reach Ok)" $discard) $opts) "running state"))
              ($image (exam:run $bin (append ("--ntt" $file) $opts)))
              (ok (exam:check $key (json:parse-at $image ("strategies" "ports" 0 "value")) "ReadyTerm"))
              ($text (exam:run $bin (append ("--transform" $file) $opts)))
              (ok (exam:contains $key $text "(rewrite \"Beta\""))
              (ok (exam:contains $key $text "(mode ReadyTerm"))
              (ok (exam:roundtrip $bin $file $opts $dir))
              ($_right (control:run $bin "LocalArgumentOrders.module#right.Lambda" $key
                        (($q "(RunTerm (App (App Ok Ok) (Lam (lam x Ok))))" 8 (exam:verdict $lazy))))))
          (if $lazy
             (let* (($edited (exam:save (str:concat $dir "/Edited.module")
                              (exam:replace (fs:read-text $file) "App(■, _);" "App(■, _); App(Value, ■);")))
                    (ok (exam:reject-old $bin $edited $opts $q $run 8 (car-atom $rows)))
                    ($_other (exam:one $bin $edited $opts $q $run 8 "refuted"))) ok)
             ok)))))

(= (control:recursive $bin)
   (let* (($term "(RunTerm (Pair Tick Tock))")
          ($_mixed (control:run $bin "RecursiveValues.module" "Mixed"
            (("(dia (is (RunTerm (Tagged Raise Ok))))" "(RunTerm (Tagged Raise Tick))" 8 "established")
             ("(reach (ResultTerm (Tagged Good Ok)))" "(RunTerm (Tagged Raise Tick))" 8 "established")))))
     (map-atom ("LeftFirst" "RightFirst" "Inherited" "InheritedFocus") $key
       (let* (($r (== $key "RightFirst"))
              ($rows (control:run $bin "RecursiveValues.module" $key
                     (("(dia (is (RunTerm (Pair Ok Tock))))" $term 8 (exam:verdict (not $r)))
                      ("(dia (is (RunTerm (Pair Tick Ok))))" $term 8 (exam:verdict $r))
                      ("(reach (ResultTerm (Pair Ok Ok)))" $term 8 "established")
                      ("(reach (ResultTerm (Envelope Ok Spin)))" "(RunTerm (Envelope Tick Spin))" 8 "established")
                      ("(nu X (dia X))" "(RunTerm Spin)" 8 "established")
                      ("(atLeast 2 top)" "(RunTerm Fork)" 8 "established")
                      ("(atLeast 2 top)" "(RunTerm Flip)" 8 "refuted"))))
              ($seen (json:parse-at (index-atom $rows 6) ("observations" 0)))
              (ok (exam:check occurrences (size-atom (json:array-items (json:get $seen "edges"))) 2))
              (($x $y) (json:array-items (json:get $seen "targets"))))
         (exam:check equal-targets $x $y)))))

(= (control:words $bin)
   (let* (($page "LocalEvaluationWords.module")
          ($modes (("ByName" False False) ("ByValue" True False) ("HeadSpine" False True)
                  ("Normal" False True) ("HybridNormal" False True) ("Applicative" True True)
                  ("HybridApplicative" True True)))
          ($self "(Lam (lam u (App u u)))")
          ($div (format-args "(RunTerm (App (Lam (lam x Ok)) (App {} {})))" ($self $self)))
          ($body "(Lam (lam x (App (Lam (lam y (Lam (lam z y)))) x)))")
          ($run (format-args "(RunTerm {})" ($body)))
          ($q "(reach (ResultTerm Ok))")
          ($_visits (map-atom $modes $row
             (let* ((($mode $strict $below) $row)
                    ($proofs (control:run $bin $page $mode
                     (($q $div 40 (exam:verdict (not $strict)))
                      ("(nu X (dia X))" $div 40 (exam:verdict $strict))
                      ($q "(RunTerm (App (Lam (lam x Ok)) (App Ok Ok)))" 40 "established")
                      ("(reach (ResultTerm (Lam (lam a (Lam (lam b a))))))" $run 40 (exam:verdict $below))
                      ((format-args "(reach (ResultTerm {}))" ($body)) $run 40 (exam:verdict (not $below)))
                      ("(reach (ResultTerm (App Ok Ok)))" "(RunTerm (App Ok Ok))" 40 "established")
                      ("(reach (ResultTerm (App (Lam (lam x x)) Ok)))" "(RunTerm (App (Lam (lam x x)) Ok))" 40 "refuted")))))
               (exam:check $mode (json:parse-at (car-atom $proofs) ("strategies" "execution")) "instructions"))))
          ($wait "(And (And False True) Loop)")
          ($_bool (map-atom ("RootFirst" "FreezeAnd" "DemandFirst") $mode
             (let $stop (== $mode "FreezeAnd")
               (size-atom (control:outputs $bin "LocalEvaluationWords.module#bools.Bool" $mode "Exp"
                  (($wait "False" (exam:verdict (not $stop))) ($wait $wait (exam:verdict $stop))
                   ("Loop" "Boom" "established")))))))
          ($data "LocalEvaluationWords.module#data.Before")
          ($_tick (map-atom ("StopAtTick" "ReturnTick" "TryTick" "DefaultTick") $mode
             (let $step (or (== $mode "TryTick") (== $mode "DefaultTick"))
               (size-atom (control:outputs $bin $data $mode "Term"
                   (("Tick" "Tick" (exam:verdict (not $step))) ("Tick" "Ok" (exam:verdict $step))))))))
          ($_retry (control:outputs $bin $data "Retry" "Term"
                      (("(Same (Pair Tick Ok))" "(Envelope Ok Note)" "established")
                       ("(Same (Pair Ok Ok))" "(Envelope Ok Note)" "established"))))
          ($_digits (control:outputs $bin "QuestionStrategies.module" "Answers" "Digits"
                      (("(Succ Zero)" "(Succ Zero)" "established")))))
     (exam:check modes (size-atom $_visits) 7)))

; A missed root permits a return only when all matching rules are covered.
(= (control:roots $bin $dir)
   (let* (($_roots (control:outputs $bin "ValueRootPatterns.module" "Inspect" "Term"
                     (("(Choose Red Blue)" "First" "established")
                      ("(Choose Red Blue)" "Second" "established")
                      ("(Choose Red Blue)" "(Choose Red Blue)" "refuted")
                      ("(Choose Green Green)" "(Choose Green Green)" "established")
                      ("(Choose Paint Blue)" "First" "established")
                      ("(Choose (Shade Red) Green)" "(Box Green)" "established"))))
          ($other "(Check (Leaf Zero) (Leaf One) Pending)")
          ($_same (control:outputs $bin "NonlinearValueRoots.module" "Inspect" "Term"
                     (("(Check (Leaf Zero) (Leaf Zero) Pending)" "Yes" "established")
                      ($other $other "established") ($other "Yes" "refuted"))))
          ($_p (control:outputs $bin "PremiseValueRoots.module" "Inspect" "Term"
                     (("(Run Leaf)" "(Result (Value R))" "established")
                      ("(Run Leaf)" "(Run Leaf)" "refuted")
                      ("(Run (Value R))" "(Run (Value R))" "established")
                      ("(Join OnlyL OnlyR)" "(Join OnlyL OnlyR)" "established")
                      ("(Join Leaf Leaf)" "(Join Leaf Leaf)" "refuted")
                      ("(Pick OnlyL)" "(Result OnlyL)" "established")
                      ("(Nested (Box Leaf))" "(Result (Value L))" "established"))))
          ($scope "ScopedPremiseJoins.module")
          ($duo "(Duo (lam x (lam y (Choice x y))))")
          ($_joins (control:outputs $bin $scope "JoinScopes" "Term"
                     (("(Box (lam x (Choice x Ok)))" "(Lam (lam y y))" "established")
                      ("(Box (lam x (Choice x Ok)))" "(Lam (lam y Ok))" "established")
                      ("(Box (lam x (Same x Ok)))" "(Box (lam x (Same x Ok)))" "established")
                      ("(Box (lam x (Same x x)))" "(Lam (lam y Ok))" "established")
                      ($duo "(Lam (lam a (Lam (lam b a))))" "established")
                      ($duo "(Lam (lam a (Lam (lam b b))))" "established") ($duo $duo "refuted"))))
          ($t "(Box (lam x x))")
          ($entry (str:concat $scope "#SingleCalls"))
          ($rows (control:outputs $bin $entry "SingleScope" "Term"
                     (($t $t "established") ("(Box (lam x Leaf))" "(Box (lam x Leaf))" "refuted"))))
          ($text (exam:replace (fs:read-text (control:page $scope)) "ReduceLeaf :"
                              "Every : \"Box\"(^.x) ~> \"Ok\"; ReduceLeaf :"))
          ($edited (str:concat (exam:save (str:concat $dir "/Scoped.module") $text) "#SingleCalls"))
          ($opts (control:opts "SingleScope"))
          (($q $s $d $_) (control:result "RunTerm" "ResultTerm" ($t $t "established")))
          (ok (exam:reject-old $bin $edited $opts $q $s $d (car-atom $rows)))
          ($_now (exam:one $bin $edited $opts $q $s $d "refuted"))
          ($_hit (exam:one $bin $edited $opts "(reach (ResultTerm Ok))" $s $d "established"))) ok))

(= (control:conditions $bin $dir)
   (let* (($path (control:page "RootFallbackBoundaries.module#OpenTable"))
          ($opts (control:opts "Examine"))
          ($t "(RunT (Watch Yes))")
          ($hit "(reach (ResultT Yes))")
          ($miss "(reach (ResultT (Watch Yes)))")
          ($pending (exam:pending $bin $path $opts $miss $t 4))
          (ok (exam:check table (json:parse-at $pending ("strategies" "root_conditions" 0 "relation")) "allowed"))
          (ok (exam:check open (json:parse-at $pending ("strategies" "root_conditions" 0 "closed")) False))
          ($table (exam:save (str:concat $dir "/Conditions") "(allowed (Watch Yes))\n"))
          ($given (append $opts ((str:concat "tables=" $table))))
          ($_unknown (exam:pending $bin $path $given $miss $t 4))
          ($_answer (exam:save $table "(allowed Yes)\n"))
          ($_fires (exam:one $bin $path $given $hit $t 4 "established"))
          ($_empty (exam:save $table "closed allowed\n"))
          (($proof $_blocked) (exam:batch $bin $path $given
              (($miss $t 4 "established") ($hit $t 4 "refuted"))))
          (ok (exam:check closed (json:parse-at $proof ("strategies" "root_conditions" 0 "closed")) True))
          ($_changed (exam:save $table "closed allowed\n(allowed Yes)\n"))
          (ok (exam:reject-old $bin $path $given $miss $t 4 $proof))
          ($_now (exam:batch $bin $path $given (($hit $t 4 "established") ($miss $t 4 "refuted"))))) ok))

(= (control:aliases $bin $dir)
   (let* (($rows (control:run $bin "RootFallbackBoundaries.module#Quotient" "Examine"
                    (("(reach (ResultT R))" "(RunT (Test L R))" 8 "established")
                     ("(reach (ResultT (Test L R)))" "(RunT (Test L R))" 8 "refuted")
                     ("(dia (is (RunT L)))" "(RunT (Test R R))" 8 "established")
                     ("(reach (ResultT L))" "(RunT R)" 8 "established"))))
          (ok (exam:check assumption (json:parse-at (car-atom $rows) ("assuming" 0 "law")) "Alias"))
          ($text "Module Aliases { Theory T { Types { T; } Terms { T ::= \"L\" | \"R\" | \"End\"; }
                    Equations { Alias: L = R; } Rewrites { Go: R ~> End; } }
                    Strategy Examine for T { Value { L; R; End; } } theory T }")
          ($file (exam:save (str:concat $dir "/Aliases.module") $text))
          ($opts (control:opts "Examine"))
          ($_equal (exam:batch $bin $file $opts
                   (("(reach (ResultT End))" "(RunT L)" 8 "established")
                    ("(reach (ResultT End))" "(RunT R)" 8 "established")
                    ("(reach (ResultT R))" "(RunT L)" 8 "refuted")))))
     (map-atom (("L; R;" "L;" "value test") ("R; End; } }" "R; End; } R: ; }" "instructions")
                ("Alias: L = R" "Alias: x = R" "invariant")) $row
       (let* ((($old $new $reason) $row) ($_file (exam:save $file (exam:replace $text $old $new))))
         (exam:refuse $bin (append ("--ntt" $file) $opts) $reason)))))

(= (control:demands $bin $dir)
   (let* (($file "NestedDemand.module")
          ($t "(Pick Task Other)")
          ($modes (map-atom ("Retry" "Default" "AllFields" "Quoted" "Guard") $name
             (size-atom (control:outputs $bin $file $name "T"
               (($t "(Pick Stop Other)" "established") ($t $t "refuted")
                ("(Pick Task Task)" "(Pick Stop Task)" (exam:verdict (not (== $name "Guard")))))))))
          ($retry (map-atom ("Retry" "AllFields") $key
             (size-atom (control:run $bin $file $key
               (("(reach (ResultT Stop))" "(RunT (Or Task Spin))" 26 (exam:verdict (== $key "Retry")))
                ("(nu X (dia X))" "(RunT (Or Task Spin))" 26 (exam:verdict (== $key "AllFields"))))))))
          ($text (fs:read-text (control:page $file)))
          ($path (str:concat $dir "/Patterns.module"))
          ($names (map-atom (("(Pick \"Stop\" x)" "established") ("(Pick \"Stop\"() x)" "established")
                            ("(Pick y x)" "refuted")) $choice
            (let* ((($pat $expected) $choice)
                   ($_p (exam:save $path (exam:replace $text "(Pick Stop x)" $pat)))
                   ($_r (exam:one $bin $path (control:opts "Retry") "(reach (ResultT (Pick Stop Other)))"
                                  "(RunT (Pick Task Other))" 48 $expected))) ok)))
          ($bad (map-atom ("*: root; *: ;" "*: demanded(missed);" "*: other;") $replacement
                  (let $p (exam:save $path (exam:replace $text "*: demanded, root;" $replacement))
                    (exam:refuse $bin ("--ntt" $p) "refused")))))
      (exam:check visits ($modes $retry $names $bad) ((3 3 3 3 3) (2 2) (ok ok ok) (ok ok ok)))))

(= (control:errors $bin $dir)
   (let* (($modes (map-atom (
            ("LocalStrategies.module" "BadField" "unknown evaluation field")
            ("LocalStrategies.module" "Twice" "ambiguous")
            ("LocalStrategies.module" "Absent" "no evaluation")
            ("ImportedStrategies.module" "ByName" "no evaluation")
            ("LocalEvaluationWords.module#data.Before" "BadField" "no individual Strategy field")
            ("LocalEvaluationWords.module#data.Before" "BadMode" "no evaluation")
            ("RecursiveValues.module" "Incomplete" "exactly the value fields")
            ("RecursiveValues.module" "BadBinder" "binder")) $item
             (let ($file $mode $why) $item
               (exam:refuse $bin ("--ntt" (control:page $file) (str:concat "strategy=" $mode)) $why))))
          (ok (exam:refuse $bin ("--ntt" "tests/tcalc/computed_premises.module#Typing" "strategy=Bare") "proof search"))
          ($source (fs:read-text (control:page "LocalStrategies.module")))
          ($path (str:concat $dir "/BadOrder.module"))
          ($orders (map-atom (("App(■, _);" "App(■, _); App(_, ■);") ("App(■, _);" "App(Value, ■);")
                       ("App(■, _);" "App(■, ■);") ("App(■, _);" "App(_,_);")
                       ("Lam(_); Ok;" "Lam(_); Ok; Ok;") ("Lam(_); Ok;" "Lam; Ok;")) $row
             (let* ((($a $b) $row) ($_edit (exam:save $path (exam:replace $source $a $b))))
               (exam:refuse $bin ("--ntt" $path "strategy=ByName") "refused"))))
          (ok (exam:check refusals ((size-atom $modes) (size-atom $orders)) (8 6)))
          ($_changed (exam:save $path (exam:replace $source "      Term;" "      Term; ControlState;")))
          ($image (exam:run $bin ("--ntt" $path "strategy=ByName")))
          ($state (json:parse-at $image ("strategies" "state")))
          (ok (exam:check reserved (== $state "ControlState") False))
          ($port (json:parse-at $image ("strategies" "ports" 0)))
          ($start (format-args "({} (App (Lam (lam x Ok)) (App Ok Ok)))" ((json:get $port "run"))))
          ($q (format-args "(reach ({} Ok))" ((json:get $port "result"))))
          ($_ran (exam:one $bin $path ("strategy=ByName") $q $start 8 "established"))) ok))

; A strategy is part of the selected definition even when the observation
; uses the declared relation. Importing the relation does not inherit it.
(= (control:unselected $bin $dir)
   (let* (($text (fs:read-text (control:page "LocalStrategies.module")))
          ($source (exam:save (str:concat $dir "/Local.module") $text))
          ($importer (exam:save (str:concat $dir "/Import.module")
             "import \"Local.module\" as M Module Uses { Theory Main { M.Lambda() } theory Main }"))
          ($t "(App (Lam (lam x Ok)) (App Ok Ok))") ($q "(dia (is Ok))")
          ($proof (exam:one $bin $source () $q $t 4 "established"))
          ($signature "\"strategies\":{\"declared\":6,\"selected\":null}")
          (ok (exam:contains source (exam:run $bin ("--ntt" $source)) $signature))
          (ok (exam:contains original $proof $signature))
          (ok (exam:reject-old $bin $source () $q $t 4 (exam:replace $proof "\"selected\":null" "\"selected\":\"ByValue\"")))
          (ok (exam:check import (exam:count (exam:run $bin ("--ntt" $importer)) "\"strategies\"") 0))
          (ok (exam:checked $bin $importer () (($q $t 4 "established"))))
          ($bad (map-atom (("Strategy ByValue" "Stragegy ByValue") ("for Lambda" "via Lambda")
                ("Eval {" "Compute {") ("seq App" "foo App") ("Value {" "Rules {")
                ("Focus {" "Eval {") ("Lam(_)" "Lam(Term)")) $pair
             (let* ((($old $new) $pair)
                    ($_ (exam:save $source (exam:first $text $old $new)))
                    (ok (exam:refuse $bin ("--ntt" $source) "refused")))
               (exam:refuse $bin ("--ntt" $importer) "refused"))))
          (ok (exam:all spelling $bad 7)))
     (exam:all unselected (map-atom ("Given { f(a); } f: all@G;" "Given { f(a); } f: a when b is c;"
          "Given { f(a); } Digits { Z; } Arithmetic { f(a) via f; }" "Value { Ok; } App: 3;"
          "App: argument when function was Ok;") $block
         (let $body (format-args "Module Test { Theory X { Types { A; } } Strategy S for X { {} } theory X }" ($block))
           (exam:refuse $bin ("--ntt" (exam:save $source $body)) "refused"))) 5)))
