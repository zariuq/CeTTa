; Exercise the same entry point as the module compiler. No external
; schedule file is used. Keep the two racing alternatives and compare
; the spelling of binders surviving both deliveries.
!(import! &self system)
!(import! &self fs)
!(import! &self str)
!(import! &self "../../lib/tcalc_gslt_transform.metta")

(= (out:fail $what) (let $_ (println! (FAILED $what)) (system:exit 1)))
(= (out:equal $what $got $want)
   (if (== (repr $got) (repr $want)) ok (out:fail ($what $got $want))))

(= (out:invalid $case $value)
   (case $value (((gslt:invalid $_reason $_detail) ok) ($_ (out:fail (accepted $case $value))))))

(= (out:held $path $entry $input)
   (case (gslt:compile-outcomes $path $entry LNil $input)
     (((gslt:compile-outcomes $path $entry LNil $input) ok)
      ($other (out:fail (changed-request $entry $other))))))

; A rule has two formations. A permit is needed in either one.
(= (out:goal $program $goal)
   (let $text (str:concat $program (repr $goal))
     (tcalc:outcomes $text "")))

(= (out:carrier $program $sort $head)
   (let* (($request ("Request" ("East")))
          ($start ($head $request ("Free")))
          ($end ($head ("Owner" ("East"))))
          ($live (out:goal $program (derivations $sort $start)))
          ($idle (out:goal $program (derivations $sort ($head $request)))))
     (case ($live $idle)
       (((((edge $proof) (derivations complete $_a)) ((derivations complete $_b)))
         (let* (((prove $kind $source ~> $target $_witness) $proof)
                (ok (out:equal typed ($kind $source $target) ($sort $start $end)))
                ($replay (out:goal $program (check-proof $proof))))
           (case $replay ((((proof checked $_work)) ok) ($_ (out:fail (replay $replay)))))))
        ($_ (out:fail (carrier $sort $live $idle)))))))

(= (out:declared)
   (let* (((gslt:parser $parser) (gslt:module-parser))
          ($text (fs:read-text "examples/oslf/Deliveries.module"))
          ((gslt:module-read declared (Declared 2 0 $program))
             (gslt:project-module-text $parser $text "Mail"))
          ($_closed (langdef:close-authored-parser $parser))
          (ok (out:carrier $program "Store" "Items")))
     (out:carrier $program (HashBag "Item") (HashBag "Item"))))

(= (out:finished $rows $states)
   (case $rows
     ((($_policy $a $b (explored (states $n) (work $_w) (finished true) (cycle false)))
       (if (== $n $states) ($a $b) (out:fail (unexpected-states $states $n))))
      ($_ (out:fail (unfinished $rows))))))

(= (out:delivery $winner $loser)
   (outcome ("Delivered" ("Down") ("Letter"))
            ("Delivered" ("East") ("Seal" (key. ("Pair" ("Letter") key))))
            ("Delivered" ("North") ("Letter"))
            ("Delivered" ("South") ("Letter"))
            ("Delivered" ("Up") ("Letter"))
            ("Delivered" ("West") ("Seal" (seal. ("Pair" ("Letter") seal))))
            ("Owner" ($winner)) ("Request" ($loser))))

(= (out:mail $program)
   (let* (($ordinary (out:finished (tcalc:outcomes $program "oslf=reference") 192))
          ($expected ((out:delivery "East" "West") (out:delivery "West" "East")))
          ($_reference (out:equal ordinary $ordinary $expected))
          ($_disabled (out:equal disabled (out:finished (tcalc:planned-outcomes $program "oslf=reference" 3) 192) $ordinary))
          ($_automatic (out:equal automatic (out:finished (tcalc:outcomes $program "") 9) $ordinary))
          ($_serial (out:equal ordered (out:finished (tcalc:planned-outcomes $program "" 1) 9) $ordinary))
          ($_team (out:equal parallel (out:finished (tcalc:planned-outcomes $program "" 3) 9) $ordinary))
          ($_modes (map-atom ("observe=run" "budget=2") $p
                    (out:equal $p (tcalc:planned-outcomes $program $p 3) (tcalc:outcomes $program $p))))
          ($_width (case (tcalc:planned-outcomes $program "" 0)
                    (((Error $_c $_m) ok) ($_ (out:fail nonpositive-team))))))
     ok))

(= (out:budget)
   (let* (($text (fs:read-text "examples/oslf/parallel.tcalc"))
          ($both (out:finished (tcalc:outcomes $text "oslf=reference") 192))
          ($_low (case (tcalc:outcomes $text "budget=9")
                   ((($_policy (explored (states $_s) (work 9) (finished false) (cycle false))) ok)
                    ($bad (out:fail (budget 9 $bad))))))
          ($_ok (out:equal budget (out:finished (tcalc:outcomes $text "budget=10") 9) $both)))
     (out:equal workers (out:finished (tcalc:planned-outcomes $text "budget=10" 3) 9) $both)))

(= (out:framing)
   (let* (($src "tests/oslf/Framing.module")
          ($seed "{\"Full\"}")
          ($ordinary (gslt:planned-outcomes $src "Competition" LNil $seed "" 3))
          ($_race (out:equal race (out:finished $ordinary 3) ((outcome) (outcome ("Empty")))))
          ($_boundaries (map-atom ("ReplaceAll" "Exact" "Outside" "Guard" "Reenter" "Equal" "Whole") $t
            (out:held $src $t $seed)))
          ($_input (map-atom ("{z}" "{\"Items\"()}" "{\"Missing\"}" "{...tail}" "bad") $bad
            (out:invalid $bad (gslt:compile-outcomes $src "Competition" LNil $bad))))
          ($_unit (out:held "tests/oslf/Votes.module" "" "{}")))
     ok))

(= (out:votes)
   (case (gslt:planned-outcomes "tests/oslf/Ballots.module" "" LNil
           "{\"Vote\"(\"Ann\",\"Yes\"),\"Vote\"(\"Ann\",\"Yes\")}" "" 2)
     ((($_policy (outcome ("Vote" ("Ann") ("No")) ("Vote" ("Ann") ("No")))
          (explored $_s $_w (finished true) (cycle false))) ok)
      ($bad (out:fail (duplicates $bad))))))

!(let* ((($tag $nr $nf $program) (gslt:compile-outcomes "examples/oslf/Deliveries.module" "" LNil
                                   (fs:read-text "examples/oslf/Deliveries.term")))
        (ok (out:equal formation ($tag $nr $nf) (Compiled 2 0)))
        (ok (out:declared))
        (ok (out:mail $program))
        (ok (out:budget))
        (ok (out:framing))
        (ok (out:votes))
        ($_said (println! "Scoped deliveries, both winners, repeated votes, uninterpreted frames and fallback passed")))
   (system:exit 0))
!(system:exit 1)
