!(import! &self "../../../../lib/tcalc_gslt_cek_must.metta")
!(tcalc:cek-must any-value 5000 "tests/tcalc/modules/must/Search.module" "" LNil (evaluation (values "Answer")) "Goal" "\"Start\"")
!(tcalc:cek-must any-value 5000 "tests/tcalc/modules/must/Search.module" "" LNil (evaluation (values "Answer")) "Goal" "\"Finish\"")
!(tcalc:cek-must (value "\"Other\"") 5000 "tests/tcalc/modules/must/Search.module" "" LNil (evaluation (values "Answer")) "Goal" "\"Finish\"")
!(tcalc:cek-must any-value 5000 "tests/tcalc/modules/must/Search.module" "" LNil (evaluation (values "Answer")) "Goal" "\"Other\"")
!(tcalc:cek-must (value "\"Answer\"") 5000 "tests/tcalc/modules/must/Search.module" "" LNil (evaluation (values "Answer")) "Goal" "\"Answer\"")
!(tcalc:cek-must any-value 0 "tests/tcalc/modules/must/Search.module" "" LNil (evaluation (values "Answer")) "Goal" "\"Start\"")
!(tcalc:cek-must any-value 1 "tests/tcalc/modules/must/Search.module" "" LNil (evaluation (values "Answer")) "Goal" "\"Finish\"")
!(tcalc:cek-must fault 50 "tests/tcalc/modules/must/Search.module" "" LNil (evaluation (values "Answer")) "Goal" "\"Answer\"")
!(tcalc:cek-must (value "\"Missing\"") 5000 "tests/tcalc/modules/must/Search.module" "" LNil (evaluation (values "Answer")) "Goal" "\"Start\"")
!(tcalc:cek-must any-value 5000 "tests/tcalc/modules/must/Search.module" "" LNil (evaluation (values "Answer")) "Goal" "\"Missing\"")
!(tcalc:cek-must any-value -1 "tests/tcalc/modules/must/Search.module" "" LNil (evaluation (values "Answer")) "Goal" "\"Start\"")
!(tcalc:cek-answers (take 2) 3 "tests/tcalc/modules/must/Search.module" "" LNil (evaluation (values "Answer")) "Goal" "\"Start\"")
!(tcalc:cek-must-emitted any-value 100 "tests/tcalc/modules/gslt/Clock.module" "" LNil "Cek" "Time" "\"One\"")
!(tcalc:cek-must-emitted any-value 100 "tests/tcalc/modules/gslt/Absorbing.module" "" LNil "Cek" "Proc" "\"Zero\"")
; A value inside a continuation has yet to reach the final wrapper.
!(tcalc:cek-must (value "\"Answer\"") 5000 "tests/tcalc/modules/occurrences/OrderedAnswers.module" "" LNil
   (evaluation (values "Answer" "Left" "Right") (strict "Wrap" 0)) "Goal" "\"Wrap\"(\"Answer\")")
!(tcalc:cek-must (value "\"Left\"") 5000 "tests/tcalc/modules/occurrences/OrderedAnswers.module" "" LNil
   (evaluation (values "Answer" "Left" "Right") (strict "Wrap" 0)) "Goal" "\"Wrap\"(\"Answer\")")

(= (pair-must $strategy $fuel)
   (tcalc:cek-must (value "\"Ok\"") $fuel "tests/tcalc/modules/cek/UnreturningOperand.module"
     "" LNil $strategy "Result" "\"Pair\"(\"Tick\",\"Work\")"))
!(pair-must (evaluation (values "Done" "Ok") (strict "Pair" 0 1)) 5000)
!(pair-must (evaluation (values "Still" "Done" "Ok") (strict "Pair" 0 1)) 5000)
!(pair-must (evaluation (values "Still" "Done" "Ok") (strict "Pair" 0 1)) 0)

(= (body-must $goal $s)
   (tcalc:cek-must (value $goal) 5000 "tests/tcalc/modules/cek/MixedRulePlacements.module" "" LNil
     (evaluation (values "A" "B" "Result" "Under") (strict "Pair" 0 1)) "Term" $s))
!(body-must "\"Under\"(^.#0)" "\"Pair\"(\"Under\"(^.#0),\"B\")")
!(body-must "\"Under\"(^.#1)" "\"Pair\"(\"Under\"(^.#0),\"B\")")
!(body-must "\"Under\"(^.#0)" "\"Pair\"(\"Under\"(^.#1),\"B\")")
!(body-must "\"Under\"(^y.y)" "\"Pair\"(\"Under\"(^x.x),\"B\")")
!(body-must "\"Under\"(^x.\"Under\"(^y.#1))" "\"Under\"(^x.\"Under\"(^x.x))")

; The author installs a private guard for the complete child join.
(= (guarded-module) "tests/tcalc/modules/cek/PremiseValueRoots.module")
(= (guarded-must $goal $fuel $input) (tcalc:cek-must $goal $fuel (guarded-module) "Proofs" LNil (strategy "Inspect") "Term" $input))
!(guarded-must (value "\"Join\"(\"OnlyL\",\"OnlyR\")") 5000 "\"Join\"(\"OnlyL\",\"OnlyR\")")
!(guarded-must (value "\"Result\"(\"OnlyR\")") 5000 "\"Pick\"(\"OnlyR\")")
!(guarded-must any-value 5000 "\"Join\"(\"Leaf\",\"Leaf\")")
!(guarded-must (value "\"Result\"(\"Value\"(\"L\"))") 5000 "\"Join\"(\"Leaf\",\"Leaf\")")
!(guarded-must any-value 2 "\"Join\"(\"OnlyL\",\"OnlyR\")")

; A guarded source can loop even though another branch publishes Done.
(= (loop-module) "tests/tcalc/modules/cek/PremiseValueRoots.module")
(= (loop-watch $request $fuel $term) (tcalc:cek-must $request $fuel (loop-module) "Cycles" LNil (strategy "Watch") "Term" $term))
!(loop-watch any-value 5000 "\"Try\"(\"Spin\")")
!(loop-watch any-value 5000 "\"Try\"(\"Quiet\")")
!(loop-watch any-value 1 "\"Try\"(\"Quiet\")")
!(tcalc:cek-observe (observe (modality may) (target (value "\"Done\"")) (fuel 5000))
 (loop-module) "Cycles" LNil (strategy "Watch") "Term" "\"Try\"(\"Spin\")")

; Physical observation sees the cycle between two presentations.
!(tcalc:cek-must-emitted any-value 18000 "tests/tcalc/modules/must/Machine.module" "" LNil "Cek" "Atom" "\"B\"")
!(tcalc:cek-must-emitted any-value 18000 "tests/tcalc/modules/must/Machine.module" "" LNil "Cek" "Atom" "\"Other\"")
!(tcalc:cek-must-emitted any-value 2 "tests/tcalc/modules/must/Machine.module" "" LNil "Cek" "Atom" "\"B\"")
!(tcalc:cek-must-emitted any-value 18000 "tests/tcalc/modules/must/Machine.module" "" LNil "Cek" "Atom" "\"Ready\"")
