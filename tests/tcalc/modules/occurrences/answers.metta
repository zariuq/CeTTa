!(import! &self "../../../../lib/tcalc_gslt_cek_occurrences.metta")
(= (ask $r $n $input)
   (tcalc:cek-answers $r $n "tests/tcalc/modules/occurrences/OrderedAnswers.module" "" LNil
     (evaluation (values "Answer" "Left" "Right") (strict "Wrap" 0)) "Goal" $input))

!(ask first 1 "\"Start\"")
!(ask first 2 "\"Start\"")
!(ask (take 2) 2 "\"Start\"")
!(ask (take 3) 4 "\"Start\"")
!(ask all 5 "\"Start\"")
!(ask (take 0) 0 "\"Spin\"")
!(ask all 1 "\"Answer\"")
!(ask (take 2) 1 "\"Answer\"")
!(ask all 1 "\"Stop\"")
!(ask (take 2) 3 "\"Merge\"")
!(ask first 3 "\"Race\"")
!(ask all 3 "\"Race\"")
!(ask all 1 "\"NoSuchConstructor\"")
!(ask (take -1) 3 "\"Start\"")
!(ask all 0.5 "\"Start\"")
!(tcalc:cek-answers all 3 "tests/tcalc/modules/control/CallByValue.module" "" LNil
  (evaluation (values "Ok" "Lam") (strict "App" 0 1)) "Term" "\"Ok\"")

; Both ground rule occurrences survive the public Transform store as ordinal-labelled edges.
!(let $p (parse "((store set) (step every) (need x) (rule a (read (need x)) (make (occ-edge 0 LNil x y))) (rule b (read (need x)) (make (occ-edge 1 LNil x y))))")
  (case (gslt:obs-ran (gslt:tuple-list (tcalc:outcomes $p "")))
    (((Ran $atoms True $halt) (occ:successors x 0 2 $atoms)))))
