!(import! &self diagnose)
!(import! &self report)
!(import! &self report (certified))

; Screen many proposed tables under one freshly checked family.
; A different variable per cell allows independent edits. Freshen
; the entire pattern per test: no table constrains the following one.
(= (mask:pattern $cells)
   (map-atom $cells $row
     (map-atom $row $bit
       (if (== $bit Free) (copy_term $hole) $bit))))

(= (mask:screen $pattern $rows)
   (case (diagnose:validate $rows 0)
     (((Columns $n)
        (let $copy (copy_term $pattern)
          (unify $copy $rows Fits Outside)))
      ($bad $bad))))

(= (mask:series $m $rows $program $bound $proposals)
   (if (== (get-metatype $proposals) Expression)
      (case (mask:prepare $m $rows $program $bound)
        (((Reusable $cells $h)
           (let* (($pat (mask:pattern $cells))
                  ($result (map-atom $proposals $xs (mask:screen $pat $xs))))
             (quote (Series (Reusable $cells $h) $result))))
         ($bad $bad)))
      BadSeries))

; A cheaper independent alternative for concrete certificates: try
; only the proof body, never its old type or its original verdict.
(= (repair:recheck $m $rows $tree $bound $old)
   (case (diagnose:validate $rows $bound)
     (((Columns $n)
        (if (repair:tree $tree)
           (case $old
             (((CandidateProof (certified $prior $op $b $reasons))
                (let* (($program (diagnose:program $tree))
                       ($xs (report:catalog $rows))
                       ($depth (diagnose:nat $bound))
                       ($candidate (quote (CandidateProof (certified $xs $program $depth $reasons)))))
                  (repair:check $m $rows $tree $bound Rechecked $candidate)))
              ($other NeedBody)))
           InvalidPlan))
      ($bad $bad))))
