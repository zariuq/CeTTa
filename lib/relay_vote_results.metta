!(import! &self results (decide-both decide-results))
!(import! &self empty (Void))
!(import! &self hedberg (Decision Excluded Found))

(: all-votes (Definition
  (Pi P (Pi v Vote (Sort 0))
    (Pi test (Pi v Vote (Decision (App P v))) (Decision (Pi v Vote (App P v)))))
  (fn P (fn test
    (IndG Decision (Params (Sigma y (App P pass) (App P veto)))
      (fn d (Decision (Pi v Vote (App P v))))
      (Cases
        (Case Found (fn pair (Found (Pi v Vote (App P v))
          (fn v (IndG Vote (Params) P
            (Cases (Case pass (Fst pair)) (Case veto (Snd pair))) (Indices) v)))))
        (Case Excluded (fn no (Excluded (Pi v Vote (App P v))
          (fn all (App no (Pair (App all pass) (App all veto))))))))
      (Indices) (Ref decide-both (App P pass) (App P veto) (App test pass) (App test veto)))))))

(: decide-pass (Definition
  (Pi v Vote (Decision (Id Vote v pass)))
  (fn v (IndG Vote (Params) (fn w (Decision (Id Vote w pass)))
    (Cases
      (Case pass (Found (Id Vote pass pass) (Refl pass)))
      (Case veto (Excluded (Id Vote veto pass) (fn no
        (J Vote veto (fn w (fn p (IndG Vote (Params) (fn u (Sort 0))
            (Cases (Case pass Void) (Case veto Unit)) (Indices) w)))
          () pass no)))))
    (Indices) v))))

; A binary reply at each question, with a policy on the final action.
; Use the checked decision itself, not the shape of an answer from a handler.
(= (policy:audit $Q $C $gs $client)
  (Ref decide-results $Q (fn q Vote) $C
    (fn x (Id Vote (Ref decide $C x $gs) pass))
    (fn x (Ref decide-pass (Ref decide $C x $gs)))
    (fn q (Ref all-votes)) $client))
