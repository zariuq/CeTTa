!(import! &self hedberg (Decision Excluded Found))
!(import! &self effects (AskFor Choose Fail Program Return))

; Pair two decisions. Either refutation is enough to rule out the pair.
(: decide-both (Definition
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi left (Decision A) (Pi right (Decision B)
    (Decision (Sigma x A B))))))
  (fn A (fn B (fn left (fn right
    (IndG Decision (Params A) (fn d (Decision (Sigma x A B)))
      (Cases
        (Case Found (fn x (IndG Decision (Params B) (fn d (Decision (Sigma x A B)))
          (Cases (Case Found (fn y (Found (Sigma a A B) (Pair x y))))
                 (Case Excluded (fn no (Excluded (Sigma a A B)
                    (fn pair (App no (Snd pair)))))))
          (Indices) right)))
        (Case Excluded (fn no (Excluded (Sigma a A B) (fn pair (App no (Fst pair)))))))
      (Indices) left)))))))

; The caller supplies decision procedures for the leaves and for universal
; quantification over each reply type. No default negative answer is used.
(: decide-results (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0) (Pi P (Pi a A (Sort 0))
    (Pi leaf (Pi a A (Decision (App P a)))
     (Pi each (Pi q Q (Pi B (Pi r (App R q) (Sort 0))
        (Pi tested (Pi r (App R q) (Decision (App B r)))
          (Decision (Pi r (App R q) (App B r))))))
      (Pi p (Program Q R A) (Decision (Ref AllResults Q R A P p)))))))))
  (fn Q (fn R (fn A (fn P (fn leaf (fn each (fn p
    (IndG Program (Params Q R A) (fn code (Decision (Ref AllResults Q R A P code)))
      (Cases
        (Case Return leaf)
        (Case Fail (Found Unit ()))
        (Case Choose (fn l (fn r (fn L (fn B
           (Ref decide-both (Ref AllResults Q R A P l) (Ref AllResults Q R A P r) L B))))))
        (Case AskFor (fn q (fn k (fn tests
           (App (App (App each q) (fn reply (Ref AllResults Q R A P (App k reply)))) tests))))))
      (Indices) p))))))))))
