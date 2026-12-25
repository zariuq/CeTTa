; Evidence is required at every Return, on both sides of Choose, and
; for each well-typed reply at AskFor. This says nothing about whether
; an answer is found. In particular Fail has no Return to justify.
!(import! &self effects (AskFor Choose Fail Program Return))

(: AllResults (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
    (Pi P (Pi a A (Sort 0)) (Pi p (Program Q R A) (Sort 0))))))
  (fn Q (fn R (fn A (fn P (fn p
    (IndG Program (Params Q R A) (fn code (Sort 0))
      (Cases (Case Return (fn a (App P a)))
             (Case Fail Unit)
             (Case Choose (fn l (fn r (fn L (fn B (Sigma first L B))))))
             (Case AskFor (fn q (fn k (fn proofs
               (Pi answer (App R q) (App proofs answer)))))))
      (Indices) p))))))))

; Attach a checked reason to each result without consulting a handler,
; choosing a branch or dropping a branch that needs a reason.
(: certify-results (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
    (Pi P (Pi a A (Sort 0)) (Pi p (Program Q R A)
      (Pi reasons (Ref AllResults Q R A P p)
        (Program Q R (Sigma a A (App P a)))))))))
  (fn Q (fn R (fn A (fn P (fn p
    (IndG Program (Params Q R A)
      (fn code (Pi reasons (Ref AllResults Q R A P code)
        (Program Q R (Sigma a A (App P a)))))
      (Cases
        (Case Return (fn x (fn h (Return Q R (Sigma a A (App P a)) (Pair x h)))))
        (Case Fail (fn h (Fail Q R (Sigma a A (App P a)))))
        (Case Choose (fn l (fn r (fn L (fn B (fn h
          (Choose Q R (Sigma a A (App P a)) (App L (Fst h)) (App B (Snd h)))))))))
        (Case AskFor (fn q (fn k (fn proofs (fn h
          (AskFor Q R (Sigma a A (App P a)) q
            (fn answer (App (App proofs answer) (App h answer))))))))))
      (Indices) p))))))))
