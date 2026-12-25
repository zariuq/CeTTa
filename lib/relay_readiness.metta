!(import! &self identity (cong))
!(import! &self direction (Direction Left Right))
!(import! &self effects (AskFor chainProgram Choose Fail Program Return))

; A policy: take the right alternative only for a result available now.
; The public preview is pure data. It grants no right to run either arm.
(: Readiness (Inductive 1 (Pi A (Sort 0) (Sort 0))
    (Constructors (deferred (Pi A (Sort 0) (Readiness A)))
                  (available (Pi A (Sort 0) (Pi a A (Readiness A)))))))

(: readiness (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
     (Pi p (Program Q R A) (Readiness A)))))
  (fn Q (fn R (fn A (fn p
    (IndG Program (Params Q R A) (fn code (Readiness A))
       (Cases (Case Return (fn a (available A a)))
              (Case Fail (deferred A))
              (Case Choose (fn l (fn r (fn u (fn v (deferred A))))))
              (Case AskFor (fn q (fn k (fn answers (deferred A))))))
       (Indices) p)))))))

(: ifReady (Definition
  (Pi A (Sort 0) (Pi status (Readiness A) Direction))
  (fn A (fn status
    (IndG Readiness (Params A) (fn x Direction)
      (Cases (Case deferred Left) (Case available (fn a Right))) (Indices) status)))))

(: preferReady (Definition
   (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
      (Pi l (Program Q R A) (Pi r (Program Q R A) Direction)))))
   (fn Q (fn R (fn A (fn l (fn r (Ref ifReady A (Ref readiness Q R A r)))))))))

; If there is a return, only that continuation is consulted. Otherwise
; the pending operation survives substitution, whatever follows it.
(: resumeReady (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0) (Pi B (Sort 0)
     (Pi status (Readiness A) (Pi f (Pi a A (Program Q R B)) (Readiness B)))))))
  (fn Q (fn R (fn A (fn B (fn status (fn f
    (IndG Readiness (Params A) (fn s (Readiness B))
      (Cases (Case deferred (deferred B))
             (Case available (fn a (Ref readiness Q R B (App f a)))))
      (Indices) status)))))))))

(: readiness-chain (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0) (Pi B (Sort 0)
     (Pi p (Program Q R A) (Pi f (Pi a A (Program Q R B))
       (Id (Readiness B)
          (Ref readiness Q R B (Ref chainProgram Q R A B p f))
          (Ref resumeReady Q R A B (Ref readiness Q R A p) f))))))))
  (fn Q (fn R (fn A (fn B (fn p (fn f
    (IndG Program (Params Q R A)
       (fn s (Id (Readiness B)
          (Ref readiness Q R B (Ref chainProgram Q R A B s f))
          (Ref resumeReady Q R A B (Ref readiness Q R A s) f)))
       (Cases (Case Return (fn a (Refl (Ref readiness Q R B (App f a)))))
              (Case Fail (Refl (deferred B)))
              (Case Choose (fn l (fn r (fn u (fn v (Refl (deferred B)))))))
              (Case AskFor (fn q (fn k (fn answers (Refl (deferred B)))))))
       (Indices) p)))))))))

; Push a continuation through the choice only at the decision boundary.
; Neither the chosen program nor its journal is represented by status.
(: preparedChoice (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0) (Pi status (Readiness A)
     (Pi B (Sort 0) (Pi f (Pi a A (Program Q R B)) Direction))))))
  (fn Q (fn R (fn A (fn status (fn B (fn f
    (Ref ifReady B (Ref resumeReady Q R A B status f))))))))))

(: prepared-correct (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0) (Pi B (Sort 0)
     (Pi l (Program Q R A) (Pi r (Program Q R A) (Pi f (Pi a A (Program Q R B))
       (Id Direction
         (Ref preferReady Q R B (Ref chainProgram Q R A B l f) (Ref chainProgram Q R A B r f))
         (Ref preparedChoice Q R A (Ref readiness Q R A r) B f)))))))))
  (fn Q (fn R (fn A (fn B (fn l (fn r (fn f
    (Ref cong (Readiness B) Direction (Ref ifReady B)
       (Ref readiness Q R B (Ref chainProgram Q R A B r f))
       (Ref resumeReady Q R A B (Ref readiness Q R A r) f)
       (Ref readiness-chain Q R A B r f)))))))))))
