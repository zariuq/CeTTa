!(import! &self relay_identity)

; Invert a path and follow it by the same path. This is path induction,
; not an assumption that all loops at the endpoint are trivial.
(: cancel (Definition
  (Pi A (Sort 0) (Pi x A (Pi y A (Pi p (Id A x y)
    (Id (Id A y y) (Ref trans A y x y (Ref sym A x y p) p) (Refl y))))))
  (fn A (fn x (fn y (fn p
    (J A x
       (fn z A (fn r (Id A x z)
          (Id (Id A z z) (Ref trans A z x z (Ref sym A x z r) r) (Refl z))))
       (Refl (Refl x)) y p)))))))

(: Selector (Definition
  (Pi A (Sort 0) (Pi x A (Sort 0)))
  (fn A (fn x (Pi y A (Pi p (Id A x y) (Id A x y)))))))

; A selector may change the base loop. Correct it once at the base.
(: straighten (Definition
  (Pi A (Sort 0) (Pi x A (Pi c (Ref Selector A x) (Ref Selector A x))))
  (fn A (fn x (fn c (fn y (fn p
    (Ref trans A x x y
         (Ref sym A x x (App (App c x) (Refl x))) (App (App c y) p)))))))))

(: straightens (Definition
  (Pi A (Sort 0) (Pi x A (Pi c (Ref Selector A x) (Pi y A (Pi p (Id A x y)
     (Id (Id A x y) (Ref straighten A x c y p) p))))))
  (fn A (fn x (fn c (fn y (fn p
     (J A x
       (fn z A (fn r (Id A x z) (Id (Id A x z) (Ref straighten A x c z r) r)))
       (Ref cancel A x x (App (App c x) (Refl x))) y p))))))))

; Two selected paths being equal is evidence, not an instruction to
; turn off path distinctions in the conversion algorithm.
(: hedberg (Definition
  (Pi A (Sort 0) (Pi x A (Pi c (Ref Selector A x) (Pi y A
    (Pi p (Id A x y) (Pi q (Id A x y)
      (Pi constant (Id (Id A x y) (App (App c y) p) (App (App c y) q))
         (Id (Id A x y) p q))))))))
  (fn A (fn x (fn c (fn y (fn p (fn q (fn constant
     (Ref trans (Id A x y) p (Ref straighten A x c y p) q
       (Ref sym (Id A x y) (Ref straighten A x c y p) p (Ref straightens A x c y p))
       (Ref trans (Id A x y) (Ref straighten A x c y p) (Ref straighten A x c y q) q
          (Ref cong (Id A x y) (Id A x y)
             (fn w (Ref trans A x x y (Ref sym A x x (App (App c x) (Refl x))) w))
             (App (App c y) p) (App (App c y) q) constant)
          (Ref straightens A x c y q))))))))))))

(: Void (Inductive 0 (Sort 0) (Constructors)))
(: Decision (Inductive 1 (Pi A (Sort 0) (Sort 0))
   (Constructors
     (Found (Pi A (Sort 0) (Pi reason A (Decision A))))
     (Excluded (Pi A (Sort 0) (Pi refute (Pi reason A Void) (Decision A)))))))

(: absurd (Definition (Pi A (Sort 0) (Pi v Void A))
  (fn A (fn v (IndG Void (Params) (fn impossible Void A) (Cases) (Indices) v)))))

(: select-proof (Definition (Pi A (Sort 0) (Pi d (Decision A) (Pi x A A)))
   (fn A (fn d (IndG Decision (Params A)
     (fn choice (Decision A) (Pi x A A))
     (Cases (Case Found (fn proof (fn x proof)))
            (Case Excluded (fn refute (fn x (Ref absurd A (App refute x))))))
     (Indices) d)))))

(: constant-proof (Definition
  (Pi A (Sort 0) (Pi d (Decision A) (Pi x A (Pi y A
    (Id A (Ref select-proof A d x) (Ref select-proof A d y))))))
  (fn A (fn d (IndG Decision (Params A)
    (fn choice (Decision A) (Pi x A (Pi y A
       (Id A (Ref select-proof A choice x) (Ref select-proof A choice y)))))
    (Cases (Case Found (fn w (fn x (fn y (Refl w)))))
           (Case Excluded (fn no (fn x (fn y
             (Ref absurd (Id A (Ref absurd A (App no x)) (Ref absurd A (App no y))) (App no x)))))))
    (Indices) d)))))

(: DecidableId (Definition (Pi A (Sort 0) (Sort 0))
  (fn A (Pi x A (Pi y A (Decision (Id A x y)))))))

(: UIP (Definition (Pi A (Sort 0) (Sort 0))
  (fn A (Pi x A (Pi y A (Pi p (Id A x y) (Pi q (Id A x y) (Id (Id A x y) p q))))))))

(: decidable-uip (Definition
  (Pi A (Sort 0) (Pi decide (Ref DecidableId A) (Ref UIP A)))
  (fn A (fn decide (fn x (fn y (fn p (fn q
    (Ref hedberg A x
      (fn z (Ref select-proof (Id A x z) (App (App decide x) z))) y p q
      (Ref constant-proof (Id A x y) (App (App decide x) y) p q))))))))))

; K is derived using a supplied witness confined to this carrier.
(: local-k (Definition
  (Pi A (Sort 0) (Pi uip (Ref UIP A) (Pi x A
    (Pi P (Pi l (Id A x x) (Sort 0)) (Pi base (App P (Refl x))
       (Pi p (Id A x x) (App P p)))))))
  (fn A (fn uip (fn x (fn P (fn base (fn p
    (J (Id A x x) (Refl x)
      (fn l (Id A x x) (fn eq (Id (Id A x x) (Refl x) l) (App P l)))
      base p (App (App (App (App uip x) x) (Refl x)) p))))))))))
