; Equality operations built with J.
(: cong
  (Definition
    (Pi A (Sort 0) (Pi B (Sort 0) (Pi f (Pi arg A B) (Pi x A (Pi y A (Pi p (Id A x y)
      (Id B (App f x) (App f y))))))))
    (fn A (fn B (fn f (fn x (fn y (fn p
      (J A x (fn z A (fn h (Id A x z) (Id B (App f x) (App f z)))) (Refl (App f x)) y p)))))))))

(: sym
  (Definition
    (Pi A (Sort 0) (Pi x A (Pi y A (Pi p (Id A x y) (Id A y x)))))
    (fn A (fn x (fn y (fn p (J A x (fn z A (fn h (Id A x z) (Id A z x))) (Refl x) y p)))))))

(: trans
  (Definition
    (Pi A (Sort 0) (Pi x A (Pi y A (Pi z A (Pi p (Id A x y) (Pi q (Id A y z) (Id A x z)))))))
    (fn A (fn x (fn y (fn z (fn p (fn q
      (J A y (fn w A (fn h (Id A y w) (Id A x w))) p z q)))))))))

; Change both arguments while keeping the function fixed. No
; equality of functions is needed to compare the two applications.
(: cong2 (Definition
   (Pi A (Sort 0) (Pi B (Sort 0) (Pi C (Sort 0)
     (Pi f (Pi a A (Pi b B C))
       (Pi x A (Pi u A (Pi y B (Pi v B
         (Pi p (Id A x u) (Pi q (Id B y v)
           (Id C (App (App f x) y) (App (App f u) v))))))))))))
   (fn A (fn B (fn C (fn f (fn x (fn u (fn y (fn v (fn p (fn q
      (Ref trans C (App (App f x) y) (App (App f u) y) (App (App f u) v)
        (Ref cong A C (fn a (App (App f a) y)) x u p)
        (Ref cong B C (App f u) y v q))))))))))))))
