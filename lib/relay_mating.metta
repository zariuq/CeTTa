!(import! &self relay_identity)
!(import! &self relay_empty)

; The argument type may itself be a function space. Opposite observations
; under one predicate rule out an equality of their arguments by transport.
(: mate (Definition
  (Pi A (Sort 0) (Pi P (Pi z A (Sort 0)) (Pi x A (Pi y A
    (Pi yes (App P x) (Pi no (Pi witness (App P y) Void)
      (Pi eq (Id A x y) Void)))))))
  (fn A (fn P (fn x (fn y (fn yes (fn no (fn eq
    (App no (J A x (fn z A (fn q (Id A x z) (App P z))) yes y eq)))))))))))

; Confront s=t with u≠v. Pick a and b from s,t independently. Each
; resulting clause excludes the simultaneous equations a=u and b=v.
; The bridge is a proof of a=b under the positive equation.
(: confront (Definition
  (Pi A (Sort 0) (Pi s A (Pi t A (Pi u A (Pi v A (Pi a A (Pi b A
    (Pi bridge (Pi e (Id A s t) (Id A a b))
      (Pi eq (Id A s t) (Pi neq (Pi q (Id A u v) Void)
        (Pi l (Id A a u) (Pi r (Id A b v) Void))))))))))))
  (fn A (fn s (fn t (fn u (fn v (fn a (fn b (fn bridge
    (fn eq (fn neq (fn l (fn r
      (App neq
        (Ref trans A u b v
          (Ref trans A u a b (Ref sym A a u l) (App bridge eq)) r))))))))))))))))

(= (mating:four $A $s $t $u $v)
   (let* (($ss (quote (Ref confront $A $s $t $u $v $s $s (fn e (Refl $s)))))
          ($st (quote (Ref confront $A $s $t $u $v $s $t (fn e e))))
          ($ts (quote (Ref confront $A $s $t $u $v $t $s (fn e (Ref sym $A $s $t e)))))
          ($tt (quote (Ref confront $A $s $t $u $v $t $t (fn e (Refl $t))))))
     (quote ($ss $st $ts $tt))))
