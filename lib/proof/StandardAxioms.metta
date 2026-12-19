; The declarations of Lean's library that the kernel relies on, written as the
; statements of LiteralLaws.metta are. Their universe parameters are u and v, and
; the number in front says how many there are.

; The axioms, with the only constructor of each family that gives them their
; meaning.
(= (axiom:statement $name)
   (case $name
     ((("propext")
       (Axiom 0 (quote (all a Prop (all b Prop (all h (Iff a b) ((at Eq (1)) Prop a b)))))
              (("Eq" "refl") ("Iff" "intro"))))
      (("Classical" "choice")
       (Axiom 1 (quote (all A (Sort u) (all h ((at Nonempty (u)) A) A))) (("Nonempty" "intro"))))
      (("Quot" "sound")
       (Axiom 1 (quote (all A (Sort u) (all r (all x A (all y A Prop))
                         (all a A (all b A (all h (r a b)
                           ((at Eq (u)) ((at Quot (u)) A r)
                             ((at Quot.mk (u)) A r a) ((at Quot.mk (u)) A r b))))))))
              (("Eq" "refl"))))
      ($_ (empty)))))

; The types and constructors.
(= (library:statement $name)
   (case $name
     ((("Nat") (0 (quote (Sort 1))))
      (("Nat" "zero") (0 (quote Nat)))
      (("Nat" "succ") (0 (quote (all n Nat Nat))))
      (("Eq") (1 (quote (all A (Sort u) (all a A (all b A Prop))))))
      (("Eq" "refl") (1 (quote (all A (Sort u) (all a A ((at Eq (u)) A a a))))))
      (("Iff" "intro")
       (0 (quote (all a Prop (all b Prop (all f (all x a b) (all g (all y b a) (Iff a b))))))))
      (("Nonempty" "intro") (1 (quote (all A (Sort u) (all x A ((at Nonempty (u)) A))))))
      (("Quot") (1 (quote (all A (Sort u) (all r (all x A (all y A Prop)) (Sort u))))))
      (("Quot" "mk")
       (1 (quote (all A (Sort u) (all r (all x A (all y A Prop))
                   (all a A ((at Quot (u)) A r)))))))
      (("Quot" "lift")
       (2 (quote (all A (Sort u) (all r (all x A (all y A Prop))
                   (all B (Sort v) (all f (all a A B)
                     (all h (all a A (all b A (all e (r a b) ((at Eq (v)) B (f a) (f b)))))
                       (all q ((at Quot (u)) A r) B)))))))))
      (("Quot" "ind")
       (1 (quote (all A (Sort u) (all r (all x A (all y A Prop))
                   (all p (all q ((at Quot (u)) A r) Prop)
                     (all h (all a A (p ((at Quot.mk (u)) A r a)))
                       (all q ((at Quot (u)) A r) (p q))))))))))))

; Lifted to the quotient, a function has its own value at a representative.
(= (library:right-side ("Quot" "lift"))
   (quote (fun A (Sort u) (fun r (all x A (all y A Prop))
            (fun B (Sort v) (fun f (all a A B)
              (fun h (all a A (all b A (all e (r a b) ((at Eq (v)) B (f a) (f b)))))
                (fun a A (f a)))))))))
