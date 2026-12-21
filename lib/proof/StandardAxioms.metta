; The declarations of Lean's library that the kernel relies on, written as the
; statements of LiteralLaws.metta are. Their universe parameters are u and v, and
; the number in front says how many there are. QuotLevel is u through
; 4.37 and max 1 u for a block with declared permissions.

; The axioms, with what must be declared as the library declares it, since it gives
; them their meaning: the equality, the quotient, or an inductive type.
(= (axiom:statement $name)
   (case $name
     ((("propext")
       (Axiom 0 (quote (all a Prop (all b Prop (all h (Iff a b) ((at Eq (1)) Prop a b)))))
              (Equality (Inductive ("Iff")))))
      (("Classical" "choice")
       (Axiom 1 (quote (all A (Sort u) (all h ((at Nonempty (u)) A) A)))
              ((Inductive ("Nonempty")))))
      (("Quot" "sound")
       (Axiom 1 (quote (all A (Sort u) (all r (all x A (all y A Prop))
                         (all a A (all b A (all h (r a b)
                           ((at Eq (QuotLevel)) ((at Quot (u)) A r)
                             ((at Quot.mk (u)) A r a) ((at Quot.mk (u)) A r b))))))))
              (Quotient)))
      ($_ (empty)))))

; The inductive types, each alone in its block: the numbers of their parameters and
; indices, whether they are recursive, and their constructors.
(= (library:inductive $name)
   (case $name
     ((("Nat") (Inductive 0 0 true (("Nat" "zero") ("Nat" "succ"))))
      (("Iff") (Inductive 2 0 false (("Iff" "intro"))))
      (("Nonempty") (Inductive 1 0 false (("Nonempty" "intro")))))))

; The parts of the names in the statements.
(= (library:parts $name)
   (case $name
     ((Nat ("Nat")) (Nat.zero ("Nat" "zero")) (Nat.succ ("Nat" "succ")) (Nat.pred ("Nat" "pred"))
      (Nat.add ("Nat" "add")) (Nat.sub ("Nat" "sub")) (Nat.mul ("Nat" "mul")) (Nat.pow ("Nat" "pow"))
      (Nat.beq ("Nat" "beq")) (Nat.ble ("Nat" "ble")) (Nat.div ("Nat" "div")) (Nat.mod ("Nat" "mod"))
      (Nat.modCore ("Nat" "modCore")) (Nat.gcd ("Nat" "gcd")) (Nat.log2 ("Nat" "log2"))
      (Nat.bitwise ("Nat" "bitwise")) (Nat.land ("Nat" "land")) (Nat.lor ("Nat" "lor"))
      (Nat.xor ("Nat" "xor")) (Nat.shiftLeft ("Nat" "shiftLeft"))
      (Nat.shiftRight ("Nat" "shiftRight"))
      (Bool ("Bool")) (Bool.true ("Bool" "true")) (Bool.false ("Bool" "false"))
      (Eq ("Eq")) (Iff ("Iff")) (Nonempty ("Nonempty"))
      (Quot ("Quot")) (Quot.mk ("Quot" "mk")) (Quot.lift ("Quot" "lift"))
      (List ("List")) (UInt8 ("UInt8")) (UInt8.ofNat ("UInt8" "ofNat"))
      (Array ("Array")) (Array.mk ("Array" "mk")) (ByteArray ("ByteArray"))
      (Char ("Char")) (Char.ofNat ("Char" "ofNat")) (String ("String"))
      (String.ofList ("String" "ofList")) (List.nil ("List" "nil")) (List.cons ("List" "cons")))))

; The types, the constructors and the operations on numbers.
(= (library:statement $name)
   (case $name
     ((("Nat" "pred") (0 (quote (all n Nat Nat))))
      (("Nat" "add") (0 (quote (all m Nat (all n Nat Nat)))))
      (("Nat" "sub") (0 (quote (all m Nat (all n Nat Nat)))))
      (("Nat" "mul") (0 (quote (all m Nat (all n Nat Nat)))))
      (("Nat" "pow") (0 (quote (all m Nat (all n Nat Nat)))))
      (("Nat" "div") (0 (quote (all m Nat (all n Nat Nat)))))
      (("Nat" "mod") (0 (quote (all m Nat (all n Nat Nat)))))
      (("Nat" "modCore") (0 (quote (all m Nat (all n Nat Nat)))))
      (("Nat" "gcd") (0 (quote (all m Nat (all n Nat Nat)))))
      (("Nat" "shiftLeft") (0 (quote (all m Nat (all n Nat Nat)))))
      (("Nat" "shiftRight") (0 (quote (all m Nat (all n Nat Nat)))))
      (("Nat" "land") (0 (quote (all m Nat (all n Nat Nat)))))
      (("Nat" "lor") (0 (quote (all m Nat (all n Nat Nat)))))
      (("Nat" "xor") (0 (quote (all m Nat (all n Nat Nat)))))
      (("Nat" "log2") (0 (quote (all n Nat Nat))))
      (("Nat" "beq") (0 (quote (all m Nat (all n Nat Bool)))))
      (("Nat" "ble") (0 (quote (all m Nat (all n Nat Bool)))))
      (("Nat" "bitwise")
       (0 (quote (all f (all a Bool (all b Bool Bool)) (all m Nat (all n Nat Nat))))))
      (("Nat") (0 (quote (Sort 1))))
      (("Nat" "zero") (0 (quote Nat)))
      (("Nat" "succ") (0 (quote (all n Nat Nat))))
      (("Bool" "true") (0 (quote Bool)))
      (("Bool" "false") (0 (quote Bool)))
      (("Eq") (1 (quote (all A (Sort u) (all a A (all b A Prop))))))
      (("Eq" "refl") (1 (quote (all A (Sort u) (all a A ((at Eq (u)) A a a))))))
      (("Iff") (0 (quote (all a Prop (all b Prop Prop)))))
      (("Nonempty") (1 (quote (all A (Sort u) Prop))))
      (("Iff" "intro")
       (0 (quote (all a Prop (all b Prop (all f (all x a b) (all g (all y b a) (Iff a b))))))))
      (("Nonempty" "intro") (1 (quote (all A (Sort u) (all x A ((at Nonempty (u)) A))))))
      (("Quot") (1 (quote (all A (Sort u) (all r (all x A (all y A Prop)) (Sort QuotLevel))))))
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

; Lifted to the quotient, a function has its own value at a representative: the variables,
; both sides and their type.
(= (library:rule ("Quot" "lift"))
   (quote (Rule ((A (Sort u)) (r (all x A (all y A Prop))) (B (Sort v)) (f (all a A B))
                 (h (all a A (all b A (all e (r a b) ((at Eq (v)) B (f a) (f b)))))) (a A))
            ((at Quot.lift (u v)) A r B f h ((at Quot.mk (u)) A r a)) (f a) B)))

; A byte field contains pairs of lowercase hexadecimal characters
; after JSON unescaping. Its value is an ordered sequence of octets.
(= (library:nibble $n)
   (if (< $n 48) (empty)
       (if (< $n 58) (- $n 48)
           (if (< $n 97) (empty) (if (< $n 103) (- $n 87) (empty))))))

(= (library:octets $digits)
   (case $digits
     ((() ())
      ((cons $a (cons $b $more))
       (let* (($i (library:nibble $a)) ($j (library:nibble $b))
              ($bytes (library:octets $more)))
         (cons (+ (* $i 16) $j) $bytes))))))
