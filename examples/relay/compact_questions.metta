!(import! &self relay_synthesis)
!(import! &self relay_compact)

; Being able to mention a term does not license a membership law.
!(theory:check Compact (quote (denotes (Collect (fn x (Both (In x (Union (PairSet EmptySet (Collect (fn y (Same y y))))))
                            (Either (In EmptySet x) (Same x (Collect (fn u (In u u)))))))))) 5000)
!(theory:check Compact (quote (denotes (Collect (fn y (Implies (In y y) Falsehood))))) 5000)
!(theory:check Compact (quote (positive (TestAt (fn x (Same x (Collect (fn y (Implies (In y y) Falsehood)))))))) 1500)
!(theory:check Compact (quote (proves (Reflexive (Collect (fn y (Implies (In y y) Falsehood)))) (Same (Collect (fn y (Implies (In y y) Falsehood))) (Collect (fn y (Implies (In y y) Falsehood)))))) 1500)
!(theory:check Compact (quote (denotes (Collect (fn x (Same x (Collect (fn y (Same x y)))))))) 1500)
!(theory:check Compact (quote (denotes (Collect (fn x (Same x (Collect (fn y (Same y y)))))))) 1500)

; One observation can pass two separate tests without supplying a
; witness to their conjunction. The next level refutes the claim.
!(bind! &a (set:interpret (Picture 0 ((0))) compact))
!(bind! &b (set:interpret (Picture 0 ((1) ())) compact))
!(bind! &f (set:comprehend (Both (Is &a) (Is &b))))
!(set:screen-class (set:observe &a 1) &f)
!(set:screen-class (set:observe &a 2) &f)
!(set:ask (Member &a &f))
!(set:screen-class (set:observe &a 3) (set:comprehend (Either Self (Is &b))))
!(set:ask (Member &a (set:comprehend (Either Self (Is &b)))))
!(bind! &trial (set:investigate-class &a &f))
!(take &trial 2)
!(take &trial 2)
!(bind! &open (set:investigate-class &a (set:comprehend Self)))
!(take &open 4)
