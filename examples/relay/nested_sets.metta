; The same predicate can be used as a parameter of another one.
; U contains every set of this model, and D contains its self-members.
!(import! &self relay_descriptions)
!(bind! &u (quote (Collect (fn p (Same p p)))))
!(bind! &d (quote (Collect (fn p (In p p)))))
!(bind! &only-u (let $u &u (quote (Collect (fn p (Same p $u))))))
!(compact:ask (Equal &only-u EmptySet) 5000)
!(compact:ask (Member &u &only-u) 5000)
!(compact:ask (Member &only-u &only-u) 5000)
!(compact:ask (Equal (Union &only-u) &u) 5000)
!(compact:ask (Member &d &d) 5000)

; For any a, let S(a) be the class of self-members that contain a.
; S(a) belongs to D just when a is a member of itself.
(= (loop-around $a) (quote (Collect (fn x (Both (In x x) (In $a x))))))
!(compact:ask (Member (loop-around &d) &d) 5000)
!(compact:ask (Member (loop-around EmptySet) &d) 5000)

; Self-membership of two requirements separately is not sufficient.
; A contains the empty set and every set containing the empty set.
; D belongs to itself but contains no empty set, so D is not in A.
!(bind! &a (quote (Collect (fn p (Either (Same p EmptySet) (In EmptySet p))))))
(= (containing $p $q) (quote (Collect (fn x (Both (In $p x) (In $q x))))))
!(compact:ask (Member &a &a) 5000)
!(compact:ask (Member &d &a) 5000)
!(let $c (containing &d &a) (compact:ask (Member $c $c) 5000))
!(let $c (containing &d &u) (compact:ask (Member $c $c) 5000))

; A receiver checks both formation and the comparison. Even though
; PairSet is unordered, exchanging the operands changes the question.
!(bind! &q (Member EmptySet &u))
!(bind! &article (compact:explain &q 5000))
!(compact:review &q &article 5000)
!(compact:review (Member &u EmptySet) &article 5000)
!(let (Comparison $op $v $proof) &article
   (compact:review &q (Comparison $op (not $v) $proof) 5000))
!(compact:review &q &article 0)

; This is not a negative answer to membership.
!(compact:ask (Member &u (quote (Collect (fn y (Implies (In y y) Falsehood))))) 5000)
