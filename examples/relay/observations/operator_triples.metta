; Arithmetic written with ordinary operators. Interpret the goal
; for search, then check the result against the original expression.
!(include "retained_score.metta")
!(bind! &book (plan:book &self ()))
!(include "natural_operators.metta")

(: pairs (-> Nat Nat))
(= (pairs $w) (* $w $w))
(: starts (-> Nat Nat Nat))
(= (starts $side $width) (* $side (pairs $width)))
(: triples (-> Nat Nat Nat))
(= (triples $l $r) (+ (starts $l (+ $l $r)) (starts $r (+ $l $r))))

!(bind! &goal (quote (theorem count-triples (a b : Nat) (== (triples a b) (* (+ a b) (* (+ a b) (+ a b)))) (using times-over-plus))))
!(bind! &question (plan:interpret &self &goal))
!(bind! &answer (plan:proof &book &question 12000000))
!(bind! &law (plan:law &self &goal &answer))
(= (check-now) (let (Has $p $t) &law (Proof (car-atom (type:check $p $t)) $t)))

!(bind! &desk (world:recorded (quote ((Active)))))
!(bind! &pass (world:grant &desk (quote (Rule (read (Active)) (,)))))
!(bind! &ticket (propose &pass))
!(bind! &ready (live:prepare &measure &goal &answer &pass &ticket))

!(triples 1 1)
!(check-now)
!(live:ask &ready (Query Results 2))
!(live:ask &ready (Query Work 2))

; Only the helper changes. Both end cuts still give eight.
!(remove-atom &self (= (starts $side $width) (* $side (pairs $width))))
!(add-atom &self (= (starts $side $width) (* $side (pairs $side))))
!(triples 1 1)
!(check-now)
!(live:ask &ready (Query Results 2))
!(world:revoke &desk &pass)
!(live:ask &ready (Query Results 2))
