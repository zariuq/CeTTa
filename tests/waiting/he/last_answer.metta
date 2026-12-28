; What HE has still to evaluate of the last answer is evaluated for the caller, who may use
; the same names: it neither sees what they stand for there, nor says what they stand for here.
!(import! &self waiting)
!(bind! &q (new-space))
!(add-atom &q (a 1))

!(println! (nothing-there (collapse (case (let $r (r 1) (else (transform &q (take (c $y)) (then $r $y)) (no $r))) (($r (case-of $r)))))))
!(println! (then-that (collapse (case (let $r (transform &q (a $x) (z $x)) (else (transform &q (take (c $y)) (then $r $y)) (no $r))) (($r (case-of $r)))))))
!(println! (as-it-is (collapse (case (choose (transform &q (a $x) (z $x))) (($r (case-of $r)))))))
!(println! (in-a-name (collapse (let $r (choose (transform &q (a $x) (z $x))) (no $r)))))
!(println! (within (collapse (let $r (transform &q (a $x) (let $z (else (transform &q (take (c $y)) 1) (z 2)) (z $x $z))) (no $r)))))
!(let $rules (collapse (transform (waiting &q) (take $x) gone)) (println! (left $rules)))
