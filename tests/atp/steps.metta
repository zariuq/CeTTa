; Laws of the step checks of lib_atp: unit ordered superposition and binary
; resolution.  Each law prints one (pass NAME) or (fail NAME); a law that
; yields nothing prints nothing, and the gate counts passes, so it fails too.

!(import! &self (library lib_atp))

(= (law $name $holds)
   (if $holds (println! (pass $name)) (println! (fail $name))))
(= (accept? $verdict) (== $verdict accept))
(= (reject? $verdict) (== $verdict reject))

; Precedence f > g > k > h > q > r > b > a; every weight 1.
(= (order) (kbo 1 1 () (f g k h q r b a)))
(= (f=g) ((pos (eq (f $x) (g $x)))))
(= (sup $target $direction $context $hole $child)
   (atp:check-superposition (order) (f=g) $target $direction $context $hole $child))

;; ---- superposition: accepted ----

!(law sup-rewrites-subterm
   (accept? (sup ((neg (q (f a)))) left-to-right (neg (q $h)) $h ((neg (q (g a)))))))
!(law sup-rewrites-outer-occurrence
   (accept? (sup ((neg (r (f (f a))))) left-to-right (neg (r $h)) $h ((neg (r (g (f a))))))))
!(law sup-rewrites-inner-occurrence
   (accept? (sup ((neg (r (f (f a))))) left-to-right (neg (r (f $h))) $h ((neg (r (f (g a))))))))
!(law sup-rewrites-one-of-two-equal-arguments
   (accept? (sup ((neg (q (f a) (f a)))) left-to-right (neg (q (f a) $h)) $h
                  ((neg (q (f a) (g a)))))))
!(law sup-unifies-with-target-variables
   (accept? (sup ((neg (q (f $y)))) left-to-right (neg (q $h)) $h ((neg (q (g $z)))))))
!(law sup-renames-premises-apart
   (accept? (atp:check-superposition (order) ((pos (eq (f $x) (g $x))))
               ((neg (q (f (h $x))))) left-to-right (neg (q $h)) $h ((neg (q (g (h $x))))))))
!(law sup-rewrites-larger-side-of-target-equation
   (accept? (sup ((neg (eq (f a) b))) left-to-right (neg (eq $h b)) $h ((neg (eq (g a) b))))))
!(law sup-uses-incomparable-equation-downwards
   (accept? (atp:check-superposition (order) ((pos (eq (k $x $y) (k $y $x))))
               ((neg (q (k b a)))) left-to-right (neg (q $h)) $h ((neg (q (k a b)))))))

;; ---- superposition: rejected ----

!(law sup-rejects-wrong-direction
   (reject? (sup ((neg (q (g a)))) right-to-left (neg (q $h)) $h ((neg (q (f a)))))))
!(law sup-rejects-unmatched-direction
   (reject? (sup ((neg (q (f a)))) right-to-left (neg (q $h)) $h ((neg (q (g a)))))))
!(law sup-uses-incomparable-equation-not-upwards
   (reject? (atp:check-superposition (order) ((pos (eq (k $x $y) (k $y $x))))
               ((neg (q (k a b)))) left-to-right (neg (q $h)) $h ((neg (q (k b a)))))))
!(law sup-rejects-position-without-side
   (reject? (sup ((neg (q (f a)))) left-to-right (neg (q (f $h))) $h ((neg (q (f (g a))))))))
!(law sup-rejects-hole-at-root
   (reject? (atp:check-superposition (order) ((pos (eq (q (f $x)) a))) ((neg (q (f a))))
               left-to-right (neg $h) $h ((neg a)))))
!(law sup-rejects-variable-position
   (reject? (sup ((neg (q $y))) left-to-right (neg (q $h)) $h ((neg (q (g $z)))))))
!(law sup-rejects-forged-child
   (reject? (sup ((neg (q (f a)))) left-to-right (neg (q $h)) $h ((neg (q (h a)))))))
!(law sup-rejects-child-with-free-variable
   (reject? (sup ((neg (q (f a)))) left-to-right (neg (q $h)) $h ((neg (q (g $z)))))))
!(law sup-rejects-two-holes
   (reject? (sup ((neg (q (f a) (f a)))) left-to-right (neg (q $h $h)) $h
                  ((neg (q (g a) (g a)))))))
!(law sup-rejects-no-hole
   (reject? (sup ((neg (q (f a)))) left-to-right (neg (q (f a))) $h ((neg (q (g a)))))))
!(law sup-rejects-context-instantiating-target
   (reject? (sup ((neg (q $y (f a)))) left-to-right (neg (q (f a) $h)) $h
                  ((neg (q (f a) (g a)))))))
!(law sup-rejects-smaller-side-of-target-equation
   (reject? (sup ((neg (eq (h (h b)) (f a)))) left-to-right (neg (eq (h (h b)) $h)) $h
                  ((neg (eq (h (h b)) (g a)))))))
!(law sup-rejects-non-unit-equation
   (reject? (atp:check-superposition (order) ((pos (eq (f $x) (g $x))) (pos p))
               ((neg (q (f a)))) left-to-right (neg (q $h)) $h ((neg (q (g a)))))))
!(law sup-rejects-non-unit-target
   (reject? (sup ((neg (q (f a))) (pos p)) left-to-right (neg (q $h)) $h ((neg (q (g a)))))))
!(law sup-rejects-negative-equation
   (reject? (atp:check-superposition (order) ((neg (eq (f $x) (g $x))))
               ((neg (q (f a)))) left-to-right (neg (q $h)) $h ((neg (q (g a)))))))
!(law sup-rejects-malformed-input
   (reject? (sup nonsense sideways (neg $h) $h ())))
!(law sup-rejects-invalid-ordering
   (reject? (atp:check-superposition (kbo 0 1 () ()) (f=g) ((neg (q (f a))))
               left-to-right (neg (q $h)) $h ((neg (q (g a)))))))

;; ---- resolution: accepted ----

!(law res-resolves-ground
   (accept? (atp:check-resolution ((pos p) (pos q)) ((neg p) (pos r)) (pos p) (neg p)
               ((pos q) (pos r)))))
!(law res-resolves-with-unifier
   (accept? (atp:check-resolution ((pos (p $x)) (pos (q $x))) ((neg (p a)))
               (pos (p $u)) (neg (p a)) ((pos (q a))))))
!(law res-resolves-with-two-sided-unifier
   (accept? (atp:check-resolution ((pos (p $x (f $y)))) ((neg (p (g $z) $w)) (pos (r $w $z)))
               (pos (p $x (f $y))) (neg (p (g $z) $w)) ((pos (r (f $y) $z))))))
!(law res-renames-premises-apart
   (accept? (atp:check-resolution ((pos (p $x)) (pos (q $x))) ((neg (p (f $x))) (pos (r $x)))
               (pos (p $x)) (neg (p (f $x))) ((pos (q (f $x))) (pos (r $x))))))
!(law res-accepts-child-in-any-order
   (accept? (atp:check-resolution ((pos p) (pos q)) ((neg p) (pos r)) (pos p) (neg p)
               ((pos r) (pos q)))))

;; ---- resolution: rejected ----

!(law res-rejects-same-sign
   (reject? (atp:check-resolution ((pos p)) ((pos p)) (pos p) (pos p) ())))
!(law res-rejects-different-atoms
   (reject? (atp:check-resolution ((pos (p a))) ((neg (p b))) (pos (p a)) (neg (p b)) ())))
!(law res-rejects-cyclic-unifier
   (reject? (atp:check-resolution ((pos (p $x $x))) ((neg (p $y (f $y))))
               (pos (p $x $x)) (neg (p $y (f $y))) ())))
!(law res-rejects-forged-child
   (reject? (atp:check-resolution ((pos (p $x)) (pos (q $x))) ((neg (p a)))
               (pos (p $x)) (neg (p a)) ((pos (q b))))))
!(law res-rejects-instance-of-child
   (reject? (atp:check-resolution ((pos (p $x)) (pos (q $y))) ((neg (p a)))
               (pos (p $x)) (neg (p a)) ((pos (q a))))))
!(law res-rejects-missing-literal
   (reject? (atp:check-resolution ((pos p) (pos q)) ((neg p) (pos r)) (pos p) (neg p)
               ((pos q)))))
!(law res-rejects-extra-literal
   (reject? (atp:check-resolution ((pos p) (pos q)) ((neg p) (pos r)) (pos p) (neg p)
               ((pos q) (pos r) (pos s)))))
!(law res-rejects-literal-not-in-clause
   (reject? (atp:check-resolution ((pos p) (pos q)) ((neg p) (pos r)) (pos s) (neg p)
               ((pos q) (pos r)))))
!(law res-rejects-malformed-input
   (reject? (atp:check-resolution nonsense ((neg p)) (pos p) (neg p) ())))
