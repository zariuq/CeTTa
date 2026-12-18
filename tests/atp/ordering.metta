; Laws of the Knuth-Bendix ordering of lib_atp.  Each law prints one
; (pass NAME) or (fail NAME); a law that yields nothing prints nothing, and
; the gate counts passes, so it fails too.

!(import! &self (library lib_atp))

(= (law $name $holds)
   (if $holds (println! (pass $name)) (println! (fail $name))))

; Weight 1 everywhere; precedence f > g > b > a.
(= (order) (kbo 1 1 () (f g b a)))
; f is heavier than g, so weight can overrule precedence the other way.
(= (heavy-f) (kbo 1 1 ((f 3)) (g f a)))

!(law b-above-a (atp:greater (order) b a))
!(law a-not-above-b (not (atp:greater (order) a b)))
!(law constant-not-above-variable (not (atp:greater (order) a $x)))
!(law term-above-its-variable (atp:greater (order) (f $x) $x))
!(law variable-not-above-term (not (atp:greater (order) $x (f $x))))
!(law term-not-above-other-variable (not (atp:greater (order) (f $x) $y)))
!(law nothing-above-itself (not (atp:greater (order) (f $x b) (f $x b))))
!(law variables-not-compared (not (atp:greater (order) $x $y)))

; f(x,b) and g(x,x) weigh the same and f > g, but x occurs twice on the
; right: the variable condition refuses.
!(law variable-condition-refuses
   (not (atp:greater (order) (f $x b) (g $x $x))))
!(law variable-condition-allows
   (atp:greater (order) (f $x $x) (g $x b)))

; Weight first, then precedence, then arguments from the left.
!(law heavier-wins-over-precedence (atp:greater (order) (g (g a)) (f a)))
!(law lighter-loses (not (atp:greater (order) (f a) (g (g a)))))
!(law configured-weight-counts (atp:greater (heavy-f) (f a) (g (g a))))
!(law configured-weight-counts-back (not (atp:greater (heavy-f) (g (g a)) (f a))))
!(law arguments-decide (atp:greater (order) (f b a) (f a b)))
!(law arguments-decide-back (not (atp:greater (order) (f a b) (f b a))))
!(law deep-argument-decides (atp:greater (order) (f (g b) a) (f (g a) a)))
!(law deep-argument-decides-back (not (atp:greater (order) (f (g a) a) (f (g b) a))))
!(law variable-argument-not-above-constant (not (atp:greater (order) (f $x a) (f b a))))
!(law unranked-symbols-incomparable (not (atp:greater (order) (h a) (k a))))

; A comparison and its instance agree.
!(let ($s $t) ((f $x (g $y)) (g (f $y $x)))
   (law instance-keeps-greater
     (if (atp:greater (order) $s $t)
         (let ($x $y) ((h a) b) (atp:greater (order) $s $t))
         False)))
!(let ($s $t) ((f $x b) (g $x $x))
   (law instance-keeps-not-greater
     (if (atp:greater (order) $s $t)
         False
         (let $x (f b b) (not (atp:greater (order) $s $t))))))

; Configurations are checked; an invalid one compares nothing.
!(law valid-configuration (atp:ordering? (order)))
!(law zero-variable-weight-rejected (not (atp:ordering? (kbo 0 1 () (b a)))))
!(law light-symbol-rejected (not (atp:ordering? (kbo 2 2 ((a 1)) (b a)))))
!(law light-default-rejected (not (atp:ordering? (kbo 2 1 () (b a)))))
!(law word-weight-rejected (not (atp:ordering? (kbo 1 1 ((a heavy)) (b a)))))
!(law repeated-precedence-rejected (not (atp:ordering? (kbo 1 1 () (b a b)))))
!(law variable-in-precedence-rejected (not (atp:ordering? (kbo 1 1 () ($z a)))))
!(law shapeless-configuration-rejected (not (atp:ordering? (kbo 1 1))))
!(law invalid-configuration-compares-nothing (not (atp:greater (kbo 0 1 () (b a)) b a)))
