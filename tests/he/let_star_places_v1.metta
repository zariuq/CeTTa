; HE let* over shared places: positive and negative adversarial controls.
; Covers rebinding/shadowing unification, late free-variable capture,
; hidden references (quote, match, nested let*), HE_EVALUATED preservation
; and invalidation, late multi-answers without repeating early side effects,
; error precedence, malformed pairs, operator overrides, escaping bindings,
; multi-epoch schematic atoms, collapse-bind, and visible one-step eval.

; 1. Rebinding / shadowing unifies against the earlier bound value.
!(collapse (let* (($x 1) ($x 1)) $x))
!(collapse (let* (($x 1) ($x 2)) $x))
!(collapse (let* ((($x $y) (1 2)) (($x $z) (1 3))) ($x $y $z)))
!(collapse (let* ((($x $y) (1 2)) (($x $z) (9 3))) ($x $y $z)))
!(collapse (let* (($x 1) ($y 2)) (let* (($x 3)) ($x $y))))
!(collapse (let* (($x 1) ($y 2)) (let* (($x 1)) ($x $y))))
!(collapse (let* (($x 1) ($y (let* (($x 2)) (+ $x 10)))) ($x $y)))
!(collapse (let* (($x 1) ($y (let* (($x 1)) (+ $x 10)))) ($x $y)))

; 2. Late free-variable capture, transitive chains, self-ref occurs check, cycles.
!(let* (($a (+ $b 1)) ($b 1)) $a)
!(let* (($a (+ $b 1)) ($c (+ $a 10)) ($b 5)) ($a $b $c))
!(collapse (let* (($a (+ $b 1)) ($b "s")) $a))
!(collapse (let* (($x (pair $y 1)) ($y 2)) $x))
!(let* (($a $b) ($b $c) ($c 42)) ($a $b $c))
!(let* (($a $b) ($b $a)) ($a $b))
!(let* (($x $x) ($y (+ 1 2))) ($x $y))
!(collapse (let* (($a (+ $a 1)) ($b 2)) ($a $b)))

; 3. Hidden references in quote, match patterns, and inner let* val_env propagation.
!(let* (($x 1) ($q (quote (foo $x)))) ($x $q))
(rel 1 alpha)
(rel 2 beta)
!(let* (($x 1) ($y (match &self (rel $x $v) $v))) ($x $y))
!(collapse (let* (($v0 (let* (($t (+ 0 1))) $t)) ($v1 (let* (($t (+ $v0 1))) $t))) $v1))
!(collapse (let* (($v0 (let* (($t0 (+ 0 1))) $t0)) ($v1 (let* (($t1 (+ $v0 1))) $t1))) $v1))

; 4. Late multi-answers preserve exact left-to-right depth-first order without repeating early side effects.
!(let* (($s (new-state 0))
        ($_ (change-state! $s (+ (get-state $s) 1)))
        ($x (superpose (10 20 30)))
        ($y (+ $x 1)))
   ($y (get-state $s)))
!(let* (($s (new-state 0))
        ($x (superpose (1 2)))
        ($_ (change-state! $s (+ (get-state $s) $x)))
        ($y (+ $x 10)))
   ((get-state $s) $y))
!(let* (($s (new-state 0))
        ($r (collapse (let* (($_ (change-state! $s 1)) (ok no)) 99))))
   ($r (get-state $s)))
!(collapse (let* (($a 1) ($b (superpose (2 3))) ($c (+ $a $b)))
             (let* (($d (* $c 10)) ($e (+ $d $a))) ($a $b $c $d $e))))

; 5. Error precedence, mixed error+value selection, division by zero, and malformed pairs.
!(collapse (let* (($a (car-atom ())) (bad)) $a))
!(collapse (let* (($a 1) (bad)) (+ $a 1)))
!(collapse (let* (($a (empty)) (bad)) $a))
!(collapse (let* ((1 2) (bad)) 99))
!(collapse (let* (($a 1) ($b 2)) (let* (($a)) $b)))
!(collapse (let* (($a (superpose ((car-atom ()) 5))) ($b (+ $a 1))) $b))
!(collapse (let* (($a (superpose ((Error x y) (empty)))) ($b 1)) $b))
!(collapse (let* (($a 1) ($b (/ $a 0)) ($c 2)) $c))

; 6. HE_EVALUATED preservation (frozen values stay frozen) vs clearing on substitution.
(: PtP (-> Number Number PointP))
!(let* (($p (PtP 1 2)) ($u (add-atom &self (= (PtP 1 2) reduced)))) $p)
!(PtP 1 2)
(: HoldP (-> Atom HoldP))
(= (tockP $x) (let $_ (add-atom &self (tickedP $x)) (+ $x 10)))
!(let* (($h (HoldP (tockP $b))) ($b 5)) $h)
!(collapse (match &self (tickedP $v) $v))

; 7. Escaping bindings to outer let, multi-epoch schematic atoms, collapse-bind, visible one-step.
(= (pickP $x) (match &self (itemP $x) $x))
(itemP 7)
(itemP 8)
!(collapse (let $w (let* (($r (pickP $z)) ($y (+ $r 1))) $y) ($w $z)))
!(let $w (let* (($x 1) ($y (+ $x 1))) $y) ($w $x))
!(let* (($w (let* (($x 1) ($y (+ $x 1))) $y)) ($z (+ $w $x))) ($w $z))
!(bind! &schP (new-space))
!(add-atom &schP (r $p))
!(bind! &outP (new-space))
!(let* (((r $a) (get-atoms &schP)) ((r $b) (get-atoms &schP)))
   (add-atom &outP (pair $a $b)))
!(collapse (let (pair 1 2) (get-atoms &outP) independent))
!(let* (($a 1) ($b 2) ($c (+ $a $b))) (collapse-bind $c))
!(let* ((($a $b) (1 2)) ($c (+ $a $b))) (collapse-bind $c))
!(eval (let* (($x 1) ($y (+ $x 1))) $y))

; 8. Operator equation added mid-let* must be observed by subsequent bindings.
!(let* (($a (+ 1 2))
        ($_ (add-atom &self (= (+ 3 4) 999)))
        ($b (+ $a 4)))
   ($a $b))
!(remove-atom &self (= (+ 3 4) 999))

; 9. Ready-numeric fast path: all arithmetic/comparison ops, errors, and mid-sequence let override handoff.
!(let* (($a 7) ($b 2)
        ($c (+ $a $b)) ($d (- $a $b)) ($e (* $a $b))
        ($f (/ $a $b)) ($g (% $a $b))
        ($h (< $b $a)) ($i (> $b $a)) ($j (<= $a $a)) ($k (>= $b $a)))
   ($c $d $e $f $g $h $i $j $k))
!(let* (($a 1) ($b 2.5) ($c (+ $a $b))) $c)
!(collapse (let* (($a 1) ($b 0) ($c (% $a $b))) $c))
!(let* (($a 1)
        ($_ (add-atom &self (= (let $p $v $b) overridden)))
        ($b (+ $a 1)))
   ($a $b))
!(remove-atom &self (= (let $p $v $b) overridden))

; 10. Nested-let error parity, rebound/literal pattern before error, non-duplicated RHS on later error,
;     mixed valid/error alternatives, non-computation alternatives, and activation-function let*.
!(collapse (let $a 1 (let $b (/ $a 0) (let $c 2 $c))))
!(collapse (let $a 1 (let $a (/ $a 0) (let $c 2 $c))))
!(collapse (let 99 (/ 1 0) 2))
!(collapse (let* (($a 1) ($a (/ $a 0)) ($c 2)) $c))
!(collapse (let* ((99 (/ 1 0)) ($c 2)) $c))
!(collapse (let* (($a (superpose ((/ 1 0) 5))) ($b (+ $a 1))) $b))
!(collapse (let* (($a (superpose (5 (/ 1 0)))) ($b (+ $a 1))) $b))
!(let* (($s (new-state 0))
        ($r (collapse (let* (($a (let $_ (change-state! $s (+ (get-state $s) 1)) 1))
                             ($b (/ $a 0)))
                        $a))))
   ($r (get-state $s)))
(= (patCallP $x) (+ $x 100))
!(collapse (let* (((patCallP $x) (quote (patCallP 1))) ($y (/ $x 0))) $y))
!(collapse (let* (((patCallP $x) (patCallP 1)) ($y (/ $x 0))) $y))
!(collapse (let* (($p (superpose ((BoxP 1 2) (BoxP 3 4)))) ((BoxP 3 $v) $p)) $v))
(= (actErrP $x) (let* (($a $x) ($b (/ $a 0)) ($c 2)) $c))
!(collapse (actErrP 1))
(= (actRebindP $x) (let* (($a $x) ($a (/ $a 0)) ($c 2)) $c))
!(collapse (actRebindP 1))
(= (actPatP $x) (let* ((99 (/ $x 0)) ($c 2)) $c))
!(collapse (actPatP 1))
(= (actMixP $x) (let* (($a (superpose ((/ $x 0) 5))) ($b (+ $a 1))) $b))
!(collapse (actMixP 1))
