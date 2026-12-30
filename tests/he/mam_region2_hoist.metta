; Shared MAM Region 2 context-strengthening hoist tests (HE).
; Positive controls + separating negative controls.

(= (fib $n)
   (if (<= $n 1)
       $n
       (+ (fib (- $n 1)) (fib (- $n 2)))))

(= (fib-ls $n)
   (if (<= $n 1)
       $n
       (let* (($a (fib-ls (- $n 1)))
              ($b (fib-ls (- $n 2))))
         (+ $a $b))))

(= (act-hoist $n)
   (let* (($x (superpose (10 20 30)))
          ($y (fib $n)))
     (+ $x $y)))

(= (mk-pair $k) (pair $k (fib $k)))

; P1: Materialized let*, closed pure recursive call
!(collapse (let* (($x (superpose (1 2 3 4))) ($y (fib 12))) ($x $y)))

; P2: Activation let* with ground outer parameter
!(collapse (act-hoist 12))

; P3: Nested let* inside nondeterministic let* (distinct slots, no aliasing)
!(collapse (let* (($n (superpose (7 8)))
                  ($r (let* (($x (superpose (1 2)))
                             ($y (fib $n)))
                        ($n $x $y))))
             $r))

; P4: Multiple hoisted bindings + dependent binding in same let*
!(collapse (let* (($x (superpose (1 2)))
                  ($a (fib 9))
                  ($b (+ $x $a))
                  ($c (fib 10)))
             ($x $a $b $c)))

; P5: Identity let* (body is last hoisted binder)
!(collapse (let* (($x (superpose (1 2 3))) ($y (fib 10))) $y))

; P6: Outer-bound destination variable
!(collapse (let $y 99 (let* (($x (superpose (1 2))) ($y (fib 10))) ($x $y))))
!(collapse (let $y 55 (let* (($x (superpose (1 2))) ($y (fib 10))) ($x $y))))

; P7: Compound pattern referencing earlier binder $x
!(collapse (let* (($x (superpose (5 6 7))) ((pair $x $v) (mk-pair 6))) ($x $v)))

; P8: Recursive fib itself written with let* (LIFO zero-choice elision)
!(collapse (let* (($x (superpose (1 2 3))) ($y (fib-ls 14))) ($x $y)))

; P9: Side effects in body still run on every branch while pure binding stays hoisted
!(bind! &body-ctr (new-state 0))
!(let* (($r (collapse (let* (($x (superpose (1 2 3 4)))
                             ($y (fib 10))
                             ($_ (change-state! &body-ctr (+ (get-state &body-ctr) 1))))
                        ($x $y)))))
   ($r (get-state &body-ctr)))

; P10: Compound ground expression returned by hoisted pure call across many branches (GC root stress)
(= (mk-tree $n) (if (<= $n 0) leaf (node $n (mk-tree (- $n 1)))))
!(collapse (let* (($x (superpose (1 2 3 4 5 6 7 8 9 10)))
                  ($t (mk-tree 30)))
             ($x (car-atom $t))))

; N1: Empty producer must never execute hoisted binding
!(collapse (let* (($x (superpose ())) ($y (/ 1 0))) ($x $y)))

; N2: Transitive state mutation must never be hoisted
!(bind! &ctr (new-state 0))
(= (tick) (let* (($v (+ (get-state &ctr) 1)) ($_ (change-state! &ctr $v))) $v))
!(collapse (let* (($x (superpose (a b c))) ($t (tick))) ($x $t)))

; N3: Mid-branch equation mutation invalidates hoist cache via program epoch
(= (mutf 1) 10)
!(collapse (let* (($x (superpose (1 2)))
                  ($v (mutf 1))
                  ($_ (if (== $x 1) (add-atom &self (= (mutf 1) 20)) ())))
             ($x $v)))
!(remove-atom &self (= (mutf 1) 20))

; N4: Nondeterministic pure binding preserves exact multiplicity
(= (nd) alpha)
(= (nd) beta)
!(collapse (let* (($x (superpose (1 2 3))) ($v (nd))) ($x $v)))

; N5: Binder-dependent expression must not be hoisted
!(collapse (let* (($x (superpose (5 6 7))) ($y (fib $x))) ($x $y)))

; N6: Fresh unbound logic variable returned by pure function must not alias
(= (mk-fresh) (box $u $u))
!(collapse (let* (($x (superpose (1 2))) ($b (mk-fresh)) ((box $x $z) $b)) ($x $z)))

; N7: Unbound outer logic variable unified by earlier binding must not be cached
(rel-h 10)
(rel-h 20)
(= (pick-h $k) (match &self (rel-h $k) $k))
!(collapse (let* (($dummy (pick-h $k)) ($y (+ $k 1))) ($k $y)))

; N8: HE error return in hoisted binding preserves exact eager error answers
!(collapse (let* (($x (superpose (1 2))) ($y (/ 1 0))) ($x $y)))

; P11: Pure inert ground tuple in outer let remains hoist-admissible
(= (snd-h (pair $a $b)) $b)
!(collapse (let $p (pair 1 10)
             (let* (($x (superpose (1 2 3))) ($y (fib (snd-h $p)))) ($x $y))))

; N9: Atom-typed thunk hiding a space match across data-only mutation in loop must not hoist
!(bind! &kb9 (new-space))
!(add-atom &kb9 (flag 1))
(= (read-kb9) (match &kb9 (flag 1) 10))
(: hold9 (-> Atom Atom))
(= (hold9 $a) $a)
!(collapse (let $e (hold9 (read-kb9))
             (let* (($x (superpose (1 2)))
                    ($y (+ $e 1)))
               (let $_ (if (== $x 1) (remove-atom &kb9 (flag 1)) ())
                 (pair $x $y)))))

; N10: cons-atom-constructed thunk hiding a space match across data-only mutation in loop must not hoist
!(bind! &kb10 (new-space))
!(add-atom &kb10 (flag 1))
(= (read-kb10) (match &kb10 (flag 1) 10))
(= (mk-call10) (cons-atom read-kb10 ()))
!(collapse (let $e (mk-call10)
             (let* (($x (superpose (1 2)))
                    ($y (+ $e 1)))
               (let $_ (if (== $x 1) (remove-atom &kb10 (flag 1)) ())
                 (pair $x $y)))))

; N11: Outer quoted call passed through inert wrapper must preserve exact evaluation
!(bind! &c11 (new-state 0))
(= (cur11) (get-state &c11))
!(collapse (let $q (quote (cur11))
             (let* (($x (superpose (1 2 3)))
                    ($v (tag $q))
                    ($_ (change-state! &c11 $x)))
               ($x $v))))

; N12: Mid-loop type declaration changing argument evaluation mode must invalidate hoist
(: seen12 (-> Atom Atom))
(= (h12 $x) (seen12 $x))
!(collapse (let* (($x (superpose (1 2 3)))
                  ($v (h12 (+ 1 2)))
                  ($_ (if (== $x 1) (add-atom &self (: h12 (-> Atom Atom))) ())))
             ($x $v)))
!(remove-atom &self (: h12 (-> Atom Atom)))

; N13: State read nested inside data constructor must not be hoisted
!(bind! &c13 (new-state 0))
(= (cur13) (get-state &c13))
(= (wrap13) (box (cur13)))
(= (open13 (box $v)) $v)
!(collapse (let* (($x (superpose (1 2 3)))
                  ($v (open13 (wrap13)))
                  ($_ (change-state! &c13 $x)))
             ($x $v)))

; N14: Atom-typed call returning unevaluated stateful call must not hoist across state mutation
!(bind! &c14 (new-state 0))
(= (cur14) (get-state &c14))
(: keep14 (-> Atom Atom))
(= (keep14 $x) (kept $x))
!(collapse (let* (($x (superpose (1 2 3)))
                  ($v (keep14 (cur14)))
                  ($_ (change-state! &c14 $x)))
             ($x $v)))

; N15: Dynamic function name bound in outer variable must not be hoisted
!(bind! &c15 (new-state 0))
(= (cur15) (get-state &c15))
!(collapse (let $g cur15
             (let* (($x (superpose (1 2 3)))
                    ($v ($g))
                    ($_ (change-state! &c15 $x)))
               ($x $v))))

; N16: Mid-loop remove+add toggling equation back and forth must observe every flip
(= (g16) 1)
(= (flip16 $x)
   (if (== $x 1)
       (let $_ (remove-atom &self (= (g16) 1)) (add-atom &self (= (g16) 9)))
       (let $_ (remove-atom &self (= (g16) 9)) (add-atom &self (= (g16) 1)))))
!(collapse (let* (($x (superpose (1 2 1 2)))
                  ($v (g16))
                  ($_ (flip16 $x)))
             ($x $v)))

; N17: Deeply nested transitive state write must execute on every branch
!(bind! &c17 (new-state 0))
(= (cur17) (get-state &c17))
(= (bump17) (let $_ (change-state! &c17 (+ 1 (get-state &c17))) done))
(= (a17-1) (bump17))
(= (a17-2) (a17-1))
(= (a17-3) (seq (a17-2)))
!(collapse (let* (($x (superpose (a b c))) ($v (a17-3))) ($x $v)))
!(cur17)

; N18: Atom-typed thunk holding space match evaluated inside constructor across space removal
!(bind! &kb18 (new-space))
!(add-atom &kb18 (flag 1))
!(add-atom &kb18 (flag 2))
(= (flags18) (collapse (match &kb18 (flag $f) $f)))
(: hold18 (-> Atom Atom))
(= (hold18 $x) $x)
!(collapse (let $t (hold18 (flags18))
             (let* (($x (superpose (1 2)))
                    ($v (pair $t))
                    ($_ (remove-atom &kb18 (flag $x))))
               ($x $v))))
