; Unified lexical place closures over CettaMamPlaceEnv:
; separating controls, adversarial escape/GC/OEM/unification cases, and
; deep curried lambdas.

; 1. Binder reuse & parameter shadowing (clause-wide non-param let vars vs local params).
!(let* (($f (|-> ($v) (let (Local $_n $p) $v (By $p))))
        ($v 1)
        ($p 2))
   ($f (Local 99 2)))
!(let* (($f (|-> ($v) (let (Local $_n $p) $v (By $p))))
        ($v 1)
        ($p 2))
   (collapse ($f (Local 99 3))))
!(let* (($f (|-> ((Local $_n $p)) (By $p)))
        ($p 2))
   ($f (Local 99 7)))
!(let* (($x 10)
        ($f (|-> ($x) (|-> ($y) (+ $x $y)))))
   (($f 100) 23))
!(let $f (|-> ($x) (|-> ($x) (+ $x 1)))
   (($f 10) 20))

; 2. Canonical observed identity, drop-x, drop-mid, capture order, and unification.
(= (lp-mk $x) (|-> ($y) (+ $x $y)))
(= (lp-drop $x) (|-> ($y) (+ $y 1)))
(= (lp-drop-mid $a $b $c) (|-> ($d) (+ $a (+ $c $d))))
(= (lp-order $x $y) (|-> ($z) (+ $y (+ $x $z))))
(= (lp-mk2) (|-> ($a $b) (+ $a $b)))
(= (lp-mk3 $k) (|-> ($a $b) (+ $k (+ $a $b))))
(= (lp-curry2 $k) (|-> ($x) (|-> ($y) (+ $k (+ $x $y)))))

!(== (lp-mk 5) (lp-mk 5))
!(== (lp-mk 5) (lp-mk 6))
!(== (lp-drop 5) (lp-drop 6))
!(== (lp-drop-mid 1 99 3) (lp-drop-mid 1 88 3))
!(== (lp-drop-mid 1 99 3) (lp-drop-mid 2 99 3))
!(== (lp-order 1 2) (lp-order 1 2))
!(== (lp-order 1 2) (lp-order 2 1))
!(let $r (= ((lp-mk2) $x) ((lp-mk2) 7)) (Pair $r $x))
!(let $r (= ((lp-mk3 10) $x) ((lp-mk3 10) 7)) (Pair $r $x))
!(let $f ((lp-curry2 1) 2)
  (let $g ((lp-curry2 1) 2)
   (let $h ((lp-curry2 1) 3)
    (Triple (== $f $g) (== $f $h) (== (Pair $f $g) (Pair $g $f))))))
!(let $f ((lp-curry2 1) 2)
  (let $g ((lp-curry2 1) 2)
   (let $p1 (Pair $f 9)
    (let $p2 (Pair $g 9)
     (= $p1 $p2)))))

; 3. Closed and capturing nullary lambdas (depth 0, nested, over-applied).
(= (lp-n0) (|-> () 42))
(= (lp-ncap $k) (|-> () (+ $k 1)))
(= (lp-ncap2 $k) (|-> ($m) (|-> () (+ $k $m))))
(= (lp-nret $k) (|-> () (|-> ($x) (+ $k $x))))
!((lp-n0))
!((lp-ncap 41))
!(((lp-ncap2 40) 2))
; Only the result of the nullary call takes an argument.
!(let (Error $reason $_) (catch (((lp-nret 10) 32))) over-applied)
!(((lp-nret 10)) 32)

; 4. ValueOccurrences: values passed to lambdas are never re-evaluated.
!(collapse ((|-> ($xs) (superpose $xs)) (quote ((+ 1 1) 3))))
!((|-> ($op $a $b) ($op $a $b)) + 20 22)
!((|-> ($c $a $b) ($c $a $b)) Pair 1 2)

; 5. Cross-machine collapse, nested place-closure capture, space/state escape, and OEM handoff.
!(let $f ((lp-curry2 10) 20)
  (let $cs (collapse (let $g ((lp-curry2 100) 200) (Pair ($f 3) ($g 4))))
   (Pair ($f 5) $cs)))
!(let $fs (collapse ((lp-curry2 10) (superpose (1 2 3))))
  (map-atom $fs $f ($f 100)))
(= (lp-outer $a)
   (|-> ($b)
     (let $inner (|-> ($c) (+ $a (+ $b $c)))
       (|-> ($d) (+ ($inner $d) 1000)))))
!(let $g ((lp-outer 1) 2)
  (Pair ($g 3) (collapse ($g (superpose (10 20))))))
!(bind! &lp-sp (new-space))
!(bind! &lp-st (new-state empty))
!(let $f ((lp-curry2 10) 20)
  (progn
    (add-atom &lp-sp (stored $f))
    (change-state! &lp-st $f)
    (let $f1 (match &lp-sp (stored $x) $x)
      (let $f2 (get-state &lp-st)
        (Triple ($f1 3) ($f2 4) (== $f1 $f2))))))
(= (lp-apply1 $l $a) ($l $a))
!(lp-apply1 (lp-apply1 (|-> ($f) (|-> ($x) (superpose (($f $x) 0)))) (quote (lp-mk 7))) 3)

; 6. Duplicate parameters (Prolog non-linear head matching) & recursive per-call locals.
!(collapse ((|-> ($x $x) $x) 5 5))
!(collapse ((|-> ($x $x) $x) 5 6))
!(let $f (|-> ($self $n)
           (if (== $n 0) 0
             (let $t (+ $n 100)
               (+ $t ($self $self (- $n 1))))))
   ($f $f 3))

; 7. GC / backtracking slot reuse loop.
(= (lp-mk4 $a) (|-> ($b) (|-> ($c) (|-> ($d) (+ $a (+ $b (+ $c $d)))))))
(= (lp-loop $n $f $acc)
   (if (== $n 0) $acc
     (lp-loop (- $n 1) $f (+ $acc (($f $n) 1)))))
!(let $f ((lp-mk4 1) 2) (lp-loop 100 $f 0))

; 8. Unassessed Atom-returning producer stays unevaluated through place bindings.
(: raw-place (-> Atom))
(= (raw-place) (+ 1 2))
!(let $x (raw-place) (pair $x))
!((|-> ($x) (pair $x)) (raw-place))

; 9. Observational equivalence of in-flight place closures across ==, =alpha,
;    !=, sort, sort/4, unique-atom, is-member, foldall, and object-language Lam data.
(= (lp-mk2c $a) (|-> ($b) (|-> ($c) (Pair $a (Pair $b $c)))))
(= (lp-my-eq $x $y) (== $x $y))
!(let* (($h1 ((lp-mk2c 1) 2)) ($h2 ((lp-mk2c 1) 2))
        ($xs (cons-atom $h1 (cons-atom $h2 ()))))
   (Obs (== $h1 $h2) (lp-my-eq $h1 $h2) (!= $h1 $h2) (=alpha $h1 $h2)
        (size-atom (sort $xs)) (size-atom (sort 0 @< $xs))
        (size-atom (unique-atom $xs)) (is-member $h1 (cons-atom $h2 ()))))
!((|-> ($k) (foldall (|-> ($a $b) (+ $k (+ $a $b))) (superpose (1 2 3)) 0)) 10)
(= (lp-wrap-lam $dom $body)
   (Lam $dom (|-> ($x) (Lam $dom (|-> ($y) ($body $x $y))))))
(= (lp-app-lam (Lam $_dom $f) $v) ($f $v))
!(lp-app-lam (lp-app-lam (lp-wrap-lam Nat (|-> ($p $q) (Pair $p $q))) 4) 7)
!(let $f (|-> ($x) (Lam $x (+ $x 1))) (let $_s (seal $f) ($f 4)))
