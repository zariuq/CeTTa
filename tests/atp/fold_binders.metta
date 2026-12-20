; Laws of foldl-atom's binders, as the given-clause prover uses them: the
; accumulator and the item are lexical binders of the step, never bound, so
; a fold's value does not depend on what the caller's bindings mention.
; Each law prints one (pass NAME) or (fail NAME); the gate counts passes.

(= (law $name $holds)
   (if $holds (println! (pass $name)) (println! (fail $name))))

(= (left-sum $xs $acc)
   (if (== $xs ()) $acc
       (let ($x $rest) (decons-atom $xs) (left-sum $rest (- $acc $x)))))
(= (better none $p) $p)
(= (better (P $w $i) (P $v $j)) (if (< $v $w) (P $v $j) (P $w $i)))
(= (add2 $a $b) (+ $a $b))

; A left fold: the step meets the accumulator first, items in order.
!(law fold-left-order (== (foldl-atom (1 2 3) 10 $a $x (- $a $x)) 4))
!(law fold-not-right-order (if (== (foldl-atom (1 2 3) 10 $a $x (- $a $x)) -8) False True))
!(law fold-equals-recursion
   (== (foldl-atom (5 7 11 13) 100 $a $x (- $a $x)) (left-sum (5 7 11 13) 100)))

; The caller's bindings mention the binders: the fold's value is the same,
; and the binders stay unbound.
!(law fold-binder-in-caller-value
   (let $p (Pair $acc $x)
     (let $r (foldl-atom (1 2 3) 0 $acc $x (+ $acc $x))
       (=alpha (Got $p $r) (Got (Pair $u $v) 6)))))
!(law fold-binder-stays-unbound
   (let $p (Pair $acc 1)
     (let $r (foldl-atom (1 2 3) 0 $acc $x (+ $acc $x))
       (let $acc 7 (== (Got $p $r) (Got (Pair 7 1) 6))))))
!(law fold-binder-not-the-result
   (let $p (Pair $acc 1)
     (let $r (foldl-atom (1 2 3) 0 $acc $x (+ $acc $x))
       (if (== $p (Pair 6 1)) False True))))
; A tuple accumulator through a step of the program's own, with the binder
; mentioned by the caller: the least pair by weight, the first of equals.
!(law fold-tuple-step
   (let $seen (Seen $best)
     (let $r (foldl-atom ((P 3 1) (P 1 2) (P 2 3) (P 1 4)) none $best $p (better $best $p))
       (== $r (P 1 2)))))
!(law fold-defined-step
   (let $q (Q $a $b)
     (== (foldl-atom (1 2 3 4) 0 $a $b (add2 $a $b)) 10)))
; Concatenation from (): the blocks in order, the binders mentioned.
!(law fold-concatenation
   (let $q (Q $acc $x)
     (== (foldl-atom ((a) (b c) () (d)) () $acc $x (union-atom $acc $x)) (a b c d))))
!(law fold-concatenation-order
   (let $q (Q $acc $x)
     (if (== (foldl-atom ((a) (b c)) () $acc $x (union-atom $acc $x)) (b c a)) False True)))
