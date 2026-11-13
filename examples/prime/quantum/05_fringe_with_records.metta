; A dark fringe needs routes that reach one state. Three superposed alternatives take one token:
; two end in the outcome yes, with amplitudes 1 and -1, and one ends in no, with amplitude 1.
; Each alternative makes its own answer row, and the row it made is part of the state it leaves.

(= (gadd (G $a $b) (G $c $d)) (G (+ $a $c) (+ $b $d)))
(= (born (G $a $b)) (+ (* $a $a) (* $b $b)))

; A branch is (branch outcome end amplitude).
(= (coherent-sum $o Nil) (G 0 0))
(= (coherent-sum $o (Cons (branch $p $e $z) $rest))
   (if (== $o $p) (gadd $z (coherent-sum $o $rest)) (coherent-sum $o $rest)))
; The record-respecting readout of an outcome: amplitudes add over branches with one end.
(= (end-sum $o $e Nil) (G 0 0))
(= (end-sum $o $e (Cons (branch $p $f $z) $rest))
   (if (and (== $o $p) (== $e $f)) (gadd $z (end-sum $o $e $rest)) (end-sum $o $e $rest)))
(= (drop-end $e Nil) Nil)
(= (drop-end $e (Cons (branch $p $f $z) $rest))
   (if (== $e $f) (drop-end $e $rest) (Cons (branch $p $f $z) (drop-end $e $rest))))
(= (readout $o Nil) 0)
(= (readout $o (Cons (branch $p $e $z) $rest))
   (if (== $o $p)
       (+ (born (end-sum $o $e (Cons (branch $p $e $z) $rest))) (readout $o (drop-end $e $rest)))
       (readout $o $rest)))

; The alternatives make the rows 20, 21 and 22: three different end states.
(= (recorded-alternatives)
   (Cons (branch yes (row 20) (G 1 0))
     (Cons (branch yes (row 21) (G -1 0))
       (Cons (branch no (row 22) (G 1 0)) Nil))))
; Two routes to one state: both yes routes make the row 20.
(= (shared-alternatives)
   (Cons (branch yes (row 20) (G 1 0))
     (Cons (branch yes (row 20) (G -1 0))
       (Cons (branch no (row 22) (G 1 0)) Nil))))

; Summing the amplitudes of the whole yes region treats it as one state: yes has weight 0.
!(born (coherent-sum yes (recorded-alternatives)))
; Read with its records, yes has weight 2 and no has weight 1: the probability of yes is 2/3.
!(readout yes (recorded-alternatives))
!(readout no (recorded-alternatives))
; With the two yes routes reaching one state, yes is dark.
!(readout yes (shared-alternatives))
!(readout no (shared-alternatives))
