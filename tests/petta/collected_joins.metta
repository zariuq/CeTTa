; The answers of a conjunction over facts that hold variables. Such a fact
; gives a term that each solution of the other patterns fills in, and what an
; answer does not show does not matter to it.
(pair 1 2) (pair 2 1) (pair 3 3)
(show $a $b both (two $a $b))
(show $a $b turned (swap $b $a))
(show $a $a alike (one $a))
(show 1 $b (from one) (next (next $b)))
(show 9 $b nowhere (nine $b))
!(msort (collapse (match &self (, (pair $a $b) (show $a $b $n $t)) $t)))
!(msort (collapse (match &self (, (pair $a $b) (show $a $b $n $t)) (seen $n))))
!(msort (collapse (match &self (, (pair $a $b) (pair $b $a) (show $a $b $n $t)) ($n $a $t))))
; A variable that stays open: not shown, and shown.
(rule $x (if $p $q $x) kept)
(rule 2 $r kept)
!(msort (collapse (match &self (, (pair $x $y) (rule $x $r $k)) ($x $k))))
!(length (collapse (match &self (, (pair $x $y) (rule $x $r $k)) $r)))
; Into a space, and out of it again.
!(bind! &s (new-space))
!(length (collapse (match &self (, (pair $a $b) (show $a $b $n $t)) (add-atom &s (made $n $t)))))
!(msort (collapse (match &s (made $n (two $x $y)) ($x $y))))
!(length (collapse (match &s (made $n $t) $t)))
