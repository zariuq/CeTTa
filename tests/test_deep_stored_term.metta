; A stored term 200,000 levels deep: stored, read back by a match, compared
; with a fresh copy, matched below its top, read by a rule, and told apart
; from one that is a level deeper.
(= (build $n $acc) (if (== $n 0) $acc (build (- $n 1) (s $acc))))
!(let $t (build 200000 z) (add-atom &self (d $t)))
!(let $t (build 200000 z) (match &self (d $x) (== $x $t)))
!(match &self (d (s (s $x))) found)
!(let $t (build 200000 z) (add-atom &self (= (stored) (box $t))))
!(let (box (s $x)) (stored) found)
!(let $t (build 200001 z) (add-atom &self (e $t)))
!(match &self (, (d $x) (e $y)) (== $x $y))
!(match &self (, (d $x) (e (s $y))) (== $x $y))
