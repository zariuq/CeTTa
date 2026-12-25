; A stored term 200,000 levels deep: stored, read back by a match, counted,
; compared with a fresh copy, matched below its top, also for a variable that
; the answer does not mention, read by a rule, and told apart from one that is
; a level deeper by a filter of a set's solutions.
(= (build $n $acc) (if (== $n 0) $acc (build (- $n 1) (s $acc))))
(= (peel $t $k) (if (== $t z) $k (case $t (((s $u) (peel $u (+ $k 1)))))))
!(let $t (build 200000 z) (add-atom &self (d $t)))
!(match &self (d $x) (peel $x 0))
!(let $t (build 200000 z) (match &self (d $x) (== $x $t)))
!(match &self (d (s (s $x))) (peel $x 2))
!(match &self (d (s $x)) found)
!(let $t (build 200000 z) (add-atom &self (= (stored) (box $t))))
!(let (box (s $x)) (stored) (peel $x 1))
!(bind! &pairs (new-space set))
!(bind! &found (new-space set))
!(let $t (build 200000 z) (let $u (build 200001 z) (add-atom &pairs (p $t $u))))
!(size-atom (collapse (match &pairs (p $x $y) (if (== $x $y) (empty) (add-atom &found apart)))))
!(size-atom (collapse (match &pairs (p $x $y) (if (== $x $y) (add-atom &found alike) skip))))
!(collapse (match &found $x $x))
