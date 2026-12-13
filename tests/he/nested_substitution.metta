; Hyperon 0.2.10 clears only the root after substitution. A suspended
; computation below that root keeps its mark until the HE-fixed repair.
!(let $p (Tag (+ $x 1)) (let $x 2 $p))
!(let $p (+ $x 1) (let $x 2 $p))
!(let $p (+ $x 1) (let $x 2 (Out $p)))
!(let $x 2 (Tag (+ $x 1)))
!(let $p (Tag (+ $x 1)) (let $x 2 (quote $p)))
; A held pattern in an outer call still names syntax. Its recomputed
; answer can be used directly, but matching it as source is a new demand.
(= (inner $goal) (let $goal (Tag (+ $x 1)) (let $x 2 $goal)))
!(inner (Tag $t))
!(collapse (let (Tag $t) (inner (Tag $t)) success))
!(collapse (let $answer (inner (Tag $t)) $answer))
