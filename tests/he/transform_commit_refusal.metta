; A firing whose take is refused changes nothing.  The refusals remove-atom
; decides before removing (here a sealed head) are asked of every take before
; the first removal: the store holds the same occurrences in the same
; positions, so the next `once` chooses as it chose before the firing.
!(import! &self seal)
(= (store $s) (collapse (get-atoms $s)))
(= (first-coin $s) (collapse (transform $s (once (read (coin $x))) (picked $x))))

; The firing's second take is refused.
!(bind! &s (new-space))
!(add-atom &s (coin 1))
!(add-atom &s (coin 2))
!(add-atom &s (vault 1))
!(let $w (seal:seal-head &s vault vault-brand) (bind! &w (new-state $w)))
!(before (store &s) (first-coin &s))
!(collapse (transform &s (once (, (take (coin 1)) (take (vault 1)))) took))
!(after (store &s) (first-coin &s))

; Its first take is refused.
!(collapse (transform &s (once (, (take (vault 1)) (take (coin 1)))) took))
!(after-first-refused (store &s) (first-coin &s))

; Two copies taken before the refused take, and a take after it.
!(bind! &t (new-space))
!(add-atom &t (coin 1))
!(add-atom &t (gem 1))
!(add-atom &t (coin 1))
!(add-atom &t (vault 1))
!(add-atom &t (coin 2))
!(let $w (seal:seal-head &t vault vault-brand) (bind! &w2 (new-state $w)))
!(before (store &t) (first-coin &t))
!(collapse (transform &t (once (, (take (coin 1)) (take (coin 1)) (take (vault 1)) (take (gem 1)))) took))
!(after (store &t) (first-coin &t))

; Every branch is refused in turn: none takes its coin.
!(collapse (transform &s (, (take (coin $n)) (take (vault 1))) (took $n)))
!(after-branches (store &s) (first-coin &s))

; A firing into a space whose make is refused takes nothing either.
!(bind! &d (new-space))
!(add-atom &d (vault 0))
!(add-atom &d (kept 1))
!(let $w (seal:seal-head &d vault vault-brand) (bind! &w3 (new-state $w)))
!(before (store &s) (store &d))
!(collapse (transform &s (take (coin $x)) (, (made $x) (vault $x)) &d))
!(after (store &s) (store &d))

; A make and a take both refused: every make is asked before any take, so
; the make's refusal is the answer.
!(collapse (transform &s (once (take (vault 1))) (vault 9) &d))
!(after-both (store &s) (store &d))

; Control: a firing nothing refuses commits, and the next `once` follows it.
!(collapse (transform &s (once (take (coin 1))) took))
!(after-commit (store &s) (first-coin &s))

; Each write is asked about as it would be made: its atom is data, so a made
; atom holding code is stored as written.
!(bind! &e (new-space))
!(add-atom &e (seed 1))
!(made (collapse (transform &e (take (seed $n)) (rule (if (> $v 3) big small)) &e)))
!(after-data (collapse (get-atoms &e)))
