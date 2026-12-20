; A firing whose take is refused changes nothing.  The refusals remove-atom
; decides before removing (here a sealed head) are asked of every take before
; the first removal: the store holds the same occurrences in the same
; positions, so the next `once` chooses as it chose before the firing.
!(import! &self (library lib_transform))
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
!(case (catch (collapse (transform &s (once (, (take (coin 1)) (take (vault 1)))) took)))
   (((Error $c $why) (refused $why)) ($r (committed $r))))
!(after (store &s) (first-coin &s))

; Its first take is refused.
!(case (catch (collapse (transform &s (once (, (take (vault 1)) (take (coin 1)))) took)))
   (((Error $c $why) (first-refused $why)) ($r (committed $r))))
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
!(case (catch (collapse (transform &t (once (, (take (coin 1)) (take (coin 1)) (take (vault 1)) (take (gem 1)))) took)))
   (((Error $c $why) (copies-refused $why)) ($r (committed $r))))
!(after (store &t) (first-coin &t))

; The first take is a prepared selection: a stored atom with a variable.
!(bind! &p (new-space))
!(add-atom &p (coin $z))
!(add-atom &p (coin 2))
!(add-atom &p (vault 1))
!(let $w (seal:seal-head &p vault vault-brand) (bind! &w4 (new-state $w)))
!(before (size-atom (collapse (get-atoms &p))) (first-coin &p))
!(case (catch (collapse (transform &p (once (, (take (coin $c)) (take (vault 1)))) took)))
   (((Error $c $why) (prepared-refused $why)) ($r (committed $r))))
!(after (size-atom (collapse (get-atoms &p))) (first-coin &p))

; A firing into a space whose make is refused takes nothing either.
!(bind! &d (new-space))
!(add-atom &d (vault 0))
!(add-atom &d (kept 1))
!(let $w (seal:seal-head &d vault vault-brand) (bind! &w3 (new-state $w)))
!(before (store &s) (store &d))
!(case (catch (collapse (transform &s (take (coin $x)) (, (made $x) (vault $x)) &d)))
   (((Error $c $why) (make-refused $why)) ($r (committed $r))))
!(after (store &s) (store &d))

; A make and a take both refused: every make is asked before any take, so
; the make's refusal is the one raised.
!(case (catch (collapse (transform &s (once (take (vault 1))) (vault 9) &d)))
   (((Error ($write $space $atom) $why) (both-refused $write $atom $why)) ($r (committed $r))))
!(after-both (store &s) (store &d))

; Control: a firing nothing refuses commits, and the next `once` follows it.
!(control (collapse (transform &s (once (take (coin 1))) took)))
!(after-commit (store &s) (first-coin &s))

; Each write is asked about as it would be made: its atom is data, so a made
; atom holding code is stored as written, and an atom holding code is taken
; as it is stored.
!(bind! &e (new-space))
!(add-atom &e (seed 1))
!(add-atom &e (held (+ 1 2)))
!(made (collapse (transform &e (take (seed $n)) (rule (if (> $v 3) big small)) &e)))
!(taken (collapse (transform &e (take (held $x)) (was $x))))
!(after-data (collapse (get-atoms &e)))
