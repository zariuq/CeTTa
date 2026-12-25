; A memoized or tabled function keeps the answer it has given, whatever a
; space, a location or a named state holds by now. So a premise that asks it
; has the same answer again, and a rule that rests on it fires again.
!(import! &self (library lib_transform))
!(import! &self (library lib_memo))
!(import! &self (library lib_tabling))
(= (sorted $s) (msort (collapse (get-atoms $s))))

; A space that the first firing fills
!(bind! &filled (new-space))
!(bind! &jobs1 (new-space))
!(add-atoms &jobs1 ((job 1) (job 2)))
(= (count-filled $k) (+ $k (length (collapse (match &filled (a $y) $y)))))
!(memoize count-filled)
!(println! (space-first (count-filled 0)))
!(println! (space (msort (collapse (transform &jobs1 (, (let $k (count-filled 0)) (take (job $j)))
  (progn (add-atom &filled (a 1)) (was $k $j (length (collapse (match &filled (a $y) $y)))))))) (sorted &jobs1)))

; A name that the first firing gives a space
!(bind! &jobs2 (new-space))
!(add-atoms &jobs2 ((job 1) (job 2)))
(= (count-named $k) (+ $k (length (collapse (match &unnamed_yet (a $y) $y)))))
!(memoize count-named)
!(println! (location-first (count-named 0)))
!(println! (location (msort (collapse (transform &jobs2 (, (let $k (count-named 0)) (take (job $j)))
  (progn (add-atom &unnamed_yet (a 1)) (was $k $j (length (collapse (match &unnamed_yet (a $y) $y)))))))) (sorted &jobs2)))

; A named state, changed by the first firing or before the rule
!(change-state! level 10)
!(bind! &jobs3 (new-space))
!(add-atoms &jobs3 ((job 1) (job 2)))
(= (level-and $k) (+ $k (get-state level)))
!(memoize level-and)
!(println! (state-first (level-and 0)))
!(println! (state (msort (collapse (transform &jobs3 (, (let $k (level-and 0)) (take (job $j)))
  (progn (change-state! level 99) (was $k $j (get-state level)))))) (sorted &jobs3)))
!(println! (state-later (level-and 0) (get-state level)))

; A tabled function
!(bind! &tabled_space (new-space))
!(bind! &jobs4 (new-space))
!(add-atoms &jobs4 ((job 1) (job 2)))
(= (count-tabled $k) (+ $k (length (collapse (match &tabled_space (a $y) $y)))))
!(tabled (count-tabled $k))
!(println! (table-first (count-tabled 0)))
!(println! (table (msort (collapse (transform &jobs4 (, (let $k (count-tabled 0)) (take (job $j)))
  (progn (add-atom &tabled_space (a 1)) (was $k $j (length (collapse (match &tabled_space (a $y) $y)))))))) (sorted &jobs4)))

; The same function without a memory: the first firing changes its answer
!(bind! &jobs5 (new-space))
!(add-atoms &jobs5 ((job 1) (job 2)))
!(bind! &plain (new-space))
(= (count-plain $k) (+ $k (length (collapse (match &plain (a $y) $y)))))
!(println! (plain (msort (collapse (transform &jobs5 (, (let $k (count-plain 0)) (take (job $j)))
  (progn (add-atom &plain (a 1)) (was $k $j))))) (sorted &jobs5)))
