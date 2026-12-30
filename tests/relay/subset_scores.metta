; The same proof must also justify the exact current question.
!(let (Page ((Proved (Definition $T $p))) $_end) &answer
    (let $bad (quote (Page ((Proved (Definition $T (Refl zero)))) complete))
       (live:ask (live:prepare &measure &goal $bad &pass &ticket) (Query Results 2))))
!(live:ask (live:prepare &measure &goal &first &pass &ticket) (Query Results 2))
!(live:ask (live:prepare none &goal &answer &pass &ticket) (Query Results 2))
!(let $other (quote (theorem wrong (xs : Numbers)
        (== (subsets xs) (power (subsets xs)))))
    (live:ask (live:prepare &measure $other &answer &pass &ticket) (Query Results 2)))
!(live:ask &ready (quote (Query Results (Items ()))))
!(live:ask &ready (quote (Query Results (Items ((add-atom &self touched) 2)))))
!(live:ask &ready (quote (Query Results (Items (0 -1)))))
!(live:ask &ready (quote (Query Results (Items (1 1 1)))))
!(live:ask &ready (quote (Query Work (Items (1 1 1)))))

; Whole results may share. Paged observations ask for the original work.
!(let $s (live:ask &ready (quote (Project Results (Items (2 2)))))
   (Stream (live:mode $s) (live:take $s (Take 4 2000000))))
!(bind! &open (live:ask &ready (Open Results 2)))
!(live:mode &open)
!(live:take &open (Take 1 1))
!(remove-atom &self (= (subsets (Cons $x $xs)) (* 2 (subsets $xs))))
!(add-atom &self (= (subsets (Cons $x $xs)) (+ $x (subsets $xs))))
!(live:take &open (Take 2 300000))

; Sum plus one is unchanged by a rotation. Two lists of the same
; length can still have different sums.
!(live:ask &ready (quote (Query Results (Items (1 1 1)))))
!(live:ask &ready (quote (Query Results (Items (2 2 2)))))
!(remove-atom &self (= (subsets (Cons $x $xs)) (+ $x (subsets $xs))))
!(add-atom &self (= (subsets (Cons $y $tail)) (* 2 (subsets $tail))))
!(live:ask &ready Current)
!(live:ask &ready (Query Results 2))

; A change to a dependency of the interpretation can withdraw the
; shortcut even if the program being scored is unchanged.
!(remove-atom &self (= (power (succ $n)) (* 2 (power $n))))
!(add-atom &self (= (power (succ $n)) (* 3 (power $n))))
!(live:ask &ready Current)
!(live:ask &ready (Query Results 2))
!(remove-atom &self (= (power (succ $n)) (* 3 (power $n))))
!(add-atom &self (= (power (succ $n)) (* 2 (power $n))))
!(live:ask &ready Current)
!(add-atom &self (= (subsets (Cons $x $xs)) (* 2 (subsets $xs))))
!(live:ask &ready (Query Results 2))
!(remove-atom &self (= (subsets (Cons $x $xs)) (* 2 (subsets $xs))))
!(live:ask &ready Current)
!(remove-atom &self (= (subsets (Cons $x $xs)) (* 2 (subsets $xs))))
!(add-atom &self (= (subsets (Cons $x $xs)) (let $t (add-atom &self touched) (* 2 (subsets $xs)))))
!(live:ask &ready (Query Results 2))
!(count (reify (match &self touched yes)))

; This is a true equality. Its inner operation is first-value, not
; length. Substitution of a fixed list would change the first value.
(: select (-> Numbers Nat))
(= (select Nil) 0)
(= (select (Cons $x $xs)) $x)
(: first-value (-> Numbers Nat))
(= (first-value Nil) 0)
(= (first-value (Cons $x $xs)) $x)
(: unchanged (-> Nat Nat))
(= (unchanged $n) $n)
!(bind! &other-book (develop &self (quote (
      (known Nat) (known Numbers) (existing select)
      (existing first-value) (existing unchanged))) Context))
!(bind! &other-goal (quote (theorem about-first (b : Numbers)
     (== (select b) (unchanged (first-value b))))))
!(bind! &correct (type:check (fn b Numbers (Refl (select b)))
     (Pi b Numbers (Id Nat (select b) (unchanged (first-value b)))) Definition))
!(let (Checked $proof) &correct (CheckedFormula (car-atom $proof)))
!(let* (((Checked $proof) &correct)
        ($page (quote (Page ((Proved $proof)) complete))))
   (live:ask (live:prepare &measure &other-goal $page &pass &ticket)
      (quote (Query Results (Items (1 2 3))))))
