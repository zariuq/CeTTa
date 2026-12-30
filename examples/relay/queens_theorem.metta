!(include "observations/queens_roundtrip.metta")
!(import! &self develop (by-term))

; At every size n, a board is reachable iff it is a solution.
; The two cited proofs are in observations/queens_equations.metta.
!(by-term &self (quote (queens-theorem
    ((n Nat) (ys Board))
    (Ref Iff (Ref Reaches n ys) (Ref Solution n ys))
    (Pair (Ref sound-board n ys) (Ref complete-board n ys)))))

; Check against the reading of the current clauses, even after edits.
(= (check-queens (Search $menu $guard $push))
   (car-atom (type:check (Ref queens-theorem)
     (Pi n Nat (Pi ys Board
       (Ref Iff (Ref Runs Nat Board (App $menu n) $guard $push n nil ys)
                (Ref Solution n ys)))))))

!(bind! &original (search-source &self))
!(Universal (check-queens &original))
!(board-theorem &original)
!(verify-search &original)
!(Correspondence (roundtrip &original))
!(TwoQueens (count (reify (place 2 2 nil))))

; Examples below use the theorem. Compute a search witness from a legal
; board. Its first projection is the first column actually selected.
(= (reconstruct (Search $menu $guard $push) $n $ys)
   (let* (($path (route (columns $n) nil $ys (positions $n $ys ())))
          ($legal (quote (Ref route-legal (Ref standard-columns $n) $n $ys $path)))
          ($run (quote (App (Snd (Ref queens-theorem $n $ys)) $legal)))
          ($judged (type:check $run (Ref Runs Nat Board (App $menu $n) $guard $push $n nil $ys))))
     (case $judged
       (((Checked $_) (if (== $n 0) EmptyBoard
                       (let (Normal Nat $first) (type:normal (Fst $run))
                         (Placement $ys (First $first)))))
        ($bad (car-atom $bad))))))

!(reconstruct &original 0 nil)
!(let $ys (place 4 4 nil) (reconstruct &original 4 $ys))
!(reconstruct &original 2 (cell 1 (cell 2 nil)))
!(let $ys (place 1 4 (cell 2 nil)) (Extended $ys (Original (undo 1 $ys))))
