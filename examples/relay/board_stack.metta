; A board is a stack, most recent row first. The proof reader takes
; the same four definitions that the ordinary program runs.
!(include "observations/queens_routes.metta")
!(import! &self develop (develop))

(: previous (-> Board Board))
(= (previous nil) nil)
(= (previous (cell $x $xs)) $xs)
(: undo (-> Nat Board Board))
(= (undo zero $xs) $xs)
(= (undo (succ $k) $xs) (previous (undo $k $xs)))
(: height (-> Board Nat))
(= (height nil) zero)
(= (height (cell $x $xs)) (succ (height $xs)))
(: stack (-> Board Board Board))
(= (stack nil $ys) $ys)
(= (stack (cell $x $xs) $ys) (cell $x (stack $xs $ys)))

; Move one removal past k removals. Use that lemma to show that
; undoing all the rows in a block always recovers the original board.
!(develop &self (quote (
  (known Nat) (known Board)
  (existing previous) (existing undo) (existing height) (existing stack)
  (theorem undo-cell (k x : Nat) (ys : Board)
    (== (previous (undo k (cell x ys))) (undo k ys)) (induction k))
  (theorem undo-stack (xs ys : Board)
    (== (undo (height xs) (stack xs ys)) ys) (induction xs) (using undo-cell)))))
!(car-atom (type:check (Ref undo-stack)
   (Pi xs Board (Pi ys Board (Id Board (undo (height xs) (stack xs ys)) ys)))))
!(let $b (cell 3 (cell 1 nil)) (undo (height $b) (stack $b (cell 2 nil))))
