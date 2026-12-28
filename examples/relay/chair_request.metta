; First ask for the determined chair; then ask that address for an
; identity witness. The second proof checks the address, not the solver.
!(import! &self open)
!(import! &self fd)
!(import! &self nat)
!(import! &self effects (AskFor Return))
(= (ask-seat)
  (let $R (quote (fn i Nat (IndG Nat (Params) (fn _ (Sort 0))
      (Cases (Case zero Nat) (Case succ (fn k (fn ih (Id Nat (succ k) (succ k)))))) (Indices) i)))
    (quote (AskFor Nat $R Nat zero (fn n
       (AskFor Nat $R Nat n (fn receipt (Return Nat $R Nat n))))))))
(= (answers-for $domains $mode)
   (case (fd:project $domains $mode 2)
     (((Decided $seat) (let $n (nat:term $seat) (cons-atom (zero $n) ())))
      ((Open $choices) ())
      ($other (NoAssignment $other)))))
!(bind! &initial (open:run () (ask-seat)))
!(open:view &initial)
!(bind! &rows (quote ((1 2) (1 2) (1 2 3))))
!(bind! &later (answers-for &rows Apart))
!(bind! &claim (open:resume &later &initial))
!(open:view &claim)
; The value is still possible, but is no longer determined.
!(open:resume (answers-for &rows Free) &claim)
; A witness at the wrong address fails the reply type.
!(open:resume (cons-atom ((succ (succ (succ zero))) (Refl zero)) &later) &claim)
!(open:resume (cons-atom ((succ (succ (succ zero))) (Refl (succ (succ (succ zero))))) &later) &claim)
