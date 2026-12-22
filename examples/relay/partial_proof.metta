!(import! &self relay_refinement)
!(bind! &sig (quote (Signature () ((p 0) (q 0)))))
!(bind! &rows (quote (((Pos p) (Pos q)) ((Neg p)) ((Neg q)))))
!(bind! &task (Request r0 (divide left right) (Tableau &sig &rows)))
; An editor splits the first disjunction. An ancestor path and a given
; clause queue operate in distinct branch contexts.
!(bind! &manual (refine:propose (refine:fork &task Human) divide (Split 0)))
!(bind! &left (refine:propose (refine:fork &task C) left (Connection 3 ((Extend 1)))))
!(bind! &right (let* (((Children $l $r) (tab:branches &rows 0))
                      ((Refuted $proof) (gc:search resolution gc:oldest 30 &sig $r)))
                  (refine:propose (refine:fork &task S) right (Saturation $proof))))
!(tab:replay &sig &rows ((Split 0) (Connection 3 ((Extend 1)))))
!(refine:reconcile &task (&left &manual))
!(refine:reconcile &task (&left &manual &right))
; In this satisfiable variant the last job tries to close against
; an ancestor that belonged to a different branch.
!(tab:replay &sig (((Pos p) (Pos q)) ((Neg p) (Neg q)) ((Pos q))) ((Connection 0 ((Extend 1) (Extend 2) (Reduce 0)))))
; Two private drafts mention the same witness. The second application
; checks both proofs even if the labels and witness declarations agree.
!(bind! &fn (quote (fn w Nat (fn p (Id Nat w w) (fn q (Id Nat w w) (Ann (Sigma n Nat (Sigma h (Id Nat n n) (Id Nat n n))) (Pair w (Pair p q))))))))
!(bind! &goal (quote (Sigma n Nat (Sigma h (Id Nat n n) (Id Nat n n)))))
!(bind! &dep (Request r0 (w p q) (Dependent &fn &goal)))
!(bind! &a (refine:propose (refine:propose (refine:fork &dep A) w zero) p (Refl zero)))
!(bind! &b (refine:propose (refine:propose (refine:fork &dep B) w zero) q (Refl zero)))
!(bind! &c (refine:propose (refine:propose (refine:fork &dep C) w (succ zero)) q (Refl (succ zero))))
!(refine:inspect &dep (&a))
!(refine:inspect &dep (&a &c))
!(refine:reconcile &dep (&a &b))
!(refine:reconcile &dep (&a (refine:propose (refine:fork &dep B) q (Refl (succ zero)))))
