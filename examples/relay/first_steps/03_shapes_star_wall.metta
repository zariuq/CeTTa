(: Shape (Inductive 0 (Sort 0) (Constructors (rect (Pi w Nat (Pi h Nat Shape))))))
(: area (-> Shape Nat))
(= (area (rect $w $h)) (* $w $h))
!(area (rect 3 4))
