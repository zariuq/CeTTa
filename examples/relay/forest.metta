; A child function receives its own pointwise induction hypothesis.
(: Forest (Inductive 0 (Sort 0) (Constructors (tip Forest) (branch (Pi children (Pi i Nat Forest) Forest)))))
!(type:normal (IndG Forest (Params) (fn t Forest Nat)
  (Cases (Case tip zero) (Case branch (fn kids (fn rec (succ (App rec zero))))))
  (Indices) (branch (fn n Nat (branch (fn y Nat tip))))))
