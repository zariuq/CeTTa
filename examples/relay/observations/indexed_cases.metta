; An input may depend on the index that a case refines. A Box at
; depth zero holds a number. Each wrap adds one to the depth.
!(import! &self develop (by-family by-cases))
!(by-family &self (quote (Box () ((n Nat)) (Sort 0)
   ((base ((x Nat)) (zero))
    (wrap ((n Nat) (b (Box n))) ((succ n)))))))

; Each case receives the other box at the depth of this case.
; Extracting the inside of a wrap would have the wrong depth.
!(by-cases &self (quote (second
   ((n Nat) (a (Box n)) (b (Box n))) a (Box n)
   ((base (x) (fn b b))
    (wrap (k x ih b) b)))))
!(type:normal (Ref second (succ zero) (wrap zero (base zero)) (wrap zero (base (succ zero)))))
!(car-atom (type:check (Ref second) (Pi n Nat (Pi a (Box n) (Pi b (Box n) (Box n))))))
!(car-atom (type:check (Ref second) (Pi n Nat (Pi a (Box n) (Pi b (Box n) (Box zero))))))

; The induction hypothesis takes a box one layer down. The two
; independent arguments stay fixed. The n in the type of p is local to that Pi.
!(by-cases &self (quote (inside
   ((n Nat) (a (Box n)) (a0 Nat) (p (Pi n Nat (Id Nat n n))) (b (Box n))) a Nat
   ((base (x b) (App (fn y a0) x))
    (wrap (k x ih b) (App (fn a0 (App ih a0)) x))))))
!(type:normal (Ref inside (succ zero) (wrap zero (base zero))
                         (succ zero) (fn v (Refl v)) (wrap zero (base zero))))

!(car-atom (by-cases &self (quote (broken
   ((n Nat) (a (Box n)) (b (Box n))) a (Box n)
   ((base (x b) b) (wrap (k x ih b) x))))))
!(car-atom (type:infer (Ref broken)))

; The depth is hidden inside the package. Split the box after unpacking.
!(by-family &self (quote (Packed () () (Sort 0)
    ((pack ((n Nat) (a (Box n))) ())))))
!(by-cases &self (quote (unpack ((p Packed)) p Nat
   ((pack (n a) (split a
      ((base (x) x)
       (wrap (i b ih) ih))))))))
!(type:normal (Ref unpack (pack (succ zero) (wrap zero (base (succ (succ zero)))))))
