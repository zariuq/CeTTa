; Every application joins two trees. Does every sealed term have
; exactly one more leaf than application, even under binders?
!(import! &self derive)
!(import! &self nat)
!(import! &self develop (develop))
!(import! &self mathematics)
!(import! &self identity (cong trans))
!(develop &self (quote (
  (known Nat zero (succ Nat))
  (plus : Nat -> Nat -> Nat)
  (= (plus zero $y) $y)
  (= (plus (succ $x) $y) (succ (plus $x $y)))
  (theorem plus-zero (m : Nat) (== (plus m zero) m) (induction m))
  (theorem plus-succ (m n : Nat) (== (plus m (succ n)) (succ (plus m n))) (induction m)))))

; The pair carries the two counts independently.
(: Counts (Definition (Sort 0) (Sigma leaves Nat Nat)))
(: good (Definition (Pi v (Ref Counts) (Sort 0))
   (fn v (Id Nat (Fst v) (succ (Snd v))))))
(: leaf (Definition (Ref Counts) (Pair (succ zero) zero)))
(: fork (Definition (Pi l (Ref Counts) (Pi r (Ref Counts) (Ref Counts)))
   (fn l (fn r (Pair (Ref plus (Fst l) (Fst r)) (succ (Ref plus (Snd l) (Snd r))))))))

(: sum-law (Definition
   (Pi a Nat (Pi b Nat (Pi c Nat (Pi d Nat
      (Pi p (Id Nat a (succ c)) (Pi q (Id Nat b (succ d))
        (Id Nat (Ref plus a b) (succ (succ (Ref plus c d))))))))))
   (fn a (fn b (fn c (fn d (fn p (fn q
     (Ref trans Nat (Ref plus a b) (Ref plus (succ c) b) (succ (succ (Ref plus c d)))
       (Ref cong Nat Nat (fn i (Ref plus i b)) a (succ c) p)
       (Ref cong Nat Nat (fn i (succ i)) (Ref plus c b) (succ (Ref plus c d))
         (Ref trans Nat (Ref plus c b) (Ref plus c (succ d)) (succ (Ref plus c d))
           (Ref cong Nat Nat (fn j (Ref plus c j)) b (succ d) q)
           (Ref plus-succ c d))))))))))))

; A variable is a leaf. Interpret a body at a leaf and supply its proof
; at the same input. A label's length has its own additive identity law.
!(bind! &m (mathematics:freeze))
!(bind! &cut (quote (("Seal" 0))))
!(bind! &model (quote (Model
   ((Fibre "Term" (Ref Counts) 0 (Ref good))
    (Fibre "Label" Nat 0 (fn y (Id Nat (Ref plus y zero) y))))
   ((Action "Start" zero)
    (Action "Left" (fn x (succ x))) (Action "Right" (fn x (succ x)))
    (Action "Sym" (fn x (Ref leaf)))
    (Action "Abs" (fn f (App f (Ref leaf))))
    (Action "Call" (Ref fork))
    (Action "Seal" (fn x x))
    (Action "Lift" (fn x x))
    (Action "Drop" (fn x x))))))
!(bind! &ms (quote (
    (Method "Start" (Refl zero))
    (Method "Left" (fn x (fn h (Ref plus-zero (succ x)))))
    (Method "Right" (fn x (fn h (Ref plus-zero (succ x)))))
    (Method "Sym" (fn x (fn h (Refl (succ zero)))))
    (Method "Abs" (fn f (fn ih (App (App ih (Ref leaf)) (Refl (succ zero))))))
    (Method "Call" (fn l (fn r (fn a (fn b
      (Ref sum-law (Fst l) (Fst r) (Snd l) (Snd r) a b))))))
    (Method "Seal" (fn x (fn h h)))
    (Method "Lift" (fn x (fn h h)))
    (Method "Drop" (fn x (fn h h))))))
!(derive:check &m Sealed &cut "Term" &model &ms)

(= (count-tree $term)
   (case (derive:prove &m Sealed &cut "Term" &model &ms $term 60000)
     (((Instance $value $claim $proof)
       (let* (($instance (quote (Instance $value $claim $proof)))
              ($replay (derive:replay &m Sealed &cut "Term" &model $term $instance 60000))
              ((Answers ((Normal $type (Pair $leaves $calls))))
                  (module:query &m (quote (type:normal $value)))))
         (Counts (Leaves (nat:read $leaves)) (Calls (nat:read $calls)) $replay)))
      ($bad $bad))))

!(count-tree (quote (Abs (fn x (Call x x)))))
!(count-tree (quote (Call (Seal (Abs (fn x (Call x x))))
                         (Abs (fn y (Call y (Sym (Left Start))))))))
!(count-tree (quote (Abs (fn x (Seal x)))))
; Drop was not used. Its proof is still required by the induction.
!(let $bad (map-atom &ms $row
             (if (== (index-atom $row 1) "Drop") (quote (Method "Drop" (fn x (fn h (Refl zero))))) $row))
    (derive:check &m Sealed &cut "Term" &model $bad))
