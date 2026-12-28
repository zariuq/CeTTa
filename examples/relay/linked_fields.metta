; Each mark contains two numbers and a proof about both of them.
; A later argument can use any earlier item of this initial telescope.
(: Marked (Inductive 0 (Sort 0)
   (Constructors (blank Marked)
     (mark (Pi n Nat (Pi m Nat (Pi link (Id Nat m (succ n)) (Pi prev Marked Marked))))))))

; The result type changes with the branch. A mark supplies its own
; evidence at the projected type. It also supplies a recursive argument.
(: Claim (Definition (Pi s Marked (Sort 0))
   (fn s (IndG Marked (Params) (fn _ (Sort 0))
     (Cases (Case blank Nat)
       (Case mark (fn a (fn b (fn h (fn tail (fn ih (Id Nat b (succ a)))))))))
     (Indices) s))))
(: reason (Definition (Pi s Marked (Ref Claim s))
   (fn s (IndG Marked (Params) (fn x (Ref Claim x))
     (Cases (Case blank zero)
       (Case mark (fn a (fn b (fn h (fn tail (fn ih h)))))))
     (Indices) s))))
(: countMarks (Definition (Pi s Marked Nat)
   (fn s (IndG Marked (Params) (fn _ Nat)
     (Cases (Case blank zero)
       (Case mark (fn a (fn b (fn h (fn tail (fn ih (succ ih))))))))
     (Indices) s))))
(: book (Definition Marked (mark 3 4 (Refl 4) (mark 0 1 (Refl 1) blank))))
!(type:levels (Ref book) Marked)
!(type:levels (Ref reason) (Pi s Marked (Ref Claim s)))
!(type:equal (Id Nat 4 4) (Ref reason (Ref book)) (Refl 4) (Levels 1 0 0))
!(type:equal Nat (Ref countMarks (Ref book)) 2 (Levels 0 0 0))
!(type:check (mark 0 2 (Refl 2) blank) Marked (Levels 0 0 0))
!(type:check (mark 0 1 (Refl 0) blank) Marked (Levels 0 0 0))
!(type:check (Ref reason (Ref book)) (Id Nat 3 3) (Levels 1 0 0))
!(type:check (Ref reason (Ref book)) (Id Nat 4 4) (Levels 0 0 0))
!(type:check (fn n (mark n (succ n) (Refl (succ n)))) (Pi n Nat (Pi rest Marked Marked)) (Levels 0 0 0))

; A payload can itself contain a type. The dependent field x has that
; type, and its accompanying witness is checked in the same telescope.
(: Box (Inductive 0 (Sort 1)
    (Constructors (seal (Pi A (Sort 0) (Pi x A (Pi p (Id A x x) Box)))))))
!(type:check (seal Nat zero (Refl zero)) Box (Levels 0 0 0))
!(type:check (seal Nat zero (Refl 1)) Box (Levels 0 0 0))
!(type:check (seal Marked blank (Refl blank)) Box (Levels 0 0 0))
!(type:check (seal Marked zero (Refl zero)) Box (Levels 0 0 0))

; The declared function takes all four fields. In the shorter use,
; the final argument is bound beneath an existing binder.
(: line (Definition (Pi n Nat (Pi m Nat (Pi h (Id Nat m (succ n)) (Pi tail Marked Marked)))) mark))
!(type:equal Marked (Ref line 2 3 (Refl 3) blank) (mark 2 3 (Refl 3) blank) (Levels 0 0 0))
!(type:check (Ref line 2 4 (Refl 4) blank) Marked (Levels 0 0 0))
!(type:elaborate (Ann (Pi n Nat (Pi tail Marked Marked)) (fn n (mark n (succ n) (Refl (succ n))))))
!(type:equal (Pi tail Marked Marked) (mark 0 1 (Refl 1))
   (fn tail (mark 0 1 (Refl 1) tail)) (Levels 0 0 0))

; A payload after the child may be independent. A later dependence
; after the recursive position remains outside the explicit bounds.
(: Late (Inductive 0 (Sort 0)
     (Constructors (ready Late)
       (late (Pi n Nat (Pi child Late (Pi link (Id Nat n n) Late)))))))
!(type:check (late zero ready (Refl zero)) Late)
!(type:check (late zero ready (Refl zero)) Late (Levels 0 0 0))

(: nought (Opaque Nat zero))
; Read the declarations as arguments of one closed question. The
; receiver reconstructs this question before it replays the proof.
!(import! &self interface)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(bind! &typed (quote (Has (seal Nat zero (Refl zero)) Box)))
!(bind! &same (quote (Agrees (Pi tail Marked Marked)
    (mark 0 1 (Refl 1)) (fn t (mark 0 1 (Refl 1) t)))))
!(bind! &larger (quote (Agrees (Pi tail Marked Marked)
    (mark 1 2 (Refl 2)) (fn t (mark 1 2 (Refl 2) t)))))
!(bind! &room (quote (Levels 100000 0 0 0)))
!(bind! &checked (interface:written &m &typed &room))
!(bind! &law (interface:written &m &same &room))
!(let (WrittenInterface (Reading $key $src $full $slots $closed) $proof) &checked
   (Typed (map-atom $slots (Slot $name $role $type) $name)
          (== &checked (interface:replay-written &m &typed &checked 100000))))
!(let (WrittenInterface (Reading $key $src $full $slots $closed) $proof) &law
   (Equation (map-atom $slots (Slot $name $role $type) $name)
       (== &law (interface:replay-written &m &same &law &room))
       (interface:replay-written &m &larger &law &room)
       (car-atom (interface:written &m &larger &room))
       (car-atom (interface:replay-written &m &same &law 1))))
; The declaration of countMarks gives its type. Its computation at book
; requires more than the declarations alone.
!(car-atom (interface:written &m (quote (Has (Ref countMarks (Ref book)) Nat)) &room))
!(car-atom (interface:written &m (quote (Agrees Nat (Ref countMarks (Ref book)) 2)) &room))
!(car-atom (interface:written &m (quote (Agrees Nat (Ref countMarks (Ref book)) 3)) &room))

; Each operand contributes declarations absent from its neighbour.
!(bind! &separate (quote (Agrees Nat (App (fn t Marked zero) blank)
                    (App (fn n Nat zero) (Ref nought)))))
!(bind! &joint (interface:written &m &separate &room))
!(let (WrittenInterface (Reading $key $src $full $slots $closed) $proof) &joint
   (Both (map-atom $slots (Slot $name $role $type) $name)
      (== &joint (interface:replay-written &m &separate &joint &room))))
!(let (WrittenInterface (Reading $key $src $full $slots $closed) $proof) &law
   (let (WrittenInterface $claim $wrong) &checked
     (Changes
       (interface:replay-written &m &same (WrittenInterface (Reading $key $src $full () $closed) $proof) &room)
       (interface:replay-written &m &same (WrittenInterface (Reading $key $src $full $slots $closed) $wrong) &room)
       (interface:replay-written &m &same Nothing &room))))
!(interface:written &m (quote (Has $unknown Box)) &room)
