; Ask the installed checker which universes the eliminators need.
; Number recursion, the carrier of J and the result of J have separate bounds.
!(import! &self judgment)
!(import-as! &self mathematics math)

(: Hidden (Opaque (Sort 0)
  (IndG Nat (Params) (fn n (Sort 0))
    (Cases (Case zero Nat) (Case succ (fn m (fn x x)))) (Indices) zero)))
(: Copy (Definition (Sort 0)
  (J (Sort 1) Nat (fn y (fn p (Sort 0))) (Ref Hidden) Nat (Refl Nat))))
!(type:levels (Ref Copy) (Sort 0))
!(type:check (Ref Copy) (Sort 0) (Levels 1 1 1))
!(type:equal (Sort 0) (Ref Copy) (Ref Hidden) (Levels 1 2 1))
!(type:equal (Sort 0) (Ref Hidden) Nat (Levels 1 2 1))

; The larger path needs an action on its input proof.
(: Implicit (Opaque (Pi p (Id (Sort 0) Nat Nat) (Id (Sort 1) Nat Nat))
   (fn p p)))
(: Transport (Definition (Pi p (Id (Sort 0) Nat Nat) (Id (Sort 1) Nat Nat))
   (fn p (J (Sort 0) Nat (fn y (fn q (Id (Sort 1) Nat y))) (Refl Nat) Nat p))))
!(type:levels (Ref Implicit (Refl Nat)) (Id (Sort 1) Nat Nat))
!(type:levels (Ref Transport (Refl Nat)) (Id (Sort 1) Nat Nat))
!(type:equal (Id (Sort 1) Nat Nat) (Ref Transport (Refl Nat)) (Refl Nat) (Levels 0 1 2))

; The same proof can be replayed with more room. Extra search time
; cannot change a universe bound, and a short search stays pending.
!(bind! &m (math:freeze))
!(bind! &q (quote (Has (J (Sort 0) Nat (fn y (fn p y)) zero Nat (Refl Nat)) Nat)))
!(let (Written $key $q $b $p) (judgment:written &m &q (Levels 100000 0 1 0))
   (Review (car-atom (judgment:replay-written &m &q $p (Levels 100000 1 1 1)))
     (car-atom (judgment:replay-written &m &q $p (Levels 200000 1 0 1)))))
!(judgment:written &m &q (Levels 1 0 1 0))

; An equation has two written sides. Reversing them leaves the
; equation true but changes the goal of the supplied derivation.
!(bind! &left (quote (J (Sort 0) Nat (fn y (fn p y)) zero Nat (Refl Nat))))
!(bind! &law (let $x &left (quote (Agrees Nat $x zero))))
!(bind! &flip (let $x &left (quote (Agrees Nat zero $x))))
(= (review-equation $answer)
    (case $answer
      (((Written $key $q $expanded $p) Written)
       ((SourceRefused (Judged $sig $req $result)) (car-atom $result))
       ($other $other))))
!(let (Written $key $q $expanded $proof) (judgment:written &m &law (Levels 100000 0 1 0))
   (Sides (review-equation (judgment:replay-written &m &law $proof (Levels 100000 2 2 2)))
          (review-equation (judgment:replay-written &m &law $proof (Levels 100000 0 0 0)))
          (review-equation (judgment:replay-written &m &law $proof (Levels 1 0 1 0)))
          (review-equation (judgment:replay-written &m &flip $proof 100000))
          (review-equation (judgment:written &m &flip 100000))
          (review-equation (judgment:replay-written &m &q $proof 100000))))
!(review-equation (judgment:written &m (quote (Agrees Nat zero 1)) 100000))
!(review-equation (judgment:written &m (quote (Agrees Nat zero unknown)) 100000))

; Separate declarations can use the same recursion and identity rules.
(: Bit (Inductive 0 (Sort 0) (Constructors (on Bit) (off Bit))))
(: Tree (Inductive 0 (Sort 0)
  (Constructors (leaf Tree) (fork (Pi l Tree (Pi r Tree Tree))))))
(: path-size (Definition (Pi t Tree Nat)
  (fn t (IndG Tree (Params) (fn _ Nat)
    (Cases (Case leaf zero)
      (Case fork (fn l (fn r (fn left (fn right (succ left)))))))
    (Indices) t))))
(: shape (Definition (Pi b Bit (Sort 0))
  (fn b (IndG Bit (Params) (fn x (Sort 0))
    (Cases (Case on Tree) (Case off Nat)) (Indices) b))))
(: first-branch (Definition (Ref shape on) (fork leaf (fork leaf leaf))))
!(type:levels (Ref first-branch) Tree)
!(type:equal Nat (Ref path-size (Ref first-branch)) (succ zero) (Levels 1 0 0))
!(type:equal Nat (Ref path-size (Ref first-branch)) (succ (succ zero)) (Levels 1 0 0))
!(type:check (Ref first-branch) (Ref shape off) (Levels 1 0 0))
!(type:check (Refl leaf) (Id Tree leaf (fork leaf leaf)) (Levels 1 0 0))
!(type:check (fn t (J Tree t (fn y (fn p (Id Tree t y))) (Refl t) t (Refl t)))
     (Pi t Tree (Id Tree t t)) (Levels 0 0 0))

; Tree, Bit and the computation of shape were installed earlier.
; A row can hide these dependencies inside a closed payload type.
(: Row (Inductive 0 (Sort 0)
  (Constructors (stamp (Pi mark Bit (Pi branch (Ref shape on) Row))))))
(: Journal (Inductive 0 (Sort 0) (Constructors
  (blank Journal) (record (Pi entry Row (Pi rest Journal Journal))))))
(: latest (Definition (Pi j Journal Bit)
  (fn j (IndG Journal (Params) (fn z Bit)
    (Cases (Case blank off)
           (Case record (fn entry (fn rest (fn ih
               (IndG Row (Params) (fn z Bit)
                 (Cases (Case stamp (fn b (fn t b)))) (Indices) entry))))))
    (Indices) j))))
!(type:levels blank Journal)
!(type:check blank Journal (Levels 0 2 2))
!(type:levels (Ref latest) (Pi j Journal Bit))
!(type:equal Bit (Ref latest (record (stamp on leaf) blank)) on (Levels 1 0 0))
!(type:equal Bit (Ref latest (record (stamp on leaf) blank)) off (Levels 1 0 0))
!(type:check (record (stamp on zero) blank) Journal (Levels 1 0 0))
