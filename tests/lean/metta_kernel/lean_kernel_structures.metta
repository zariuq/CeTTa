; Projections, their computation and structure eta, on the types of Shapes.lean.
!(import! &self "lean_kernel_writer.metta")
!(start)
(= (again $message) (if (== (collapse (kernel:hear $message)) ()) (verdict "the shapes" false) true))
!(import! &self "data/shapes.metta")
!(change-state! &ids 1000000)

(= (line $e) (typed () $e))
(= (c $name) (Const ($name) ()))
(= (type-line $e) (line $e))
!(change-state! &A (line (c "A")))
!(change-state! &a (line (c "a")))
!(change-state! &b (line (c "b")))
!(change-state! &P (line (c "P")))
!(change-state! &Q (line (c "Q")))
!(change-state! &S (line (c "S")))
!(change-state! &s (line (c "s")))
(= (A-line) (get-state &A))
(= (a-line) (get-state &a))
(= (b-line) (get-state &b))
(= (P-line) (get-state &P))
(= (Q-line) (get-state &Q))
(= (S-line) (get-state &S))
(= (s-line) (get-state &s))
(= (first-of-s) (step (Field 0 (S-line) (s-line) () (A-line))))

; ---- Fields.
!(holds "the first field"
  (collapse (proves (first-of-s) (Proj ("S") 0 (c "s")) (Proj ("S") 0 (c "s")) (c "A"))))
!(holds "the second one, whose type has the first"
  (collapse (let $t (step (App (line (c "B")) (first-of-s)))
              (proves (step (Field 1 (S-line) (s-line) () $t)) (Proj ("S") 1 (c "s")) (Proj ("S") 1 (c "s"))
                      (App (c "B") (Proj ("S") 0 (c "s")))))))
!(answers "another name" (collapse (give "def" ("s2") 0 (c "S") (c "s"))) Accepted)
!(holds "fields of equal elements are equal"
  (collapse (proves (step (Field 0 (S-line) (step (Equation (name ("s2")) 0 ())) () (A-line)))
                    (Proj ("S") 0 (c "s2")) (Proj ("S") 0 (c "s")) (c "A"))))
!(holds "a field at a parameter"
  (collapse (proves (step (Field 0 (line (App (c "Box") (c "A"))) (line (c "box")) () (A-line)))
                    (Proj ("Box") 0 (c "box")) (Proj ("Box") 0 (c "box")) (c "A"))))
!(holds "a proof in a proposition"
  (collapse (proves (step (Field 1 (line (App (App (c "Both") (c "P")) (c "Q"))) (line (c "both")) () (Q-line)))
                    (Proj ("Both") 1 (c "both")) (Proj ("Both") 1 (c "both")) (c "Q"))))
!(holds "a field of an indexed type"
  (collapse (proves (step (Field 0 (line (App (c "Ix") (c "a"))) (line (c "ix")) () (A-line)))
                    (Proj ("Ix") 0 (c "ix")) (Proj ("Ix") 0 (c "ix")) (c "A"))))
!(holds "a field whose type has a level"
  (collapse (let $one (Succ Zero)
              (proves (step (Field 0 (line (Const ("Carrier") (Zero))) (line (Const ("carrier") (Zero))) () (line (Sort $one))))
                      (Proj ("Carrier") 0 (Const ("carrier") (Zero))) (Proj ("Carrier") 0 (Const ("carrier") (Zero))) (Sort $one)))))
!(refused "a field too many" (collapse (step (Field 2 (S-line) (s-line) () (A-line)))))
!(refused "a field of a type with two constructors"
  (collapse (step (Field 0 (line (c "Two")) (line (c "two")) () (A-line)))))
!(refused "a field of something of another type"
  (collapse (step (Field 0 (S-line) (line (c "box")) () (A-line)))))
!(refused "a field with a wrong type" (collapse (step (Field 0 (S-line) (s-line) () (P-line)))))
!(answers "a name for A" (collapse (give "def" ("E") 0 (Sort (Succ Zero)) (c "A"))) Accepted)
(= (E-is-A) (step (Equation (name ("E")) 0 ())))
!(holds "a field whose type is the left side of an equation"
  (collapse (proves (step (Field 0 (S-line) (s-line) () (step (Symm (E-is-A)))))
                    (Proj ("S") 0 (c "s")) (Proj ("S") 0 (c "s")) (c "A"))))
!(refused "the same, the other way round" (collapse (step (Field 0 (S-line) (s-line) () (E-is-A)))))
!(answers "a name for S" (collapse (give "def" ("T") 0 (Sort (Succ Zero)) (c "S"))) Accepted)
!(refused "a structure that is the right side of an equation"
  (collapse (step (Field 0 (step (Equation (name ("T")) 0 ())) (s-line) () (A-line)))))
!(answers "a name for a sort" (collapse (give "def" ("U") 0 (Sort (Succ (Succ Zero))) (Sort (Succ Zero)))) Accepted)
(= (U-is-sort) (step (Equation (name ("U")) 0 ())))
!(refused "a structure whose sort is hidden"
  (collapse (let $i (step (Conv (step (Symm (U-is-sort))) (S-line))) (step (Field 0 $i (s-line) () (A-line))))))
!(refused "a structure with another name for its sort"
  (collapse (let $i (step (Conv (step (Sort (Succ Zero) (Max (Succ Zero) Zero))) (S-line)))
              (step (Field 0 $i (s-line) () (A-line))))))
!(refused "a line too many" (collapse (step (Field 1 (S-line) (s-line) ((A-line)) (A-line)))))

; ---- Propositions give out proofs only.
!(refused "data of a proposition"
  (collapse (step (Field 0 (line (c "Exist")) (line (c "exist")) () (A-line)))))
!(refused "a proof about hidden data"
  (collapse (let* (($w (line (c "a"))) ($t (line (App (c "R") (c "a")))))
              (step (Field 1 (line (c "Exist")) (line (c "exist")) () $t)))))
!(refused "the same, with a line for the data"
  (collapse (step (Field 1 (line (c "Exist")) (line (c "exist")) ((A-line)) (P-line)))))
!(refused "a proof next to data on which a later field depends"
  (collapse (step (Field 1 (line (c "Later")) (line (c "later")) () (P-line)))))
!(refused "the same, with a line for the data that is no proposition"
  (collapse (step (Field 1 (line (c "Later")) (line (c "later")) ((A-line)) (P-line)))))
!(holds "a proof next to data on which nothing depends"
  (collapse (proves (step (Field 1 (line (c "Loose")) (line (c "loose")) () (P-line)))
                    (Proj ("Loose") 1 (c "loose")) (Proj ("Loose") 1 (c "loose")) (c "P"))))
!(holds "a proof behind one that depends on another"
  (collapse (proves (step (Field 2 (line (c "Chain")) (line (c "chain")) ((P-line)) (Q-line)))
                    (Proj ("Chain") 2 (c "chain")) (Proj ("Chain") 2 (c "chain")) (c "Q"))))
!(refused "the same without saying so" (collapse (step (Field 2 (line (c "Chain")) (line (c "chain")) () (Q-line)))))
!(refused "the same with another proposition"
  (collapse (step (Field 2 (line (c "Chain")) (line (c "chain")) ((Q-line)) (Q-line)))))
!(refused "the same with one too many"
  (collapse (step (Field 2 (line (c "Chain")) (line (c "chain")) ((P-line) (P-line)) (Q-line)))))
!(answers "a name for P" (collapse (give "def" ("P2") 0 (Sort Zero) (c "P"))) Accepted)
(= (P2-is-P) (step (Equation (name ("P2")) 0 ())))
!(holds "the same with an equation"
  (collapse (let $_i (step (Field 2 (line (c "Chain")) (line (c "chain")) ((step (Symm (P2-is-P)))) (Q-line))) true)))
!(refused "the same with the equation the other way round"
  (collapse (step (Field 2 (line (c "Chain")) (line (c "chain")) ((P2-is-P)) (Q-line)))))
!(answers "a name for the sort of propositions"
  (collapse (give "def" ("V") 0 (Sort (Succ Zero)) (Sort Zero))) Accepted)
(= (hidden $i) (step (Conv (step (Symm (step (Equation (name ("V")) 0 ())))) $i)))
!(refused "the same with a hidden sort"
  (collapse (step (Field 2 (line (c "Chain")) (line (c "chain")) ((hidden (P-line))) (Q-line)))))

; Maybe.{u} X lives in Sort u. X is a variable for a type in this sort.
(= (maybe-field $l)
   (let* (($X (step (Var 0 (step (Sort $l $l))))) ($M (name ("Maybe"))) ($m (name ("maybe")))
          ($t (step (App (step (Const $M ($l) ($l))) $X))) ($e (step (App (step (Const $m ($l) ($l))) $X))))
     (step (Field 0 $t $e () $X))))
!(holds "a field living in the receiver's universe"
  (collapse (let $_i (maybe-field (Param 0)) true)))
!(answers "a field may vary with the receiver"
  (collapse (kernel:field-admitted (WhenProp (Param 0)) (Param 0))) true)
!(answers "the same level expressed using max"
  (collapse (kernel:field-admitted (WhenProp (Param 0)) (Max Zero (Param 0)))) true)
!(answers "only the zero case has to agree"
  (collapse (kernel:field-admitted (WhenProp (Param 0)) (IMax (Succ (Succ Zero)) (Param 0)))) true)
!(answers "distinct parameters can become zero independently"
  (collapse (kernel:field-admitted (WhenProp (Param 0)) (Param 1))) false)
!(answers "data is forbidden at zero"
  (collapse (kernel:field-admitted (WhenProp (Param 0)) (Succ Zero))) false)
!(holds "data of what is none" (collapse (let $_i (maybe-field (Succ (Param 0))) true)))
!(holds "the proof of what is one" (collapse (let $_i (maybe-field Zero) true)))

; ---- A field of the constructor is its argument.
(= (mk) (App (App (Const ("S" "mk") ()) (c "a")) (App (c "k") (c "a"))))
(= (mk-line) (line (mk)))
(= (ka-line) (line (App (c "k") (c "a"))))
(= (first-of-mk) (step (Field 0 (S-line) (mk-line) () (A-line))))
(= (first-is-a) (step (Project (first-of-mk) (a-line) ((a-line) (ka-line)))))
!(holds "the first argument" (collapse (proves (first-is-a) (Proj ("S") 0 (mk)) (c "a") (c "A"))))
(= (type-of-second) (step (App (line (c "B")) (first-is-a))))
(= (second-of-mk)
   (step (Field 1 (S-line) (mk-line) () (step (App (line (c "B")) (first-of-mk))))))
(= (ka-there) (step (Conv (step (Symm (type-of-second))) (ka-line))))
!(holds "the second argument"
  (collapse (proves (step (Project (second-of-mk) (ka-there) ((a-line) (ka-line)))) (Proj ("S") 1 (mk)) (App (c "k") (c "a"))
                    (App (c "B") (Proj ("S") 0 (mk))))))
!(refused "another element" (collapse (step (Project (first-of-mk) (b-line) ((a-line) (ka-line))))))
!(refused "other arguments"
  (collapse (step (Project (first-of-mk) (a-line) ((b-line) (line (App (c "k") (c "b"))))))))
!(refused "an argument missing" (collapse (step (Project (first-of-mk) (a-line) ((a-line))))))
!(refused "an argument too many"
  (collapse (step (Project (first-of-mk) (a-line) ((a-line) (ka-line) (a-line))))))
!(refused "an argument of another type"
  (collapse (step (Project (first-of-mk) (a-line) ((a-line) (line (App (c "k") (c "b"))))))))
!(refused "an argument at another name of its type"
  (collapse (let $i (step (Conv (step (Symm (E-is-A))) (a-line)))
              (step (Project (first-of-mk) (a-line) ($i (ka-line)))))))
!(refused "a field of what is no constructor" (collapse (step (Project (first-of-s) (a-line) ()))))
; A function with the type of the constructor is not the constructor.
!(assume ("other") 0 (Pi (c "A") (Pi (App (c "B") 0) (c "S"))))
(= (other-line) (line (App (App (c "other") (c "a")) (App (c "k") (c "a")))))
!(refused "a field of a function with the type of the constructor"
  (collapse (step (Project (step (Field 0 (S-line) (other-line) () (A-line))) (a-line) ((a-line) (ka-line))))))
; No line proves such terms, so they are put in by hand: the constructor without its last
; argument, and the constructor with a level.
(= (by-hand $i $e $t)
   (let* (($a (known $e)) ($b (known $t)) ($_ (add-atom &kernel:lines (Line $i () $a $a $b)))) $i))
!(refused "the constructor with an argument missing"
  (collapse (let $i (by-hand -1 (Proj ("S") 1 (App (Const ("S" "mk") ()) (c "a"))) (c "A")) (step (Project $i (a-line) ((a-line)))))))
!(refused "the constructor at a level"
  (collapse (let $i (by-hand -2 (Proj ("S") 0 (App (App (Const ("S" "mk") (Zero)) (c "a")) (App (c "k") (c "a")))) (c "A"))
              (step (Project $i (a-line) ((a-line) (ka-line)))))))
!(holds "the right one, put in the same way"
  (collapse (let* (($i (by-hand -3 (Proj ("S") 0 (mk)) (c "A"))) ($_j (step (Project $i (a-line) ((a-line) (ka-line)))))) true)))
!(refused "the argument at another type"
  (collapse (step (Project (second-of-mk) (ka-line) ((a-line) (ka-line))))))
!(answers "a name for a" (collapse (give "def" ("a2") 0 (c "A") (c "a"))) Accepted)
(= (a2-is-a) (step (Equation (name ("a2")) 0 ())))
!(refused "an argument that is the right side of an equation"
  (collapse (step (Project (first-of-mk) (a2-is-a) ((a-line) (ka-line))))))
!(refused "the same for the line of an argument"
  (collapse (step (Project (first-of-mk) (a-line) ((a2-is-a) (ka-line))))))
!(refused "the same for the field"
  (collapse (step (Project (step (Symm (first-is-a))) (a-line) ((a-line) (ka-line))))))
!(holds "left sides of equations"
  (collapse (let $r (step (Symm (a2-is-a))) (proves (step (Project (first-is-a) $r ($r (ka-line)))) (Proj ("S") 0 (mk)) (c "a") (c "A")))))

; ---- An element is the constructor at its fields.
(= (second-of-s) (step (Field 1 (S-line) (s-line) () (step (App (line (c "B")) (first-of-s))))))
(= (rebuilt-s) (step (App (step (App (line (Const ("S" "mk") ())) (first-of-s))) (second-of-s))))
!(holds "an element of a structure"
  (collapse (proves (step (Rebuild (s-line) (rebuilt-s))) (c "s")
                    (App (App (Const ("S" "mk") ()) (Proj ("S") 0 (c "s"))) (Proj ("S") 1 (c "s"))) (c "S"))))
!(holds "also with a parameter"
  (collapse (let* (($i (line (App (c "Box") (c "A")))) ($f (step (Field 0 $i (line (c "box")) () (A-line)))))
              (proves (step (Rebuild (line (c "box")) (step (App (line (App (Const ("Box" "mk") ()) (c "A"))) $f))))
                      (c "box") (App (App (Const ("Box" "mk") ()) (c "A")) (Proj ("Box") 0 (c "box")))
                      (App (c "Box") (c "A"))))))
!(refused "other fields" (collapse (step (Rebuild (s-line) (mk-line)))))
!(refused "the constructor at another name of the type"
  (collapse (let $i (step (Conv (step (Symm (step (Equation (name ("T")) 0 ())))) (rebuilt-s)))
              (step (Rebuild (s-line) $i)))))
!(refused "an element that is the right side of an equation"
  (collapse (step (Rebuild (step (Equation (name ("s2")) 0 ())) (rebuilt-s)))))
!(refused "a constructor that is the right side of one"
  (collapse (let $i (step (Rebuild (s-line) (rebuilt-s))) (step (Rebuild (s-line) $i)))))
!(refused "an indexed type"
  (collapse (let* (($i (line (App (c "Ix") (c "a")))) ($f (step (Field 0 $i (line (c "ix")) () (A-line)))))
              (step (Rebuild (line (c "ix")) (step (App (line (Const ("Ix" "mk") ())) $f)))))))
!(refused "a recursive type"
  (collapse (let* (($i (line (c "Loop"))) ($f (step (Field 0 $i (line (c "loop")) () $i))))
              (step (Rebuild (line (c "loop")) (step (App (line (Const ("Loop" "mk") ())) $f)))))))
; Exercise the rule boundary with records that would not be published
; by a well-typed declaration. S has no universe parameters.
(= (extra-S) (Const ("S") (Zero)))
(= (extra-mk)
   (App (App (Const ("S" "mk") (Zero)) (Proj ("S") 0 (c "s"))) (Proj ("S") 1 (c "s"))))
!(refused "a field at an extra universe"
  (collapse (let* (($i (by-hand -4 (extra-S) (Sort (Succ Zero))))
                   ($j (by-hand -5 (c "s") (extra-S))))
              (step (Field 0 $i $j () (A-line))))))
!(refused "rebuilding at an extra universe"
  (collapse (let* (($i (by-hand -6 (c "s") (extra-S))) ($j (by-hand -7 (extra-mk) (extra-S))))
              (step (Rebuild $i $j)))))
; Observations at a level or a type parameter open the same telescope
; as typing the projection. Fields themselves are still locally bound.
(= (carrier-field)
   (let* (($x (known (Const ("carrier") (Zero))))
          ((Projection $_l $d) (kernel:projection-domain (kernel:name ("Carrier")) 0 $x)))
     $d))
!(answers "projection at a substituted universe"
   (collapse (carrier-field)) (known (Sort (Succ Zero))))
(= (carrier-telescope)
   (let* (($a (known (Const ("Carrier") (Zero))))
          ((Telescope $_s 1 $t) (kernel:eta-fields $a))
          ((Pi $u $_end) (kernel:form $t))) $u))
!(answers "record telescope at a substituted universe"
   (collapse (carrier-telescope)) (known (Sort (Succ Zero))))
(= (box-at $levels $t)
   (let* (($a (known (App (Const ("Box") $levels) $t)))
          ((Telescope $_s 1 $p) (kernel:eta-fields $a)) ((Pi $u $_end) (kernel:form $p))) $u))
!(answers "the written parameter is substituted" (collapse (box-at () (c "B"))) (known (c "B")))
!(refused "there is no substitution for a spurious level" (collapse (box-at (Zero) (c "A"))))
!(refused "there is no telescope at a missing parameter"
   (collapse (kernel:eta-fields (known (c "Box")))))
!(answers "a constructor behind a parameter"
   (collapse (kernel:projected-head (kernel:name ("Box")) 0
     (known (App (App (Const ("Box" "mk") ()) (c "A")) (c "a"))))) (known (c "a")))
!(refused "a parameter cannot stand for a missing constructor field"
   (collapse (kernel:projected-head (kernel:name ("Box")) 0
     (known (App (Const ("Box" "mk") ()) (c "A"))))))
!(refused "a proof-valued projection cannot establish a conflict"
   (collapse (let $x (known (c "both"))
               (let true (kernel:proof-projection (kernel:name ("Both")) 1 $x) true))))
!(answers "first position in a reversed three-field spine"
   (collapse (kernel:reverse-slot 0 3)) 2)
!(answers "last position in a reversed three-field spine"
   (collapse (kernel:reverse-slot 2 3)) 0)
!(refused "a field at the arity has no position" (collapse (kernel:reverse-slot 3 3)))
!(refused "a negative position could expose a parameter" (collapse (kernel:reverse-slot -1 3)))
!(refused "a field is a natural number" (collapse (kernel:reverse-slot 0.5 3)))
!(holds "a parameter followed by a single field has no second projection"
   (collapse (kernel:bad-node (Proj (kernel:name ("Box")) 1))))
!(answers "a parameter is excluded from the count without losing field zero"
   (collapse (kernel:bad-node (Proj (kernel:name ("Box")) 0))) false)
!(summary structures)
