; The rules of the kernel: what each proves, and for each of its conditions a step that
; it must refuse.
!(import! &self "lean_kernel_writer.metta")
!(start)

; ---- What the tests speak about: A : Type with a b c : A, f g : A -> A, a family B over A with
; k : (x : A) -> B x, a proposition P with p q : P, types with a universe parameter, a
; definition, a theorem and an opaque constant.
(= (type) (Sort (Succ Zero)))
(= (prop) (Sort Zero))
(= (A) (Const ("A") ()))
(= (a) (Const ("a") ()))
(= (b) (Const ("b") ()))
(= (B $x) (App (Const ("B") ()) $x))
!(assume ("A") 0 (type))
!(assume ("a") 0 (A))
!(assume ("b") 0 (A))
!(assume ("f") 0 (Pi (A) (A)))
!(assume ("g") 0 (Pi (A) (A)))
!(assume ("B") 0 (Pi (A) (type)))
!(assume ("k") 0 (Pi (A) (B 0)))
!(assume ("P") 0 (prop))
!(assume ("p") 0 (Const ("P") ()))
!(assume ("q") 0 (Const ("P") ()))
!(assume ("T") 1 (Sort (Succ (Param 0))))
!(assume ("t") 1 (Const ("T") ((Param 0))))
!(answers "a statement that gives everything" (collapse (assume ("h") 0 (Pi (prop) 0))) Accepted)
!(holds "is told from what is proved"
  (collapse (let* (((Assuming $cs) (kernel:hear End)) ($c (kernel:name ("h")))) (kernel:some (Is $c) $cs))))
!(answers "a definition" (collapse (give "def" ("d") 0 (A) (a))) Accepted)
!(answers "a polymorphic one" (collapse (give "def" ("D") 1 (Sort (Succ (Param 0))) (Const ("T") ((Param 0))))) Accepted)
!(answers "a theorem" (collapse (give "thm" ("r") 0 (Const ("P") ()) (Const ("p") ()))) Accepted)
!(answers "an opaque constant" (collapse (give "opaque" ("o") 0 (A) (a))) Accepted)

; Lines for the closed terms.
(= (line $e) (typed () $e))
!(change-state! &A (line (A)))
!(change-state! &a (line (a)))
!(change-state! &b (line (b)))
!(change-state! &f (line (Const ("f") ())))
!(change-state! &Ba (line (B (a))))
!(change-state! &P (line (Const ("P") ())))
!(change-state! &p (line (Const ("p") ())))
!(change-state! &q (line (Const ("q") ())))
(= (A-line) (get-state &A))
(= (a-line) (get-state &a))
(= (b-line) (get-state &b))

; ---- Variables.
!(refused "a variable of something that is no type" (collapse (step (Var 0 (a-line)))))
!(refused "a variable below all levels" (collapse (step (Var -1 (A-line)))))
!(refused "a variable further out than what its type rests on"
  (collapse (let* (($x (step (Var 1 (A-line)))) ($t (typed ($x) (B 0)))) (step (Var 1 $t)))))
!(refused "the same, at a level below"
  (collapse (let* (($x (step (Var 1 (A-line)))) ($t (typed ($x) (B 0)))) (step (Var 0 $t)))))
!(holds "a variable further in"
  (collapse (let* (($x (step (Var 1 (A-line)))) ($t (typed ($x) (B 0))) ($_y (step (Var 2 $t)))) true)))

; Two variables of one level cannot be used together.
!(assume ("two") 0 (Pi (A) (Pi (Const ("P") ()) (A))))
!(refused "two variables of one level"
  (collapse (let* (($x (step (Var 0 (A-line)))) ($h (step (Var 0 (get-state &P))))
                   ($i (step (App (line (Const ("two") ())) $x))))
              (step (App $i $h)))))
!(holds "two variables of two levels"
  (collapse (let* (($x (step (Var 0 (A-line)))) ($h (step (Var 1 (get-state &P))))
                   ($i (step (App (line (Const ("two") ())) $x))) ($_j (step (App $i $h))))
              true)))

; ---- Sorts and levels.
!(holds "equal sorts"
  (collapse (proves (step (Sort (Max Zero (Succ Zero)) (Succ Zero)))
                    (Sort (Max Zero (Succ Zero))) (type) (Sort (Succ (Max Zero (Succ Zero)))))))
!(refused "different sorts" (collapse (step (Sort Zero (Succ Zero)))))
!(refused "something that is no level" (collapse (step (Sort Level Level))))
!(refused "a level made of such a thing" (collapse (step (Sort (Max Zero Level) (Max Zero Level)))))

; ---- Constants.
!(holds "a constant at equal levels"
  (collapse (proves (step (Const (name ("T")) ((Max Zero Zero)) (Zero)))
                    (Const ("T") ((Max Zero Zero))) (Const ("T") (Zero)) (Sort (Succ (Max Zero Zero))))))
!(refused "a constant that is not declared" (collapse (step (Const (name ("nobody")) () ()))))
!(refused "a constant without its level" (collapse (step (Const (name ("T")) () ()))))
!(refused "a constant with a level too many" (collapse (step (Const (name ("A")) (Zero) (Zero)))))
!(refused "a constant at different levels" (collapse (step (Const (name ("T")) (Zero) ((Succ Zero))))))
!(refused "one side with a level too many"
  (collapse (step (Const (name ("T")) (Zero) (Zero (Succ Zero))))))

; ---- Values.
!(holds "a definition is its value"
  (collapse (proves (step (Equation (name ("d")) 0 ())) (Const ("d") ()) (a) (A))))
!(holds "also at a level"
  (collapse (proves (step (Equation (name ("D")) 0 ((Succ Zero)))) (Const ("D") ((Succ Zero)))
                    (Const ("T") ((Succ Zero))) (Sort (Succ (Succ Zero))))))
!(refused "the value of an assumption" (collapse (step (Equation (name ("a")) 0 ()))))
!(refused "the value of an opaque constant" (collapse (step (Equation (name ("o")) 0 ()))))
!(refused "a value without its level" (collapse (step (Equation (name ("D")) 0 ()))))
!(refused "a value with a level too many" (collapse (step (Equation (name ("d")) 0 (Zero)))))

; ---- Symmetry, transitivity, change of the type.
!(change-state! &d (step (Equation (name ("d")) 0 ())))
(= (d-line) (get-state &d))
!(holds "symmetry" (collapse (proves (step (Symm (d-line))) (a) (Const ("d") ()) (A))))
!(holds "transitivity"
  (collapse (proves (step (Trans (d-line) (step (Symm (d-line))))) (Const ("d") ()) (Const ("d") ()) (A))))
!(refused "different middle terms" (collapse (step (Trans (a-line) (b-line)))))
!(refused "different types"
  (collapse (let* (($x (step (Var 0 (get-state &P)))) ($y (step (Var 0 (A-line))))) (step (Trans $x $y)))))
; E : Type is A by definition, so e : E has the type A. S is a name for the sort of types, and an
; element of S is a type, but a rule that needs a type wants to see its sort.
!(answers "a name for a type" (collapse (give "def" ("E") 0 (type) (A))) Accepted)
!(assume ("e") 0 (Const ("E") ()))
!(change-state! &E (step (Equation (name ("E")) 0 ())))
!(holds "equal types have the same elements"
  (collapse (proves (step (Conv (get-state &E) (line (Const ("e") ())))) (Const ("e") ()) (Const ("e") ()) (A))))
!(refused "the same term at two types"
  (collapse (let* (($i (line (Const ("e") ()))) ($j (step (Conv (get-state &E) $i)))) (step (Trans $i $j)))))
!(answers "a name for a sort" (collapse (give "def" ("S") 0 (Sort (Succ (Succ Zero))) (type))) Accepted)
!(assume ("C") 0 (Const ("S") ()))
!(change-state! &C (line (Const ("C") ())))
!(change-state! &S (step (Equation (name ("S")) 0 ())))
(= (C-line) (step (Conv (get-state &S) (get-state &C))))
!(refused "a variable of a type with a hidden sort" (collapse (step (Var 0 (get-state &C)))))
!(holds "with the sort in sight" (collapse (let $_x (step (Var 0 (C-line))) true)))
!(refused "a change of the type by an equation with a hidden sort"
  (collapse (let $x (step (Var 0 (C-line))) (step (Conv (get-state &C) $x)))))
!(refused "a binder for a type with a hidden sort"
  (collapse (let $x (step (Var 0 (C-line))) (step (Bind Lam $x (get-state &C) $x)))))
!(refused "the element of another type" (collapse (step (Conv (get-state &E) (a-line)))))
!(refused "an equation of elements as one of types" (collapse (step (Conv (d-line) (a-line)))))

; ---- Application.
!(holds "equal functions at equal arguments"
  (collapse (proves (step (App (get-state &f) (d-line))) (App (Const ("f") ()) (Const ("d") ()))
                    (App (Const ("f") ()) (a)) (A))))
!(holds "the type depends on the argument"
  (collapse (proves (step (App (line (Const ("k") ())) (a-line))) (App (Const ("k") ()) (a))
                    (App (Const ("k") ()) (a)) (B (a)))))
!(refused "an argument of another type" (collapse (step (App (get-state &f) (get-state &p)))))
!(refused "the application of what is no function" (collapse (step (App (a-line) (a-line)))))

; ---- Functions and products.
!(holds "the identity"
  (collapse (proves (line (Lam (A) 0)) (Lam (A) 0) (Lam (A) 0) (Pi (A) (A)))))
!(holds "a product" (collapse (proves (line (Pi (A) (B 0))) (Pi (A) (B 0)) (Pi (A) (B 0))
                                      (Sort (IMax (Succ Zero) (Succ Zero))))))
!(holds "both sides of a function may differ"
  (collapse (proves (step (Bind Lam (step (Var 0 (get-state &E))) (get-state &E) (d-line)))
                    (Lam (Const ("E") ()) (Const ("d") ())) (Lam (A) (a)) (Pi (Const ("E") ()) (A)))))
!(refused "a binder for something that is no type"
  (collapse (step (Bind Lam (step (Var 0 (A-line))) (a-line) (a-line)))))
!(refused "a binder for what is no variable" (collapse (step (Bind Lam (a-line) (A-line) (a-line)))))
!(refused "a product of elements"
  (collapse (let $x (step (Var 0 (A-line))) (step (Bind Pi $x (A-line) $x)))))
!(refused "a head that is no binder" (collapse (step (Bind App (step (Var 0 (A-line))) (A-line) (a-line)))))
; With x : A and y : B x, no binder for x may be put inside the one for y.
!(refused "a binder whose variable is still needed by another"
  (collapse (let* (($x (step (Var 0 (A-line)))) ($t (typed ($x) (B 0))) ($y (step (Var 1 $t))))
              (step (Bind Lam $x (A-line) $y)))))
!(refused "a binder of another type than the variable at its level"
  (collapse (let $x (step (Var 0 (A-line))) (step (Bind Lam $x (get-state &P) $x)))))
!(holds "in the right order"
  (collapse (let* (($x (step (Var 0 (A-line)))) ($t (typed ($x) (B 0))) ($y (step (Var 1 $t)))
                   ($i (step (Bind Lam $y $t $y))) ($j (step (Bind Lam $x (A-line) $i))))
              (proves $j (Lam (A) (Lam (B 0) 0)) (Lam (A) (Lam (B 0) 0)) (Pi (A) (Pi (B 0) (B 1)))))))

; ---- Eta.
!(holds "a function is the function of its values"
  (collapse (proves (step (Eta (get-state &f))) (Lam (A) (App (Const ("f") ()) 0)) (Const ("f") ()) (Pi (A) (A)))))
!(refused "eta for what is no function" (collapse (step (Eta (a-line)))))
!(holds "an equation of two functions types the left one"
  (collapse (let* (($e (step (Eta (get-state &f)))) ($g (Lam (A) (App (Const ("f") ()) 0))))
              (proves (step (Eta $e)) (Lam (A) (App $g 0)) $g (Pi (A) (A))))))

; ---- Two proofs of one proposition.
!(holds "proofs are equal"
  (collapse (proves (step (Irrelevant (get-state &P) (get-state &p) (get-state &q)))
                    (Const ("p") ()) (Const ("q") ()) (Const ("P") ()))))
!(refused "elements of a type are not" (collapse (step (Irrelevant (A-line) (a-line) (b-line)))))
!(refused "the first is no proof of it" (collapse (step (Irrelevant (get-state &P) (a-line) (get-state &q)))))
!(refused "the second is no proof of it" (collapse (step (Irrelevant (get-state &P) (get-state &p) (b-line)))))
; Q is P by definition. The equation Q = P types its left side.
!(answers "a name for a proposition" (collapse (give "def" ("Q") 0 (prop) (Const ("P") ()))) Accepted)
(= (Q-is-P) (step (Equation (name ("Q")) 0 ())))
!(refused "proofs of the right side of an equation" (collapse (step (Irrelevant (Q-is-P) (get-state &p) (get-state &q)))))
!(answers "a name for a proof" (collapse (give "def" ("s") 0 (Const ("P") ()) (Const ("p") ()))) Accepted)
(= (s-is-p) (step (Equation (name ("s")) 0 ())))
!(holds "equations type their left sides"
  (collapse (proves (step (Irrelevant (step (Symm (Q-is-P))) (s-is-p) (step (Symm (s-is-p)))))
                    (Const ("s") ()) (Const ("p") ()) (Const ("P") ()))))

; ---- Functions at arguments. (two) are lines for x : A and y : B x.
(= (two) (let* (($x (step (Var 0 (A-line)))) ($t (typed ($x) (B 0))) ($y (step (Var 1 $t)))) ($x $y)))
!(holds "a function at its argument"
  (collapse (let* (($x (step (Var 0 (A-line)))) ($j (typed ($x) (App (Const ("f") ()) 0))))
              (proves (step (Beta ($x) $j ((a-line)))) (App (Lam (A) (App (Const ("f") ()) 0)) (a))
                      (App (Const ("f") ()) (a)) (A)))))
!(holds "at two arguments, the second of which has a type that depends on the first"
  (collapse (let* (($v (two)) ($x (index-atom $v 0)) ($y (index-atom $v 1))
                   ($ka (line (App (Const ("k") ()) (a)))))
              (proves (step (Beta ($y $x) $y ($ka (a-line))))
                      (App (App (Lam (A) (Lam (B 0) 0)) (a)) (App (Const ("k") ()) (a)))
                      (App (Const ("k") ()) (a)) (B (a))))))
!(refused "the variables from the outermost to the innermost"
  (collapse (let* (($v (two)) ($x (index-atom $v 0)) ($y (index-atom $v 1)) ($ka (line (App (Const ("k") ()) (a)))))
              (step (Beta ($x $y) (a-line) ((a-line) $ka))))))
!(refused "also if the body uses them"
  (collapse (let* (($v (two)) ($x (index-atom $v 0)) ($y (index-atom $v 1)) ($ka (line (App (Const ("k") ()) (a)))))
              (step (Beta ($x $y) $y ((a-line) $ka))))))
!(refused "a variable twice"
  (collapse (let $x (step (Var 0 (A-line))) (step (Beta ($x $x) $x ((a-line) (a-line)))))))
!(refused "an argument of another type"
  (collapse (let $x (step (Var 0 (A-line))) (step (Beta ($x) $x ((get-state &p)))))))
!(refused "an argument whose type does not fit the first one"
  (collapse (let* (($v (two)) ($x (index-atom $v 0)) ($y (index-atom $v 1)) ($kb (line (App (Const ("k") ()) (b)))))
              (step (Beta ($y $x) $y ($kb (a-line)))))))
!(refused "too few arguments"
  (collapse (let* (($v (two)) ($x (index-atom $v 0)) ($y (index-atom $v 1))) (step (Beta ($y $x) $y ((a-line)))))))
!(refused "too many arguments"
  (collapse (let $x (step (Var 0 (A-line))) (step (Beta ($x) $x ((a-line) (a-line)))))))
!(holds "the left side of an equation as the body and as the argument"
  (collapse (let* (($x (step (Var 0 (A-line)))) ($i (step (Beta ($x) (d-line) ((d-line))))) ($d (Const ("d") ())))
              (proves $i (App (Lam (A) $d) $d) $d (A)))))
!(refused "a binder for what is no variable" (collapse (step (Beta ((a-line)) (b-line) ((a-line))))))
!(refused "a variable on which another one outside depends"
  (collapse (let* (($v (two)) ($x (index-atom $v 0)) ($y (index-atom $v 1))) (step (Beta ($x) $y ((a-line)))))))
; The variable x : E, seen as an element of A, is still bound as one of E.
!(refused "an argument of the type to which the variable was changed"
  (collapse (let* (($i (line (Const ("E") ()))) ($x (step (Var 0 $i))) ($y (step (Conv (get-state &E) $x))))
              (proves (step (Beta ($y) $y ((a-line)))) (App (Lam (Const ("E") ()) 0) (a)) (a) (A)))))

; ---- Messages.
!(refused "a message with a variable" (collapse (step (Sort $l $l))))
!(refused "a variable between two levels" (collapse (step (Var 0.5 (A-line)))))
!(refused "a variable whose level is a text" (collapse (step (Var "5" (A-line)))))
!(refused "a variable whose level is a word" (collapse (step (Var five (A-line)))))
; The parameter of a level is a number, not a list that might have the number of another one.
!(refused "a level with a parameter that is none" (collapse (step (Sort (Param (Zero)) (Param (Zero))))))
!(refused "a level with a parameter that is a word" (collapse (step (Sort (Param u) (Param u)))))
!(refused "a level with a parameter that is a text" (collapse (step (Sort (Param "u") (Param "u")))))
!(refused "a constant at a level with such a parameter" (collapse (step (Const (name ("A")) ((Param u)) ((Param u))))))
!(refused "a line that is not there" (collapse (step (Symm 1000000))))
!(refused "a rule that is none" (collapse (step (Magic (a-line)))))
!(refused "a proof when nothing is asked" (collapse (kernel:hear (Proof (A-line) (a-line) ()))))
!(holds "the end" (collapse (let (Assuming $_cs) (kernel:hear End) true)))
!(summary rules)
