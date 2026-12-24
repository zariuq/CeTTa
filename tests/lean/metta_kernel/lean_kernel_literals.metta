; Literals and the operations on them: what licenses an operation, and what does not. The
; export of Numbers.lean, with its proof, gives the type of numbers and simple operations.
!(import! &self "lean_kernel_writer.metta")
!(start)

; Every message of the export is answered. The laws are kept with their roles.
(= (again $message)
   (case (collapse (kernel:hear $message))
     ((() (verdict "the numbers" false))
      (($answer)
       (case $message
         (((Laws $name $roles) (add-atom &laws (Proved-laws $name $roles $answer)))
          ($_ true)))))))
!(import! &self "data/numbers.metta")
!(change-state! &ids 1000000)
(= (roles $name) (match &laws (Proved-laws $name $roles $_i) $roles))
(= (licence $name) (match &laws (Proved-laws $name $_r $i) $i))
(= (laws $name $roles) (kernel:hear (Laws $name $roles)))
(= (compute $name $operands) (let $i (licence $name) (step (Compute $i $operands))))

(= (line $e) (typed () $e))
(= (NN) (Const ("Nat") ()))
(= (BB) (Const ("Bool") ()))
(= (nat-application $op $m $n) (App (App (Const ("Nat" $op) ()) (Nat $m)) (Nat $n)))

; A reference contributes the right endpoint as data. It grants no licence.
!(holds "a result and an inline argument keep their positions"
  (collapse (let* (($id (compute add (4 5)))
                   ($answer (step (ComputeFrom (licence sub) ((Result $id) (Literal 29))))))
              (proves $answer (nat-application "sub" 29 9) (Nat 20) (NN)))))
!(holds "reusing a result repeats its occurrence"
  (collapse (let* (($id (compute add (4 5)))
                   ($answer (step (ComputeFrom (licence add) ((Result $id) (Result $id))))))
              (proves $answer (nat-application "add" 9 9) (Nat 18) (NN)))))
!(holds "the successor rule sees the exact predecessor"
  (collapse (let* (($id (compute add (4 5))) ($answer (step (SuccessorFrom (Predecessor $id)))))
              (proves $answer (Nat 8) (App (Const ("Nat" "succ") ()) (Nat 7)) (NN)))))
!(refused "a licence has no right numeral" (collapse (step (SuccessorFrom (Result (licence sub))))))
!(refused "a Boolean result is not a numeral"
  (collapse (let $id (compute ble (4 5)) (step (SuccessorFrom (Result $id))))))
!(refused "reject a reference before its line"
  (collapse (step (ComputeFrom (licence add) ((Literal 2) (Result 999999999))))))
!(refused "a computation still needs its licence"
  (collapse (step (ComputeFrom 999999999 ((Literal 0) (Literal 0))))))
!(refused "a negative inline value cannot reach the successor rule"
  (collapse (step (SuccessorFrom (Literal -1)))))

; ---- Numerals.
!(holds "zero" (collapse (proves (step (Successor 0)) (Nat 0) (Const ("Nat" "zero") ()) (NN))))
!(holds "a successor"
  (collapse (proves (step (Successor 1000)) (Nat 1000) (App (Const ("Nat" "succ") ()) (Nat 999)) (NN))))
!(refused "a number below zero" (collapse (step (Successor -1))))

; ---- Computed values.
!(holds "a sum" (collapse (proves (compute add (2000 1000)) (nat-application "add" 1000 2000) (Nat 3000) (NN))))
!(holds "a difference, the last operand first"
  (collapse (proves (compute sub (1 10)) (nat-application "sub" 10 1) (Nat 9) (NN))))
!(holds "a truth value"
  (collapse (proves (compute ble (5 6)) (nat-application "ble" 6 5) (Const ("Bool" "false") ()) (BB))))
!(holds "equality" (collapse (proves (compute beq (6 6)) (nat-application "beq" 6 6) (Const ("Bool" "true") ()) (BB))))
!(refused "an operand below zero" (collapse (compute add (-1 3))))
!(refused "a computation without a licence" (collapse (step (Compute 0 (1 2)))))
!(refused "too many operands" (collapse (compute add (1 2 3))))
!(refused "laws of a helper compute nothing" (collapse (compute pred (3))))

; ---- The laws. The same roles give a licence again, others do not.
!(holds "the laws of addition" (collapse (let $_i (laws add (roles add)) true)))
!(holds "those of subtraction" (collapse (let $_i (laws sub (roles sub)) true)))
!(refused "the roles in another order" (collapse (let (cons $i (cons $j ())) (roles add) (laws add ($j $i)))))
!(refused "a role missing" (collapse (let (cons $i $_j) (roles add) (laws add ($i)))))
!(refused "a role too many" (collapse (let (cons $i (cons $j ())) (roles add) (laws add ($i $j $j)))))
!(refused "the laws of addition for multiplication"
  (collapse (let (cons $i (cons $j ())) (roles add) (let $l (licence add) (laws mul ($l $i $j))))))
!(refused "the laws of multiplication with another licence"
  (collapse (let (cons $_l $rest) (roles mul) (let $l (licence pred) (laws mul (cons $l $rest))))))
!(refused "the laws of subtraction with a line for the licence"
  (collapse (let (cons $_l (cons $i (cons $j ()))) (roles sub) (laws sub ($i $i $j)))))
!(refused "laws that are not in the table" (collapse (laws nothing ())))

; ---- What a clause asks for, on statements of this file.
; Law (f n = n : Nat) for a function f of which a line is the typing.
(= (number-line) (line (NN)))
(= (n-line) (step (Var 0 (number-line))))
(= (id) (Lam (NN) 0))
(= (id-line) (line (id)))
(= (id-at-n) (let $v (n-line) (step (Beta ($v) $v ($v)))))
(= (clauses $list $lines) (kernel:clauses $list $lines ()))
(= (f-clause) (have f ((n Nat)) Nat (ignored)))
!(holds "a function and a law about it"
  (collapse (let (cons (Is f $e) ()) (clauses ((f-clause) (law same ((n Nat)) (f n) n Nat)) ((id-line) (id-at-n)))
              (== $e (known (id))))))
!(holds "clauses that only help need no line"
  (collapse (let $_env (clauses ((abbrev g (anything)) (f-clause) (unfold g (anything))) ((id-line))) true)))
!(refused "a function of another type" (collapse (clauses ((have f ((n Nat)) Bool (ignored))) ((id-line)))))
!(refused "a function that rests on a variable" (collapse (clauses ((have m () Nat (ignored))) ((n-line)))))
!(answers "a name for a number" (collapse (give "def" ("ten") 0 (NN) (Nat 10))) Accepted)
(= (ten-line) (step (Equation (name ("ten")) 0 ())))
!(holds "the left side of an equation"
  (collapse (let (cons (Is m $e) ()) (clauses ((have m () Nat (ignored))) ((ten-line))) (== $e (known (Const ("ten") ()))))))
!(holds "the term itself" (collapse (let $_env (clauses ((have m () Nat (ignored))) ((line (Nat 10)))) true)))
!(refused "a law with another left side"
  (collapse (clauses ((f-clause) (law same ((n Nat)) n n Nat)) ((id-line) (id-at-n)))))
!(refused "a law with another right side"
  (collapse (clauses ((f-clause) (law same ((n Nat)) (f n) (f n) Nat)) ((id-line) (id-at-n)))))
!(answers "a name for the type" (collapse (give "def" ("N") 0 (Sort (Succ Zero)) (NN))) Accepted)
!(refused "a law at another name of the type"
  (collapse (let $i (step (Conv (step (Symm (step (Equation (name ("N")) 0 ())))) (id-at-n)))
              (clauses ((f-clause) (law same ((n Nat)) (f n) n Nat)) ((id-line) $i)))))
!(refused "a law for one variable with a line about another"
  (collapse (let* (($v (step (Var 1 (number-line)))) ($i (step (Beta ($v) $v ($v)))))
              (clauses ((f-clause) (law same ((n Nat)) (f n) n Nat)) ((id-line) $i)))))
; n = n proved through a function of n and of a further variable: the line rests on both.
!(assume ("P") 0 (Sort Zero))
(= (n-through-h)
   (let* (($v (n-line)) ($h (step (Var 1 (line (Const ("P") ()))))) ($i (step (Beta ($h $v) $v ($h $v)))))
     (step (Trans (step (Symm $i)) $i))))
!(refused "a law that rests on more than its variables"
  (collapse (clauses ((law same ((n Nat)) n n Nat)) ((n-through-h)))))
!(holds "the same law without it" (collapse (let $_env (clauses ((law same ((n Nat)) n n Nat)) ((n-line))) true)))

; Nothing large is computed for a small result.
!(holds "zero shifted by a giant number" (collapse (== (kernel:value shiftLeft (1000000000000 0)) (lit 0))))
!(holds "a number shifted away" (collapse (== (kernel:value shiftRight (1000000000000 5)) (lit 0))))
!(holds "powers of one" (collapse (== (kernel:value pow (1000000000000 1)) (lit 1))))

; The names of another family come to those that are known. Its licence is put in by hand.
!(add-atom &kernel:licences (Licence -7 ite None ((Is cond 12345))))
!(holds "the names of both"
  (collapse (let $env (clauses ((f-clause) (family other ite)) ((id-line) -7))
              (== (kernel:meaning $env f) (known (id))))))
!(answers "a name of the other family" (collapse (let $env (clauses ((f-clause) (family other ite)) ((id-line) -7)) (kernel:meaning $env cond))) 12345)

; ---- The operation has to have the type of the library's. Nat.add is declared here, so
; the test asks for the type of another constant under the laws of addition.
!(holds "addition has the type that the library gives it" (collapse (kernel:do Standard ("Nat" "add"))))
!(answers "another one has not" (collapse (kernel:standard (kernel:name ("Nat" "beq")) ("Nat" "add"))) false)

; ---- Strings. Their parts are only typed, so assumptions do.
!(assume ("Char") 0 (Sort (Succ Zero)))
!(assume ("Char" "ofNat") 0 (Pi (NN) (Const ("Char") ())))
!(assume ("List") 1 (Pi (Sort (Succ (Param 0))) (Sort (Succ (Param 0)))))
!(assume ("List" "nil") 1 (Pi (Sort (Succ (Param 0))) (App (Const ("List") ((Param 0))) 0)))
!(assume ("List" "cons") 1
  (Pi (Sort (Succ (Param 0))) (Pi 0 (Pi (App (Const ("List") ((Param 0))) 1) (App (Const ("List") ((Param 0))) 2)))))
!(assume ("String") 0 (Sort (Succ Zero)))
!(assume ("String" "ofList") 0 (Pi (App (Const ("List") (Zero)) (Const ("Char") ())) (Const ("String") ())))
(= (characters $codes)
   (case $codes
     ((() (App (Const ("List" "nil") (Zero)) (Const ("Char") ())))
      ((cons $c $more)
       (let $rest (characters $more)
         (App (App (App (Const ("List" "cons") (Zero)) (Const ("Char") ())) (App (Const ("Char" "ofNat") ()) (Nat $c))) $rest))))))
(= (spelled $codes) (let $list (characters $codes) (App (Const ("String" "ofList") ()) $list)))
!(holds "a string is its characters"
  (collapse (proves (step (Characters (97 955) (line (spelled (97 955))))) (Str (97 955)) (spelled (97 955)) (Const ("String") ()))))
!(holds "the empty string"
  (collapse (proves (step (Characters () (line (spelled ())))) (Str ()) (spelled ()) (Const ("String") ()))))
!(refused "other characters" (collapse (step (Characters (97 98) (line (spelled (97 99)))))))
!(refused "a code point between the planes" (collapse (step (Characters (55296) (line (spelled (55296)))))))
!(refused "the last of these" (collapse (step (Characters (57343) (line (spelled (57343)))))))
!(holds "the one before" (collapse (let $_i (step (Characters (55295) (line (spelled (55295))))) true)))
!(holds "the one after" (collapse (let $_i (step (Characters (57344) (line (spelled (57344))))) true)))
!(refused "a code point above all" (collapse (step (Characters (1114112) (line (spelled (1114112)))))))
!(holds "the last one" (collapse (let $_i (step (Characters (1114111) (line (spelled (1114111))))) true)))
!(refused "a code point below zero" (collapse (step (Characters (-1) (line (spelled (0)))))))
!(answers "a name for a string"
  (collapse (give "def" ("word") 0 (Const ("String") ()) (spelled (97)))) Accepted)
(= (word-line) (step (Equation (name ("word")) 0 ())))
!(refused "characters on the right side of an equation" (collapse (step (Characters (97) (word-line)))))
!(holds "characters on the left side of one"
  (collapse (proves (step (Characters (97) (step (Symm (word-line))))) (Str (97)) (spelled (97)) (Const ("String") ()))))
!(answers "what its typing rests on"
  (collapse (let* (($h (step (Var 0 (line (Const ("P") ()))))) ($l (line (spelled (97)))) ($k (step (Beta ($h) $l ($h))))
                   ($i (step (Trans (step (Symm $k)) $k))) ((Proved $s $_a $_b $_t) (kernel:line (step (Characters (97) $i)))))
              (size-atom $s))) 1)
!(answers "a name for the type of strings"
  (collapse (give "def" ("Text") 0 (Sort (Succ Zero)) (Const ("String") ()))) Accepted)
!(refused "the characters at another name of the type"
  (collapse (let $i (step (Conv (step (Symm (step (Equation (name ("Text")) 0 ())))) (line (spelled (97)))))
              (step (Characters (97) $i)))))
!(summary literals)
