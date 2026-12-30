; Literals and the operations on them: what licenses an operation, and what does not. The
; export of Numbers.lean, with its proof, gives the type of numbers and simple operations.
!(import! &self "../../../lib/lean_check.metta")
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

; An observed numeral has the canonical type, even when the proof of
; the pending declaration is missing. Inversion supplies no proof.
!(answers "a numeral requires Nat"
   (collapse (kernel:required (known (Nat 18446744073709551616)))) (known (NN)))
!(holds "a numeral is not a Boolean"
   (collapse (kernel:clash 0 (known (Nat 1)) (known (BB)))))
!(answers "no conflict at Nat"
   (collapse (kernel:clash 0 (known (Nat 0)) (known (NN)))) false)
!(refused "a negative integer supplies no numeral inversion"
   (collapse (kernel:inversion (kernel:node (Nat -1)))))

; A large natural occurs in one exact row and is still observable in
; both directions, including after opening a surrounding binder.
(= (wide-identity $n)
   (let* (($id (kernel:node (Nat $n))) ($again (kernel:node (Nat $n)))
          ($other (kernel:node (Nat (+ $n 1))))
          ($after (kernel:open $id ($other))) ((Nat $read) (kernel:form $after))
          ((Nat $next) (kernel:form $other)))
     (and (== $id $again) (and (== $id $after)
       (and (not (== $id $other)) (and (== $read $n) (== $next (+ $n 1))))))))
!(holds "a small literal stays exact at the boundary" (collapse (wide-identity 4294967295)))
!(holds "a number just above the inline boundary survives substitution"
        (collapse (wide-identity 4294967296)))
!(holds "neighboring large literals retain different magnitudes"
        (collapse (wide-identity 36893488147419103232)))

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

; Discharge x : A and A : Type together. The checked type of the
; innermost argument must be the outer argument itself.
(= (at-type $variant)
   (let* (($a (step (Var 0 (line (Sort (Succ Zero)))))) ($x (step (Var 1 $a)))
          ($n (number-line)) ($arg (line (Nat 7))))
     (case $variant
       ((Good (proves (step (Substitute ($x $a) $x ($arg $n))) (Nat 7) (Nat 7) (NN)))
        (Different (step (Substitute ($x $a) $x ($arg (line (BB))))))
        (Unused (step (Substitute ($x $a) $n ($arg (line (BB))))))
        (Outer (step (Substitute ($a) $x ($n))))
        (Order (step (Substitute ($a $x) $x ($n $arg))))
        (Repeat (step (Substitute ($x $x) $x ($arg $arg))))
        (Short (step (Substitute ($x $a) $x ($arg))))
        (Long (step (Substitute ($x $a) $x ($arg $n $n))))))))
!(holds "a substitution in a dependent context" (collapse (at-type Good)))
!(refused "the inner argument has a different type" (collapse (at-type Different)))
!(refused "unused inputs are checked" (collapse (at-type Unused)))
!(refused "a skipped inner binder" (collapse (at-type Outer)))
!(refused "the innermost binder must come first" (collapse (at-type Order)))
!(refused "a repeated binder" (collapse (at-type Repeat)))
!(refused "a missing argument" (collapse (at-type Short)))
!(refused "an extra argument" (collapse (at-type Long)))
!(holds "both endpoints change together"
   (collapse (let $i (step (Substitute ((n-line)) (id-at-n) ((line (Nat 7)))))
               (proves $i (App (id) (Nat 7)) (Nat 7) (NN)))))
!(holds "an actual argument retains its own scope"
   (collapse (let* (($y (step (Var 7 (number-line))))
                    ($i (step (Substitute ((n-line)) (n-line) ($y)))))
                (== (kernel:line $y) (kernel:line $i)))))
!(holds "substitution beneath a binder preserves the variable"
   (collapse (let* (($x (n-line)) ($y (step (Var 1 (number-line))))
                    ($fn (step (Bind Lam $y (number-line) $x)))
                    ($i (step (Substitute ($x) $fn ((line (Nat 7))))))
                    ($k (Lam (NN) (Nat 7))))
                (proves $i $k $k (Pi (NN) (NN))))))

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
; Observing an admitted equation requires the whole left hand side.
(= (rec-nat $element)
   (App (App (App (App (Const ("Nat" "rec") ((Succ Zero))) (Lam (NN) (NN))) (Nat 7))
        (Lam (NN) (Lam (NN) (Nat 9)))) $element))
!(answers "the nullary minor"
   (collapse (kernel:observe (known (rec-nat (Nat 0))))) (known (Nat 7)))
!(answers "the other minor receives the field and the recursive call"
   (collapse (kernel:observe (known (rec-nat (Nat 3))))) (known (Nat 9)))
!(refused "an arbitrary application has no matching equation"
   (collapse (kernel:observe-rule (known (App (Const ("Nat" "rec") ((Succ Zero))) (Nat 0))))))
!(refused "a wrong constructor cannot trigger the recursor"
   (collapse (kernel:observe-rule (known (rec-nat (Const ("Bool" "true") ()))))))

; A failed search is no evidence. An Apart witness refers to checked
; closed lines and to the exact pending family, endpoints and constructor.
(= (nat-eq $x $y)
   (App (App (App (Const ("Eq") ((Succ Zero))) (NN)) $x) $y))
(= (nat-refl $x) (App (App (Const ("Eq" "refl") ((Succ Zero))) (NN)) $x))
(= (against $t $v $message)
   (let* (($name (kernel:name ("pending"))) ($a (known $t)) ($b (known $v))
          ($goal (Value "thm" (Constant $name () $a) $b ()))
          ($_goal (kernel:ask $goal)) ($answer (collapse (kernel:hear $message)))
          ($goal (get-state &kernel:asked)) (true (kernel:do Fresh $name))
          ($_done (change-state! &kernel:asked Nothing)))
     $answer))
; The submitted application has a bad argument below a lambda. The
; proof of the mismatch must identify that very occurrence and scope.
(= (bad-operand $mode)
   (let* (($succ (Const ("Nat" "succ") ())) ($i (line $succ))
          ($n (line (NN))) ($b (line (BB))) ($x (step (Var 0 $b))) ($y (step (Var 1 $b)))
          ($t (Pi (BB) (nat-eq (Nat 1) (Nat 1))))
          ($v (Lam (BB) (nat-refl (App $succ 0))))
          ($d (Domain ($x) (Arg) $i $n)) ($a (Operand $x $b)))
     (case $mode
       ((Matched (against $t $v (Apart $d $a)))
        (NoCall (against $t (Lam (BB) (nat-refl (Nat 1))) (Apart $d $a)))
        (NoPath (against $t $v (Apart (Domain ($x) () $i $n) $a)))
        (OtherSide (against $t $v (Apart (Domain ($x) (Fn) $i $n) $a)))
        (WrongDomain (against $t $v (Apart (Domain ($x) (Arg) $i $b) $a)))
        (WrongType (against $t $v (Apart $d (Operand $x $n))))
        (WrongArgument (against $t $v (Apart $d (Operand $y $b))))
        (WrongScope (against $t $v (Apart (Domain ($y) (Arg) $i $n) $a)))
        (UnusedScope
         (let $z (step (Var 1 (scoped-line (BB))))
           (against $t $v (Apart (Domain ($z) (Arg) $i $n) (Operand $z $b)))))
        (ChangedBinder (against $t (Lam (NN) (nat-refl (App $succ 0))) (Apart $d $a)))
        (DifferentHead
         (against $t (Lam (BB) (nat-refl (App (Lam (BB) (Nat 1)) 0))) (Apart $d $a)))
        (DifferentInput
         (against $t (Lam (BB) (nat-refl (App $succ (Nat 0)))) (Apart $d $a)))
        (ExtraContext
         (against $t $v (Apart (Domain ($y) (Arg) (scoped-line $succ) $n) (Operand $y $b))))
        (OpenOperand
         (against $t (Lam (BB) (nat-refl (App $succ (ff))))
           (Apart (Domain ($y) (Arg) $i $n) (Operand (scoped-line (ff)) $b))))
        (WrongEquation
         (against $t $v (Apart (Domain ($x) (Arg) $i (line (pair-type))) $a)))
        (ForeignEquation
         (against $t $v (Apart (Domain ($y) (Arg) $i (scoped-line (NN))) (Operand $y $b))))
        (ConvertedKind
         (against $t $v (Apart (Domain ($x) (Arg) $i (as-alias "UniverseAlias" $n)) $a)))
        (SameFamily
         (let $z (step (Var 0 $n))
           (against (Pi (NN) (nat-eq (App $succ 0) (App $succ 0))) (Lam (NN) (nat-refl (App $succ 0)))
                    (Apart (Domain ($z) (Arg) $i $n) (Operand $z $n)))))))))
!(answers "a Boolean passed to successor" (bad-operand Matched) Refuted)
!(refused "the call is absent" (bad-operand NoCall))
!(refused "the path ends too early" (bad-operand NoPath))
!(refused "the path selects the function" (bad-operand OtherSide))
!(refused "a mismatched domain equation" (bad-operand WrongDomain))
!(refused "a mismatched operand equation" (bad-operand WrongType))
!(refused "the other variable of the same type" (bad-operand WrongArgument))
!(refused "the occurrence opened in another scope" (bad-operand WrongScope))
!(refused "no mismatch in a genuine reflexivity proof" (bad-operand SameFamily))

(= (exact $n) (Exact (line (Nat $n))))
(= (mismatch) (Apart (exact 2) (exact 3)))
(= (two-three $message)
   (against (nat-eq (Nat 2) (Nat 3)) (nat-refl (Nat 2)) $message))
!(answers "a closed mismatch, no publication" (two-three (mismatch)) Refuted)
!(answers "reflexivity at the other endpoint"
   (against (nat-eq (Nat 2) (Nat 3)) (nat-refl (Nat 3)) (mismatch)) Refuted)
!(refused "the proposed answer alone" (two-three Refuted))
!(refused "swapped references" (two-three (Apart (exact 3) (exact 2))))
!(refused "a different left endpoint" (two-three (Apart (exact 7) (exact 3))))
!(refused "a different right endpoint" (two-three (Apart (exact 2) (exact 7))))
!(refused "an arbitrary numeral in place of a line" (two-three (Apart (Exact 99999999) (exact 3))))
!(refused "a different proof" (against (nat-eq (Nat 2) (Nat 3)) (Nat 2) (mismatch)))
!(refused "a different point of reflexivity"
   (against (nat-eq (Nat 2) (Nat 3)) (nat-refl (Nat 5)) (mismatch)))
!(refused "a different family" (against (NN) (nat-refl (Nat 2)) (mismatch)))
!(refused "the sides agree"
   (against (nat-eq (Nat 2) (Nat 2)) (nat-refl (Nat 2)) (Apart (exact 2) (exact 2))))
(= (local-two)
   (let* (($x (step (Var 0 (line (NN))))) ($a (step (Beta ($x) (line (Nat 2)) ($x)))))
     (step (Trans (step (Symm $a)) $a))))
!(refused "a result with a local assumption" (two-three (Apart (Exact (local-two)) (exact 3))))
; At a shared input, both occurrences of a bound variable are
; replaced by the same typed closed term, even under another binder.
(= (at-two $which)
   (let* (($x (line (Nat 2))) ($y (line (Nat 3)))
          ($t (Pi (NN) (Pi (NN) (nat-eq 1 0))))
          ($v (Lam (NN) (Lam (NN) (nat-refl 1))))
          ($l (AtInputs ($x $y) $x)) ($r (AtInputs ($x $y) $y)))
     (case $which
       ((Different (against $t $v (Apart $l $r)))
        (Swapped (against $t $v (Apart $r $l)))
        (Same (against $t $v (Apart (AtInputs ($x $x) $x) (AtInputs ($x $x) $x))))
        (Mixed (against $t $v (Apart $l (AtInputs ($y $y) $y))))
        (Open (let $z (local-two)
                (against $t $v (Apart (AtInputs ($z $y) $x) (AtInputs ($z $y) $y)))))
        (WrongType (let $z (line (NN))
                     (against $t $v (Apart (AtInputs ($z $y) $x) (AtInputs ($z $y) $y)))))
        (NoLine (against $t $v (Apart $l (AtInputs ($x $y) 99999999))))
        (FirstOpen (against $t $v (Apart (AtInputs ($x $y) (local-two)) $r)))
        (FirstWrong (against $t $v (Apart (AtInputs ($x $y) (line (Nat 7))) $r)))
        (FirstAsAlias (against $t $v (Apart (AtInputs ($x $y) (as-alias "NumberAlias" $x)) $r)))
        (SecondOpen (against $t $v (Apart $l (AtInputs ($x $y) (scoped-line (Nat 3))))))
        (SecondAsAlias (against $t $v (Apart $l (AtInputs ($x $y) (as-alias "NumberAlias" $y)))))
        (InputAsAlias
         (let $z (as-alias "NumberAlias" $x)
           (against $t $v (Apart (AtInputs ($z $y) $x) (AtInputs ($z $y) $y)))))
        (NotEnough (against $t $v (Apart (AtInputs ($x) $x) (AtInputs ($x) $y))))
        (Extra (against $t $v (Apart (AtInputs ($x $y $x) $x) (AtInputs ($x $y $x) $y))))
        (OtherDomain (against $t (Lam (BB) (Lam (NN) (nat-refl 1))) (Apart $l $r)))
        (WrongProof (against $t (Lam (NN) (Lam (NN) (nat-refl (Nat 4)))) (Apart $l $r)))
        (Equal (against (Pi (NN) (Pi (NN) (nat-eq 1 1))) $v (Apart $l $r)))))))
!(answers "a closed input refutes the proposed reflexivity" (at-two Different) Refuted)
!(refused "the observations are in the wrong order" (at-two Swapped))
!(refused "the same observation twice" (at-two Same))
!(refused "observations at different inputs" (at-two Mixed))
!(refused "a local assumption in the input" (at-two Open))
!(refused "a universe in place of a numeral" (at-two WrongType))
!(refused "a missing observation" (at-two NoLine))
!(refused "an unopened binder" (at-two NotEnough))
!(refused "an extra input" (at-two Extra))
!(refused "the lambda has the wrong domain" (at-two OtherDomain))
!(refused "the proof has another point" (at-two WrongProof))
!(refused "a true statement at the same input" (at-two Equal))
(= (bound $key $m $n) (LowerBits (licence $key) (line (Nat $m)) (line (Nat $n))))
(= (against-bound $name $m $n $r $bound)
   (against (nat-eq (nat-application $name $m $n) (Nat $r)) (nat-refl (Nat $r))
            (Apart $bound (exact $r))))
!(answers "a power beyond one word of exponent"
   (against-bound "pow" 2 18446744073709551616 0 (bound pow 2 18446744073709551616)) Refuted)
!(answers "the bound applies to positive shifts"
   (against-bound "shiftLeft" 1 4 15 (bound shiftLeft 1 4)) Refuted)
!(refused "the bound is inclusive"
   (against-bound "pow" 2 4 16 (bound pow 2 4)))
!(refused "the actual number might be larger"
   (against-bound "pow" 3 4 81 (bound pow 3 4)))
!(refused "base one" (against-bound "pow" 1 4 1 (bound pow 1 4)))
!(refused "shift of zero" (against-bound "shiftLeft" 0 4 0 (bound shiftLeft 0 4)))
!(refused "another licence" (against-bound "pow" 2 4 3 (bound add 2 4)))
!(refused "another operation" (against-bound "pow" 2 4 3 (bound shiftLeft 2 4)))
!(refused "another exponent" (against-bound "pow" 2 4 3 (bound pow 2 6)))
!(refused "another base" (against-bound "pow" 2 4 3 (bound pow 3 4)))
!(answers "two lower bounds can overlap"
   (collapse (kernel:disjoint (AtLeastTwoTo 0) (AtLeastTwoTo 3))) false)
!(answers "a lower bound on the right" (collapse (kernel:disjoint 0 (AtLeastTwoTo 0))) true)

(= (zero-constant) (Const ("Nat" "zero") ()))
(= (wrong-result $v $a $b) (Apart (ResultType $v $a) (ClaimedType $b)))
(= (number-in-bool)
   (wrong-result (line (zero-constant)) (line (NN)) (line (BB))))
!(answers "different closed inductive heads"
   (against (BB) (zero-constant) (number-in-bool)) Refuted)
!(refused "the actual expression matters"
   (against (BB) (Nat 0) (number-in-bool)))
!(refused "the claimed type matters"
   (against (NN) (zero-constant) (number-in-bool)))
!(refused "both equations have to start at their respective types"
   (against (BB) (zero-constant)
     (wrong-result (line (zero-constant)) (line (BB)) (line (NN)))))
!(refused "a head equal to itself"
   (against (NN) (zero-constant)
     (wrong-result (line (zero-constant)) (line (NN)) (line (NN)))))
(= (scoped-line $term)
   (let* (($x (step (Var 0 (line (NN))))) ($a (step (Beta ($x) (line $term) ($x)))))
     (step (Trans (step (Symm $a)) $a))))
!(refused "an open candidate line"
   (against (BB) (zero-constant)
     (wrong-result (scoped-line (zero-constant)) (line (NN)) (line (BB)))))
!(refused "an open result-type line"
   (against (BB) (zero-constant)
     (wrong-result (line (zero-constant)) (scoped-line (NN)) (line (BB)))))
!(refused "an open declaration-type line"
   (against (BB) (zero-constant)
     (wrong-result (line (zero-constant)) (line (NN)) (scoped-line (BB)))))
!(holds "distinct numeral endpoints"
   (collapse (kernel:separate (known (NN)) (known (Nat 2)) (known (Nat 1)))))
!(answers "the same numeral twice"
   (collapse (kernel:separate (known (NN)) (known (Nat 2)) (known (Nat 2)))) false)

; Keep one guard at a time under test. An independently well-formed
; equation of the wrong type or a changed declaration cannot substitute.
(= (as-alias $name $i)
   (step (Conv (step (Symm (step (Equation (name ($name)) 0 ())))) $i)))
!(answers "a name for the universe"
  (collapse (give "def" ("UniverseAlias") 0 (Sort (Succ (Succ Zero))) (Sort (Succ Zero)))) Accepted)
!(answers "a name for Nat"
  (collapse (give "def" ("NumberAlias") 0 (Sort (Succ Zero)) (NN))) Accepted)
!(refused "a different term with the same necessary type"
  (against (BB) (App (Const ("Nat" "succ") ()) (zero-constant)) (number-in-bool)))
!(refused "a line converted away from the term's forced type"
  (against (BB) (zero-constant)
    (wrong-result (as-alias "NumberAlias" (line (zero-constant)))
                  (step (Equation (name ("NumberAlias")) 0 ())) (line (BB)))))
!(refused "the actual head is unrelated to the value's type"
  (against (NN) (zero-constant) (wrong-result (line (zero-constant)) (line (BB)) (line (NN)))))
!(refused "an equation from the result type must be at a sort"
  (against (BB) (zero-constant)
    (wrong-result (line (zero-constant)) (as-alias "UniverseAlias" (line (NN))) (line (BB)))))
!(refused "an equation from the declared type must be at a sort"
  (against (BB) (zero-constant)
    (wrong-result (line (zero-constant)) (line (NN)) (as-alias "UniverseAlias" (line (BB))))))
!(refused "the numerical line has a different type"
  (two-three (Apart (Exact (as-alias "NumberAlias" (line (Nat 2)))) (exact 3))))

(= (without-constant $name)
   (let* (($msg (mismatch)) ($fact (kernel:constant (kernel:name ($name))))
          ($_gone (remove-atom &kernel:constants $fact)) ($_forget (change-state! &kernel:numbers false))
          ($result (two-three $msg)) ($_back (kernel:do Add $fact)))
     $result))
!(refused "no stale number declaration" (without-constant "Nat"))
!(refused "no stale equality declaration" (without-constant "Eq"))
!(answers "after restoring the declarations" (two-three (mismatch)) Refuted)
(= (eq-shape $head $a)
   (against (App (App (App $head $a) (Nat 2)) (Nat 3)) (nat-refl (Nat 2)) (mismatch)))
(= (refl-shape $head $a)
   (against (nat-eq (Nat 2) (Nat 3)) (App (App $head $a) (Nat 2)) (mismatch)))
(= (at-one $c) (Const $c ((Succ Zero))))
!(refused "a different comparison carrier" (eq-shape (at-one ("Eq")) (BB)))
!(refused "one more argument of equality" (eq-shape (App (at-one ("Eq")) (NN)) (NN)))
!(refused "a name other than equality" (eq-shape (at-one ("Q")) (NN)))
!(refused "one more universe of equality" (eq-shape (Const ("Eq") ((Succ Zero) Zero)) (NN)))
!(refused "matching universes, both wrong"
   (against (App (App (App (Const ("Eq") (Zero)) (NN)) (Nat 2)) (Nat 3))
            (App (App (Const ("Eq" "refl") (Zero)) (NN)) (Nat 2)) (mismatch)))
!(refused "a different reflexivity carrier" (refl-shape (at-one ("Eq" "refl")) (BB)))
!(refused "one more argument of reflexivity" (refl-shape (App (at-one ("Eq" "refl")) (NN)) (NN)))
!(refused "a different reflexivity head" (refl-shape (at-one ("Eq" "other")) (NN)))
!(refused "a different reflexivity universe" (refl-shape (Const ("Eq" "refl") (Zero)) (NN)))
!(refused "one more reflexivity universe" (refl-shape (Const ("Eq" "refl") ((Succ Zero) Zero)) (NN)))

; A common observer must really have been applied to both endpoints.
; The two functions used here are the identity and the constant three.
(= (convert-observer $f $x $domain)
   (let* (($alias (step (Symm (step (Equation (name ("NumberAlias")) 0 ())))))
          ($plain (line (NN))) ($a (if $domain $alias $plain)) ($b (if $domain $plain $alias))
          ($pi (step (Bind Pi $x $a $b))))
     (step (Conv $pi $f))))
(= (observation-test $change)
   (let* (($x (line (Nat 2))) ($y (line (Nat 3))) ($v (step (Var 0 (line (NN)))))
          ($f (line (Lam (NN) 0))) ($g (line (Lam (NN) (Nat 3))))
          ($fx (step (Beta ($v) $v ($x)))) ($fy (step (Beta ($v) $v ($y))))
          ($gx (step (Beta ($v) $y ($x))))
          ($first (View $f $x $fx)) ($second (View $f $y $fy))
          ($same (nat-eq (Nat 2) (Nat 2))))
     (case $change
       ((Right (two-three (Apart $first $second)))
        (WrongLabel (two-three (Apart $first (View $g $y $fy))))
        (Different (against $same (nat-refl (Nat 2)) (Apart $first (View $g $x $gx))))
        (Disguised (against $same (nat-refl (Nat 2)) (Apart $first (View $f $x $gx))))
        (DisguisedFirst (against $same (nat-refl (Nat 2)) (Apart (View $f $x $gx) $first)))
        (OtherInput (against $same (nat-refl (Nat 2)) (Apart $first (View $f $x $fy))))
        (OtherFirst (against $same (nat-refl (Nat 2)) (Apart (View $f $x $fy) $first)))
        (WrongLine (two-three (Apart $first (View $f $x $fy))))
        (WrongFirst (two-three (Apart (View $f $y $fx) $second)))
        (FirstType (two-three (Apart (View $f (as-alias "NumberAlias" $x) $fx) $second)))
        (SecondType (two-three (Apart $first (View $f (as-alias "NumberAlias" $y) $fy))))
        (OpenInput (two-three (Apart (View $f (scoped-line (Nat 2)) $fx) $second)))
        (OpenSecond (two-three (Apart $first (View $f (scoped-line (Nat 3)) $fy))))
        (AliasedDomain (let $h (convert-observer $f $v true)
                         (two-three (Apart (View $h $x $fx) (View $h $y $fy)))))
        (AliasedCodomain (let $h (convert-observer $f $v false)
                           (two-three (Apart (View $h $x $fx) (View $h $y $fy)))))
        (OpenFunction (let $open (scoped-line (Lam (NN) 0))
                        (two-three (Apart (View $open $x $fx) (View $open $y $fy)))))
        (OtherFunction (two-three (Apart (View $g $x $fx) (View $g $y $fy))))
        (OtherType (let $h (line (Lam (BB) (Nat 3)))
                     (two-three (Apart (View $h $x $fx) (View $h $y $fy)))))))))
!(answers "one typed observer distinguishes two inputs" (observation-test Right) Refuted)
!(refused "the second function reference was changed" (observation-test WrongLabel))
!(refused "two different functions at the same input" (observation-test Different))
!(refused "the second line uses a different function" (observation-test Disguised))
!(refused "the first line uses a different function" (observation-test DisguisedFirst))
!(refused "the second application uses another input" (observation-test OtherInput))
!(refused "the first application uses another input" (observation-test OtherFirst))
!(refused "the second input line proves the first" (observation-test WrongLine))
!(refused "the first input line proves the second" (observation-test WrongFirst))
!(refused "the first input line changed type" (observation-test FirstType))
!(refused "the second input line changed type" (observation-test SecondType))
!(refused "an input depends on an assumption" (observation-test OpenInput))
!(refused "the second input depends on an assumption" (observation-test OpenSecond))
!(refused "the domain was converted after application" (observation-test AliasedDomain))
!(refused "the codomain was converted after application" (observation-test AliasedCodomain))
!(refused "the observer depends on an assumption" (observation-test OpenFunction))
!(refused "neither line uses the proposed function" (observation-test OtherFunction))
!(refused "another domain cannot observe the carrier" (observation-test OtherType))
(= (alias-refl $a)
   (let* (($t (App (App (App (at-one ("Eq")) $a) (Nat 2)) (Nat 3)))
          ($v (App (App (at-one ("Eq" "refl")) $a) (Nat 2)))
          ($x (Exact (as-alias "NumberAlias" (line (Nat 2)))))
          ($y (Exact (as-alias "NumberAlias" (line (Nat 3))))))
     (against $t $v (Apart $x $y))))
!(refused "direct numerical measurements require Nat" (alias-refl (Const ("NumberAlias") ())))

; Negativity cannot be evaded by transporting the domain across a
; reflexive equality. Keep the actual declaration and its recursor
; equation from Numbers. A changed endpoint or recursor blocks this test.
(= (transport $rec $n)
   (let* (($a (known (NN))) ($x (known (Nat 2))) ($y (known (Nat $n)))
          ($proof (known (nat-refl (Nat 2)))) ($univ (known (Sort (Succ Zero))))
          ($family (kernel:node (Local 0 $univ))) ($base (kernel:node (Pi $family $a)))
          ($motive (known (Lam (NN) (Lam (nat-eq (Nat 2) 0) (Sort (Succ Zero)))))))
     (kernel:negative-cast 0 (kernel:name $rec) ($proof $y $base $motive $x $a))))
!(holds "transport at reflexivity has the same negative occurrence" (collapse (transport ("Eq" "rec") 2)))
!(refused "the endpoints differ" (collapse (transport ("Eq" "rec") 3)))
!(refused "another recursor does not license this cast" (collapse (transport ("Nat" "rec") 2)))

; Vary just the metadata returned by the inductive lookup. Even with
; the same constant types a different family does not give the cast.
(= (changed-family $which)
   (let* (($eq (kernel:library Eq)) ($other (kernel:library Nat))
          ($original (kernel:inductive $eq))
          ((Inductive $eq (Says ($eq) 2 1 0 $rec $info) $ks) $original)
          ($shape (case $which
                    ((Owner (Says ($other) 2 1 0 $rec $info))
                     (Block (Says ($eq $other) 2 1 0 $rec $info))
                     (Parameters (Says ($eq) 1 1 0 $rec $info))
                     (Indices (Says ($eq) 2 2 0 $rec $info))
                     (Nested (Says ($eq) 2 1 1 $rec $info)))))
          ($replacement (Inductive $eq $shape $ks))
          ($_lost (remove-atom &kernel:inductives $original)) ($_new (kernel:do Add $replacement))
          ($r (collapse (transport ("Eq" "rec") 2)))
          ($_removed (remove-atom &kernel:inductives $replacement)) ($_restore (kernel:do Add $original)))
     $r))
!(answers "the equality family names itself" (collapse (changed-family Owner)) ())
!(answers "the equality family stands alone" (collapse (changed-family Block)) ())
!(answers "equality needs two parameters" (collapse (changed-family Parameters)) ())
!(answers "equality needs one index" (collapse (changed-family Indices)) ())
!(answers "equality has no nested family" (collapse (changed-family Nested)) ())

!(answers "a historical family with a field has no K"
   (collapse (kernel:no-rebuild false 2 3)) true)
!(answers "a nullary constructor can permit K" (collapse (kernel:no-rebuild false 2 2)) false)
!(answers "an explicit K permission survives"
   (collapse (kernel:no-rebuild (Features false true false false true) 2 3)) false)
!(answers "projection can supply a field"
   (collapse (kernel:no-rebuild (Features false false true false true) 2 3)) false)

; One head step against a variable and a constructor, respectively.
(= (rec-on $args)
   (let* (($x (kernel:node (Local 0 (known (NN))))) ($r (kernel:name ("Nat" "rec"))))
     (kernel:neutral-major $r (cons $x $args))))
!(holds "an open Nat recursor stays stuck" (collapse (rec-on (m1 m2 motive))))
!(refused "an extra argument is not a major" (collapse (rec-on (x m1 m2 motive))))
(= (nat-branch $major)
   (known (App (App (App (App (at-one ("Nat" "rec")) (Lam (NN) (NN))) (Nat 2))
                   (Lam (NN) (Lam (NN) 0))) $major)))
!(answers "the zero equation selects its minor" (collapse (kernel:observe-rule (nat-branch (Nat 0)))) (known (Nat 2)))
!(refused "a constructor from another family" (collapse (kernel:observe-rule (nat-branch (Const ("Bool" "true") ())))))
(= (stuck-cast $n)
   (let* (($a (known (NN))) ($x (known (Nat 0))) ($y (known (Nat $n)))
          ($p (kernel:node (Local 0 (known (nat-eq (Nat 0) (Nat $n))))))
          ($m (known (Lam (NN) (Lam (nat-eq (Nat 0) 0) (NN))))))
     (kernel:blocked-cast (kernel:name ("Eq" "rec")) ($p $y $x $m $x $a))))
!(holds "a nonreflexive index blocks K" (collapse (stuck-cast 1)))
!(answers "a repeated index permits K" (collapse (stuck-cast 0)) false)
!(refused "a numeral at an unrelated type cannot separate arguments"
  (collapse (kernel:separate-data (known (BB)) (known (Nat 1)) (known (Nat 0)))))

(= (under-two-binders $i $j)
   (let* (($t (known (Pi (NN) (Pi (NN) (nat-eq $i $j)))))
          ($v (known (Lam (NN) (Lam (NN) (nat-refl $i))))))
     (kernel:clash 0 $v $t)))
!(holds "the outer and inner data variables differ" (collapse (under-two-binders 1 0)))
!(answers "a repeated data variable is consistent" (collapse (under-two-binders 1 1)) false)
(= (cast-without-family)
   (let* (($decl (kernel:constant (kernel:library Eq))) ($_drop (remove-atom &kernel:constants $decl))
          ($found (collapse (transport ("Eq" "rec") 2))) ($_restore (kernel:do Add $decl)))
     $found))
!(answers "the recursor name alone is no authority" (collapse (cast-without-family)) ())

(= (tt) (Const ("Bool" "true") ()))
(= (ff) (Const ("Bool" "false") ()))
(= (both-branches $motive $first $second $carrier $selector $expected)
   (let* (($m (known (App (App (App (at-one ("Bool" "rec")) $motive) $first) $second)))
          ($z (kernel:node (Local 0 (known $selector)))) ($x (kernel:node (App $m $z))))
     (let true (kernel:elim-apart (known $carrier) $x (known $expected)) true)))
(= (at-bool) (Lam (BB) (BB)))
!(holds "both branches yield a different constructor"
  (collapse (both-branches (at-bool) (ff) (ff) (BB) (BB) (tt))))
!(refused "the first branch may produce the claimed result"
  (collapse (both-branches (at-bool) (tt) (ff) (BB) (BB) (tt))))
!(refused "the last branch may produce the claimed result"
  (collapse (both-branches (at-bool) (ff) (tt) (BB) (BB) (tt))))
!(refused "the cases require the actual motive"
  (collapse (both-branches (Lam (BB) (NN)) (ff) (ff) (BB) (BB) (tt))))
!(refused "the carrier must match"
  (collapse (both-branches (at-bool) (ff) (ff) (NN) (BB) (tt))))
!(refused "the selector must inhabit the enumeration"
  (collapse (both-branches (at-bool) (ff) (ff) (BB) (NN) (tt))))
!(refused "the result must actually be a constructor of that type"
  (collapse (both-branches (at-bool) (ff) (ff) (BB) (BB) (Const ("Nat" "zero") ()))))
(= (remove-branch)
   (let* (($r (kernel:name ("Bool" "rec"))) ($k (kernel:name ("Bool" "true")))
          ($eq (kernel:equation $r $k)) ($_hide (remove-atom &kernel:equations $eq))
          ($found (collapse (both-branches (at-bool) (ff) (ff) (BB) (BB) (tt))))
          ($_restore (kernel:do Add $eq)))
     $found))
!(answers "a missing equation blocks case analysis" (collapse (remove-branch)) ())
!(holds "the branch is available again"
  (collapse (both-branches (at-bool) (ff) (ff) (BB) (BB) (tt))))
!(holds "different inductive heads under a binder"
  (collapse (kernel:apart (known (Pi (NN) (nat-eq 0 0))) (known (Pi (NN) (BB))))))
!(answers "opening two binders preserves the same variable"
  (collapse (kernel:apart (known (Pi (NN) (nat-eq 0 0))) (known (Pi (NN) (nat-eq 0 0))))) false)

; The left side of each equation must be the actual endpoint. Only
; additions with the very same base justify cancellation, and both
; offsets must be obtained at Nat.
(= (plus $m $n) (nat-application "add" $m $n))
(= (right-offset $m $n) (Offset (licence add) (line (plus $m $n)) (line (Nat $n))))
(= (cancel $x $y $i $j)
   (against (nat-eq $x $y) (nat-refl $x) (Apart $i $j)))
(= (left-offset $i)
   (cancel (plus 5 1) (plus 5 2) $i (right-offset 5 2)))
!(answers "distinct offsets of the same term" (left-offset (right-offset 5 1)) Refuted)
!(refused "the offsets agree"
  (cancel (plus 5 1) (plus 5 1) (right-offset 5 1) (right-offset 5 1)))
!(refused "different bases can make up for the offset"
  (cancel (plus 5 1) (plus 4 2) (right-offset 5 1) (right-offset 4 2)))
!(refused "a stale first equation" (left-offset (right-offset 5 3)))
!(refused "a stale second equation"
  (cancel (plus 5 1) (plus 5 1) (right-offset 5 1) (right-offset 5 2)))
!(refused "the argument and the numeral line differ"
  (left-offset (Offset (licence add) (line (plus 5 1)) (line (Nat 3)))))
!(refused "a local offset cannot be used"
  (left-offset (Offset (licence add) (line (plus 5 1)) (scoped-line (Nat 1)))))
!(refused "a local result cannot be used"
  (left-offset (Offset (licence add) (scoped-line (plus 5 1)) (line (Nat 1)))))
!(refused "the endpoint is typed at an alias"
  (left-offset (Offset (licence add) (as-alias "NumberAlias" (line (plus 5 1))) (line (Nat 1)))))
!(refused "the two licences must agree"
  (left-offset (Offset (licence mul) (line (plus 5 1)) (line (Nat 1)))))
(= (claim-add $license)
  (cancel (plus 5 1) (plus 5 2)
    (Offset $license (line (plus 5 1)) (line (Nat 1)))
    (Offset $license (line (plus 5 2)) (line (Nat 2)))))
!(refused "multiplication does not license addition" (claim-add (licence mul)))
!(refused "a typed line is not a licence" (claim-add (line (Nat 7))))
!(refused "a forged licence" (claim-add 999999999))
!(refused "a different operation cannot cancel"
  (cancel (nat-application "mul" 0 1) (nat-application "mul" 0 2)
    (Offset (licence add) (line (nat-application "mul" 0 1)) (line (Nat 1)))
    (Offset (licence add) (line (nat-application "mul" 0 2)) (line (Nat 2)))))

; A zero increment tests the boundary of the iteration rule. Two
; different definitions compute the same function. Their ordinary
; beta equations remain valid even after interchanging the names,
; so the rule must check each occurrence of its fixed function.
(= (id-fn) (Pi (NN) (Pi (NN) (NN))))
(= (id-body) (Lam (NN) (Lam (NN) 0)))
!(answers "a binary identity" (collapse (give "def" ("G") 0 (id-fn) (id-body))) Accepted)
!(answers "a second binary identity" (collapse (give "def" ("H") 0 (id-fn) (id-body))) Accepted)
(= (id-symbol $c) (if (== $c Anonymous) (line (id-body)) (line (Const ($c) ()))))
(= (var-nat $n) (step (Var $n (line (NN)))))
(= (id-delta $name $n $x)
   (let* (($u (var-nat 2)) ($v (var-nat 3)) ($beta (step (Beta ($v $u) $v ($x $n)))))
     (if (== $name Anonymous) $beta
         (let* (($fn (step (Equation (name ($name)) 0 ())))
                ($open (step (App (step (App $fn $n)) $x))))
           (step (Trans $open $beta))))))
(= (id-base $name $x)
   (let* (($add (step (App (line (Const ("Nat" "add") ())) $x)))
          ($change (step (App $add (step (Successor 0)))))
          ($zero (step (Trans $change (car-atom (roles add)))))
          ($left (id-delta $name (line (Nat 0)) $x)))
     (step (Trans $left (step (Symm $zero))))))
(= (id-step $name $x $m $outer $inner)
   (let* (($next (step (App (line (Const ("Nat" "succ") ())) $m)))
          ($lhs (id-delta $name $next $x))
          ($arg (step (App (step (App (id-symbol $inner) $m)) $x)))
          ($rhs (step (Trans (id-delta $outer $m $arg) (id-delta $inner $m $x)))))
     (step (Trans $lhs (step (Symm $rhs))))))
(= (iterate $f $u $v $outer $inner $law $amount)
   (let* (($x (var-nat 0)) ($m (var-nat 1)) ($name (if (== $f Anonymous) Anonymous "G"))
          ($a (id-base $name $x)) ($b (id-step $name (if $u $x $m) (if $v $m $x) $outer $inner)))
     (step (IterAdd $amount (licence $law) (id-symbol $f) $a $b (line (Nat 3)) (line (Nat 7))))))
!(holds "a checked zero increment"
   (collapse (proves (iterate "G" true true "G" "G" add 0)
     (App (App (Const ("G") ()) (Nat 3)) (Nat 7)) (Nat 7) (NN))))
!(holds "a binary lambda with the same two open proofs"
   (collapse (proves (iterate Anonymous true true Anonymous Anonymous add 0)
     (App (App (id-body) (Nat 3)) (Nat 7)) (Nat 7) (NN))))
!(refused "a lambda in the step for a different function"
   (collapse (iterate "G" true true Anonymous "G" add 0)))
!(refused "the fixed function differs" (collapse (iterate "H" true true "G" "G" add 0)))
!(refused "a changed inner call" (collapse (iterate "G" true true "G" "H" add 0)))
!(refused "a changed outer call" (collapse (iterate "G" true true "H" "G" add 0)))
!(refused "swapped variables" (collapse (iterate "G" false false "G" "G" add 0)))
!(refused "a repeated variable" (collapse (iterate "G" true false "G" "G" add 0)))
!(refused "a different family" (collapse (iterate "G" true true "G" "G" sub 0)))
!(refused "a changed result" (collapse (iterate "G" true true "G" "G" add 1)))
; Isolate the premise matcher. These terms describe judgments,
; never insert them as proof lines. The tests above exercise the
; complete rule using checked derivations for all three premises.
(= (translation-shape $change)
   (let* (($nat (known (NN))) ($bool (known (BB))) ($g (known (id-body)))
          ($u (if (== $change Unordered) 2 (if (== $change Coincident) 1 0))) ($v 1)
          ($x (kernel:node (Local (if (== $change SeedLevel) 3 $u) (if (== $change SeedType) $bool $nat))))
          ($m (kernel:node (Local (if (== $change StepLevel) 3 $v) (if (== $change StepType) $bool $nat))))
          ($arg (if (== $change SeedLeft) $m $x))
          ($fn (Proved (if (== $change Open) ((Free $u $x)) ()) $g $g
                       (if (== $change FunctionType) $nat (known (id-fn)))))
          ($zero (kernel:node (Nat 0))) ($shift (if (== $change Addend) $m $x))
          ($base (Proved ((Free $u $x)) (kernel:app-two $g $zero $arg)
                         (kernel:app-two (kernel:meaning () Nat.add) $shift $zero)
                         (if (== $change BaseResult) $bool $nat)))
          ($scope ((Free $v $m) (Free (if (== $change OldLevel) 4 $u) (if (== $change OldVariable) $m $x))))
          ($next (kernel:node (App (kernel:meaning () Nat.succ) $m)))
          ($left (kernel:app-two $g (if (== $change NoSucc) $m $next) $x))
          ($right (kernel:app-two $g $m (kernel:app-two $g $m $x)))
          ($step (Proved $scope $left $right (if (== $change StepResult) $bool $nat))))
     (kernel:translation $nat $fn $base $step)))
!(answers "the two open laws use the same local" (collapse (translation-shape AsWritten))
          (Translation (known (id-body)) 0))
!(refused "the iterated function must be closed" (collapse (translation-shape Open)))
!(refused "the function must be binary on naturals" (collapse (translation-shape FunctionType)))
!(refused "wrong base type" (collapse (translation-shape BaseResult)))
!(refused "the seed variable comes from its own level" (collapse (translation-shape SeedLevel)))
!(refused "the seed input has type Nat" (collapse (translation-shape SeedType)))
!(refused "the base application must use the seed" (collapse (translation-shape SeedLeft)))
!(refused "the offset must translate that same input" (collapse (translation-shape Addend)))
!(refused "the step shares the seed level" (collapse (translation-shape OldLevel)))
!(refused "the step shares the seed variable" (collapse (translation-shape OldVariable)))
!(refused "the step variable comes from its own level" (collapse (translation-shape StepLevel)))
!(refused "the step input has type Nat" (collapse (translation-shape StepType)))
!(refused "the step is at the successor" (collapse (translation-shape NoSucc)))
!(refused "wrong step type" (collapse (translation-shape StepResult)))
!(refused "the step is inside the seed scope" (collapse (translation-shape Unordered)))
!(refused "the two locals need distinct levels" (collapse (translation-shape Coincident)))
!(answers "a translated result includes both the seed and increment"
  (collapse (kernel:translated-numeral 5 3 4 48)) (known (Nat 53)))
!(refused "a wrong increment with the right bit length" (collapse (kernel:translated-numeral 5 3 4 49)))
!(answers "the exact requested width" (collapse (kernel:shift-at-width 3 4 6)) 48)
!(answers "a smaller width produces no numeral" (collapse (kernel:shift-at-width 3 4 5)) OtherWidth)
!(answers "a larger width produces no numeral" (collapse (kernel:shift-at-width 3 4 7)) OtherWidth)
!(answers "a symbolic offset has no bit length" (collapse (catch (kernel:checked-offset 1 2 four))) false)
!(answers "a width diagnostic is not a numeral" (collapse (catch (kernel:checked-offset 1 2 OtherWidth))) false)
!(holds "nineteen doublings" (collapse (kernel:checked-offset 3 19 1572864)))
!(answers "a changed exponent" (collapse (kernel:checked-offset 3 18 1572864)) false)
!(answers "a changed low bit" (collapse (kernel:checked-offset 3 19 1572865)) false)
!(answers "a huge exponent and tiny claim" (collapse (kernel:checked-offset 1 18446744073709551616 1)) false)
!(answers "a negative offset is impossible" (collapse (kernel:checked-offset 1 2 -4)) false)

; A reserved name may have no equation of its own. An alternative
; literal computation is a reason for caution in that case, never
; an additional law for evaluating a term.
!(answers "a matching sum could be reduced" (collapse (kernel:literal-disagrees "add" 7 9 16)) false)
!(answers "a natural addition cannot wrap" (collapse (kernel:literal-disagrees "add" 18446744073709551615 1 0)) true)
!(answers "subtraction uses the subtrahend" (collapse (kernel:literal-disagrees "sub" 7 3 4)) false)
!(answers "the minuend is not the difference" (collapse (kernel:literal-disagrees "sub" 7 3 7)) true)
!(answers "the equal endpoint" (collapse (kernel:literal-disagrees "sub" 3 3 0)) false)
!(answers "truncated subtraction" (collapse (kernel:literal-disagrees "sub" 7 9 0)) false)
!(answers "negative subtraction does not wrap" (collapse (kernel:literal-disagrees "sub" 0 1 18446744073709551615)) true)
!(answers "left shift past a word" (collapse (kernel:literal-disagrees "shiftLeft" 1 64 18446744073709551616)) false)
!(answers "a positive shift is not zero" (collapse (kernel:literal-disagrees "shiftLeft" 1 4294967295 0)) true)
!(answers "zero shifted remains zero" (collapse (kernel:literal-disagrees "shiftLeft" 0 4294967296 0)) false)
!(answers "exponent just inside the count domain" (collapse (kernel:literal-disagrees "pow" 1 4294967295 1)) false)
!(answers "zero base outside the count domain" (collapse (kernel:literal-disagrees "pow" 0 4294967296 0)) true)
!(answers "zero to zero is one" (collapse (kernel:literal-disagrees "pow" 0 0 1)) false)
!(answers "a positive power is positive" (collapse (kernel:literal-disagrees "pow" 5 88 0)) true)
!(refused "absence of an observation is not a mismatch" (collapse (kernel:literal-disagrees "other" 5 88 0)))
!(refused "an actual add equation takes precedence"
   (collapse (kernel:opaque-comparison (known (NN)) (known (App (Const ("Nat" "add") ()) (Nat 1))) (known (Nat 2)) 0)))

; A neutral projection can return a function. Its argument matters,
; including under an abstraction, but only in the actual context.
(= (function-field) (Pi (NN) (NN)))
(= (pair-type)
   (App (App (Const ("PProd") ((IMax (Succ Zero) (Succ Zero)) (Succ Zero))) (function-field)) (NN)))
(= (call-field $n) (App (Proj ("PProd") 0 0) (Nat $n)))
(= (compare-calls $mode)
   (let* (($t (line (pair-type))) ($x (step (Var 0 $t))) ($y (step (Var 1 $t)))
          ($k (line (function-field))) ($f (step (Field 0 $t $x () $k)))
          ($u (line (Nat 1))) ($v (line (Nat 2)))
          ($p (step (App $f $u))) ($q (step (App $f $v)))
          ($body (nat-eq (call-field 1) (call-field 2))) ($a (Pi (pair-type) $body))
          ($b (Lam (pair-type) (nat-refl (call-field 1))))
          ($left (At ($x) $p $u)) ($right (At ($x) $q $v)) ($data (Apart $left $right)))
     (case $mode
       ((Right (against $a $b $data))
        (Same (against (Pi (pair-type) (nat-eq (call-field 1) (call-field 1))) $b (Apart $left $left)))
        (Stale (against (Pi (pair-type) (nat-eq (call-field 1) (call-field 1))) $b $data))
        (OtherTerm (against $a (Lam (pair-type) (nat-refl (call-field 3))) $data))
        (OtherBinder (against $a (Lam (NN) (nat-refl (call-field 1))) $data))
        (OtherArgument (against $a $b (Apart $left (At ($x) $q $u))))
        (OtherScope (against $a $b (Apart (At ($y) $p $u) (At ($y) $q $v))))
        (DifferentScopes (against $a $b (Apart $left (At ($y) $q $v))))
        (Shadow (let* (($z (step (Var 1 (scoped-line (pair-type)))))
                        ($h (step (Field 0 $t $z () $k))))
                  (against $a $b (Apart (At ($z) (step (App $h $u)) $u)
                                         (At ($z) (step (App $h $v)) $v)))))
        (WrongPi (against (Pi (NN) $body) $b $data))
        (OpenResult (against $a $b (Apart $left (At ($x) (as-alias "NumberAlias" $q) $v))))
        (DifferentOperand (against $a $b (Apart $left (At ($x) $q (line (Nat 7))))))
        (OtherInputType (against $a $b (Apart $left (At ($x) $q (as-alias "NumberAlias" $v)))))
        (EscapingInput (against $a $b (Apart $left (At ($x) $q (scoped-line (Nat 2))))))
        (Repeated (against $a $b (Apart (At ($x $x) $p $u) (At ($x $x) $q $v))))))))
!(answers "a neutral function at different numerals" (compare-calls Right) Refuted)
!(refused "the same projection and argument" (compare-calls Same))
!(refused "a stale application" (compare-calls Stale))
!(refused "another reflexivity term" (compare-calls OtherTerm))
!(refused "an abstraction at a different type" (compare-calls OtherBinder))
!(refused "the wrong argument line" (compare-calls OtherArgument))
!(refused "an unrelated local variable" (compare-calls OtherScope))
!(refused "two different opening contexts" (compare-calls DifferentScopes))
!(refused "the same variable twice" (compare-calls Repeated))

; A saturated eliminator may itself have a function result. Only the
; actual major matters. A trailing variable cannot block a constructor.
(= (application-head $which)
   (let* (($nat (known (NN))) ($x (kernel:node (Local 0 $nat))) ($z (known (Nat 0)))
          ($motive (Lam (NN) (function-field))) ($base (Lam (NN) 0))
          ($step (Lam (NN) (Lam (function-field) 0)))
          ($f (known (App (App (App (at-one ("Nat" "rec")) $motive) $base) $step)))
          ($stuck (kernel:node (App $f $x))) ($closed (kernel:node (App $f $z)))
          ($arg (kernel:node (App $stuck $z)))
          ($e (case $which
                ((Partial $f) (Major $stuck) (Applied $arg)
                 (Nested (kernel:node (App $f $arg)))
                 (Wrong (kernel:node (App $closed $x))) (Redex $closed)))))
     (let true (kernel:blocked $e) true)))
!(holds "a neutral major" (collapse (application-head Major)))
!(holds "a neutral eliminator returning a function" (collapse (application-head Applied)))
!(holds "a nested neutral eliminator" (collapse (application-head Nested)))
!(refused "the eliminator lacks a major" (collapse (application-head Partial)))
!(refused "a numeral can expose a constructor" (collapse (application-head Redex)))
!(refused "the last argument is not the major" (collapse (application-head Wrong)))
!(holds "the mixed subcalls are genuine open equations"
   (collapse (let* (($x (var-nat 0)) ($m (var-nat 1))
                    ($_outer (id-step $x $m "H" "G")) ($_inner (id-step $x $m "G" "H"))
                    ($_swap (id-step $m $x "G" "G")) ($_same (id-step $x $x "G" "G")))
               true)))
!(refused "the binder's type brings another assumption" (bad-operand UnusedScope))
!(refused "the actual lambda domain changed" (bad-operand ChangedBinder))
!(refused "the call is to a different function" (bad-operand DifferentHead))
!(refused "a correct operand in the actual body" (bad-operand DifferentInput))
!(refused "the function requires another local" (bad-operand ExtraContext))
!(refused "the operand requires another local" (bad-operand OpenOperand))
!(refused "the requested equation starts elsewhere" (bad-operand WrongEquation))
!(refused "the family equation requires another local" (bad-operand ForeignEquation))
!(refused "the family equation must have a sort" (bad-operand ConvertedKind))
!(refused "the left observation retains a variable" (at-two FirstOpen))
!(refused "the first observation changes the endpoint" (at-two FirstWrong))
!(refused "the first observed type changed" (at-two FirstAsAlias))
!(refused "the right observation retains a variable" (at-two SecondOpen))
!(refused "the second observed type changed" (at-two SecondAsAlias))
!(refused "an input is typed at an alias" (at-two InputAsAlias))
!(refused "the opened field retains another assumption" (compare-calls Shadow))
!(refused "the actual product domain changed" (compare-calls WrongPi))
!(refused "the observed field result has another type" (compare-calls OpenResult))
!(refused "different numerals at a substituted argument" (compare-calls DifferentOperand))
!(refused "the argument is at an alias" (compare-calls OtherInputType))
!(refused "the argument cannot escape its context" (compare-calls EscapingInput))
(= (doubled-domain)
   (let* (($succ (Const ("Nat" "succ") ())) ($i (line $succ))
          ($n (line (NN))) ($b (line (BB))) ($x (step (Var 0 $b)))
          ($t (Pi (BB) (Pi (BB) (nat-eq (Nat 1) (Nat 1)))))
          ($v (Lam (BB) (Lam (BB) (nat-refl (App $succ 0))))))
     (against $t $v (Apart (Domain ($x $x) (Arg) $i $n) (Operand $x $b)))))
!(refused "the domain path merges two actual binders" (doubled-domain))
(= (doubled-field)
   (let* (($t (line (pair-type))) ($x (step (Var 0 $t)))
          ($f (step (Field 0 $t $x () (line (function-field)))))
          ($u (line (Nat 1))) ($v (line (Nat 2)))
          ($p (step (App $f $u))) ($q (step (App $f $v)))
          ($a (Pi (pair-type) (Pi (pair-type) (nat-eq (call-field 1) (call-field 2)))))
          ($b (Lam (pair-type) (Lam (pair-type) (nat-refl (call-field 1))))))
     (against $a $b (Apart (At ($x $x) $p $u) (At ($x $x) $q $v)))))
!(refused "the field path merges two actual binders" (doubled-field))
(= (other-field)
   (let* (($fn (Pi (BB) (BB)))
          ($pair (App (App (Const ("PProd") ((IMax (Succ Zero) (Succ Zero)) (Succ Zero))) $fn) (BB)))
          ($t (line $pair)) ($x (step (Var 0 $t))) ($f (step (Field 0 $t $x () (line $fn))))
          ($u (line (tt))) ($v (line (ff))) ($p (step (App $f $u))) ($q (step (App $f $v)))
          ($l (App (Proj ("PProd") 0 0) (tt))) ($r (App (Proj ("PProd") 0 0) (ff)))
          ($a (Pi $pair (App (App (App (at-one ("Eq")) (BB)) $l) $r)))
          ($b (Lam $pair (App (App (at-one ("Eq" "refl")) (BB)) $l))))
     (against $a $b (Apart (At ($x) $p $u) (At ($x) $q $v)))))
!(refused "an observation at Bool is not the Nat argument rule" (other-field))

; Present a single raw premise at the projection boundary. The
; checker still has to see the owner, arity, neutral major and scope.
(= (field-observation $field $neutral $scope)
   (let* (($owner (kernel:name ("PProd"))) ($a (known (pair-type)))
          ($x (kernel:node (Local 0 $a))) ($major (if $neutral $x (known (Nat 0))))
          ($p (kernel:do (FieldOf $owner $major) $field)) ($arg (known (Nat 7)))
          ($e (kernel:node (App $p $arg))) ($type (known (NN))) ($u (line (Nat 7)))
          ($record (Line -280 ((Free 0 $x)) $e $e $type))
          ($_put (add-atom &kernel:lines $record))
          ($result (collapse (kernel:applied-projection (if $scope ((Free 0 $x)) ()) $type $e -280 $u)))
          ($_drop (remove-atom &kernel:lines $record)))
     (== $result ((Observed (kernel:node (Proj $owner $field)) $arg)))))
!(answers "a neutral applied field" (collapse (field-observation 0 true true)) true)
!(answers "a field at the arity" (collapse (field-observation 2 true true)) false)
!(answers "a concrete major" (collapse (field-observation 0 false true)) false)
!(answers "the projection's scope is required" (collapse (field-observation 0 true false)) false)
; A second name with an equation at reflexivity cannot supply
; computation for Eq.rec. The family header is checked independently.
(= (other-equality)
   (let* (($c (kernel:name ("Eq" "run"))) ($eq (kernel:library Eq)) ($k (kernel:only-constructor $eq))
          ($rule (Equation $c $k () 0 0 0)) ($_put (kernel:do Add $rule))
          ($answer (collapse (kernel:equality-eliminator $c)))
          ($_undo (remove-atom &kernel:equations $rule)))
     $answer))
!(refused "a copy of a rule on the wrong recursor" (other-equality))
(= (other-member)
   (let* (($s (kernel:library Eq)) ($original (kernel:inductive $s))
          ((Inductive $_s (Says $_cs $np $ni $nn $rec $info) $ks) $original)
          ($altered (Inductive $s (Says ($s (kernel:library Nat)) $np $ni $nn $rec $info) $ks))
          ($_out (remove-atom &kernel:inductives $original)) ($_new (kernel:do Add $altered))
          ($answer (collapse (kernel:equality-eliminator (kernel:pair $s "rec"))))
          ($_undo (remove-atom &kernel:inductives $altered)) ($_back (kernel:do Add $original)))
     $answer))
!(refused "Eq is not one member of a larger group" (other-member))
!(refused "the endpoints alone cannot block a different eliminator"
  (collapse (let* (($x (known (Nat 0))) ($y (known (Nat 1))) ($a (known (NN))))
              (kernel:blocked-cast (kernel:name ("Bool" "rec")) ($x $y $x $a $x $a)))))
!(refused "the second licence must agree too"
   (cancel (plus 5 1) (plus 5 2) (right-offset 5 1)
      (Offset (licence mul) (line (plus 5 2)) (line (Nat 2)))))
(= (alias-offset $a $n)
   (let* (($sum (known (plus 5 $n))) ($arg (known (Nat $n)))
          ($id (- -2000 $n)) ($j (- -2100 $n))
          ($one (Line $id () $sum $sum $a)) ($two (Line $j () $arg $arg $a))
          ($_a (add-atom &kernel:lines $one)) ($_b (add-atom &kernel:lines $two)))
     (Offset (licence add) $id $j)))
!(refused "arithmetic cancellation at a different carrier"
   (collapse (let* (($a (known (BB))) ($i (alias-offset $a 1)) ($j (alias-offset $a 2)))
               (kernel:distinguish $a (known (plus 5 1)) (known (plus 5 2)) $i $j))))

(= (changed-carrier)
   (let* (($a (known (BB))) ($c (kernel:library Nat.add)) ($old (kernel:constant $c))
          ($equation (kernel:equation $c 0)) ($new (Constant $c () (kernel:node (Pi $a (kernel:node (Pi $a $a))))))
          ($_out (remove-atom &kernel:constants $old)) ($_eq (remove-atom &kernel:equations $equation))
          ($_new (kernel:do Add $new)) ($op (known (plus 1 2))) ($r (known (Nat 4)))
          ($eq (kernel:apply (known (at-one ("Eq"))) ($r $op $a)))
          ($proof (kernel:apply (known (at-one ("Eq" "refl"))) ($r $a)))
          ($answer (collapse (kernel:unequal-literals $proof $eq)))
          ($_undo (remove-atom &kernel:constants $new))
          ($_restore (kernel:each Add ($old $equation))))
     $answer))
!(refused "the equality itself must compare naturals" (changed-carrier))
; The identity on X cannot return a Bool for all types X. Its
; instance at Nat already separates the two types. The instance
; at Bool alone shows no difference.
(= (returned-argument $mode)
   (let* (($n (line (NN))) ($b (line (BB))) ($u (Sort (Succ Zero)))
          ($t (Pi $u (Pi 0 (BB)))) ($v (Lam $u (Lam 0 0)))
          ($l (Fiber ($n) $n)) ($r (Fiber ($n) $b)))
     (case $mode
       ((Other (against $t $v (Apart $l $r)))
        (Same (against $t $v (Apart (Fiber ($b) $b) (Fiber ($b) $b))))
        (DifferentInputs (against $t $v (Apart $l (Fiber ($b) $b))))
        (OtherDomain (against $t (Lam $u (Lam (BB) 0)) (Apart $l $r)))
        (WrongVariable (against $t (Lam $u (Lam 0 1)) (Apart $l $r)))
        (WrongCode (against $t (Lam $u (Lam 0 (ff))) (Apart $l $r)))
        (OtherGoal (against (Pi $u (Pi 0 1)) $v (Apart $l $r)))
        (Escapes (against (Pi $u (Pi 0 0)) $v (Apart $l $r)))
        (InputType (let $x (line (Nat 0)) (against $t $v (Apart (Fiber ($x) $n) (Fiber ($x) $b)))))
        (NoInput (against $t $v (Apart (Fiber () $n) (Fiber () $b))))
        (LeftOpen (against $t $v (Apart (Fiber ($n) (scoped-line (NN))) $r)))
        (RightOpen (against $t $v (Apart $l (Fiber ($n) (scoped-line (BB))))))
        (LeftWrong (against $t $v (Apart $r $r)))
        (RightWrong (against $t $v (Apart $l $l)))
        (LeftAlias (against $t $v (Apart (Fiber ($n) (as-alias "UniverseAlias" $n)) $r)))
        (RightAlias (against $t $v (Apart $l (Fiber ($n) (as-alias "UniverseAlias" $b)))))))))
!(answers "a typed input separates two fibers" (returned-argument Other) Refuted)
!(refused "the sample itself shows agreement" (returned-argument Same))
!(refused "the two fibers were tested at different arguments" (returned-argument DifferentInputs))
!(refused "the lambda uses another domain" (returned-argument OtherDomain))
!(refused "the lambda returns the outer variable" (returned-argument WrongVariable))
!(refused "the function returns a fixed Boolean" (returned-argument WrongCode))
!(refused "the actual codomain returns X" (returned-argument OtherGoal))
!(refused "an open codomain is not the observed closed type" (returned-argument Escapes))
; With no outer input, a dangling index survives unchanged. It cannot
; be mistaken for the argument of the remaining binder.
!(refused "a loose variable in place of the returned hypothesis"
  (against (Pi (NN) (BB)) (Lam (NN) 1)
    (Apart (Fiber () (line (NN))) (Fiber () (line (BB))))))
!(refused "the proposed sample is a value instead of a type" (returned-argument InputType))
!(refused "missing the argument of a dependent identity" (returned-argument NoInput))
!(refused "a local assumption in the source fiber" (returned-argument LeftOpen))
!(refused "a local assumption in the target fiber" (returned-argument RightOpen))
!(refused "an unrelated source equation" (returned-argument LeftWrong))
!(refused "an unrelated target equation" (returned-argument RightWrong))
!(refused "the source equation has not exposed a sort" (returned-argument LeftAlias))
!(refused "the target equation has not exposed a sort" (returned-argument RightAlias))

; Only the caller can request a declaration-only interpretation.
; A checked opaque operation stays hidden. Its head then differs
; from either constructor, including when its sealed body returns zero.
(= (bin-type) (Pi (NN) (Pi (NN) (NN))))
(= (bin-value) (Lam (NN) (Lam (NN) (Nat 0))))
(= (binary-opaque $policy $op)
   (let* (($_goal (value-record "opaque" ("Nat" $op) 0 (bin-type) (bin-value)))
          ($i (line (bin-type))) ($j (line (bin-value))))
     (kernel:hear-with $policy (Proof $i $j ()))))
(= (opaque-id $op) (kernel:name ("Nat" $op)))
(= (opaque-key $op) (kernel:at "opaque" (opaque-id $op)))
(= (opaque-use $op) (nat-application $op 1 2))
(= (literal-conflict $x $y $point)
   (kernel:unequal-literals (known (nat-refl $point)) (known (nat-eq $x $y))))
!(answers "a normal opaque declaration still checks its body"
   (collapse (binary-opaque "open" "oldBinary")) Accepted)
!(refused "the default is not a request for opacity"
   (collapse (opaque-key "oldBinary")))
!(answers "the requested opaque declaration checks its body"
   (collapse (binary-opaque (OpaqueByDeclaration "sealed") "newBinary")) Accepted)
!(answers "the recorded type is the one the kernel checked"
   (collapse (opaque-key "newBinary")) (known (bin-type)))
!(refused "the opaque name still cannot unfold"
   (collapse (kernel:equation (opaque-id "newBinary") 0)))
!(holds "a checked opaque application is not the successor"
   (collapse (literal-conflict (opaque-use "newBinary") (Nat 3) (Nat 3))))
!(holds "a checked opaque application is not zero"
   (collapse (literal-conflict (Nat 0) (opaque-use "newBinary") (opaque-use "newBinary"))))
!(refused "a different term is not the submitted reflexivity proof"
   (collapse (literal-conflict (Nat 0) (opaque-use "newBinary") (Nat 1))))
!(refused "two identical applications supply no different constructor"
   (collapse (literal-conflict (opaque-use "newBinary") (opaque-use "newBinary") (opaque-use "newBinary"))))
!(refused "the declaration still needs a literal first argument"
   (collapse (kernel:opaque-comparison (known (NN))
       (known (App (Const ("Nat" "newBinary") ()) (Const ("Nat" "zero") ()))) (known (Nat 2)) 3)))
!(refused "the declaration still needs a literal second argument"
   (collapse (kernel:opaque-comparison (known (NN))
       (known (App (Const ("Nat" "newBinary") ()) (Nat 1))) (known (Const ("Nat" "zero") ())) 3)))
!(answers "an opaque function can have a different signature"
   (collapse (let* (($t (Pi (BB) (Pi (BB) (BB)))) ($v (Lam (BB) (Lam (BB) 0)))
                    ($_goal (value-record "opaque" ("Nat" "falseBinary") 0 $t $v))
                    ($i (line $t)) ($j (line $v)))
               (kernel:hear-with (OpaqueByDeclaration "open") (Proof $i $j ())))) Accepted)
!(refused "the operation must be over the actual natural numbers"
   (collapse (kernel:opaque-comparison (known (BB))
       (known (App (Const ("Nat" "falseBinary") ()) (Nat 1))) (known (Nat 2)) 3)))
!(answers "a transparent operation still has an equation"
   (collapse (let* (($_goal (value-record "def" ("Nat" "plainBinary") 0 (bin-type) (bin-value)))
                    ($i (line (bin-type))) ($j (line (bin-value))))
               (kernel:hear-with (OpaqueByDeclaration "open") (Proof $i $j ())))) Accepted)
!(refused "a definition is never recorded as opaque"
   (collapse (opaque-key "plainBinary")))
!(answers "the declaration mode still records an extra axiom"
   (collapse (let* (($_goal (axiom-record ("Nat" "postulatedBinary") 0 (bin-type)))
                    ($i (line (bin-type))))
               (kernel:hear-with (OpaqueByDeclaration "open") (Proof $i () ())))) Accepted)
!(refused "an axiom is not a checked opaque"
   (collapse (opaque-key "postulatedBinary")))
; A direct alias carries one checked equation. The target must still
; be opaque and both signatures must agree. Merely returning Bool
; cannot turn an ordinary closed term into a constructor.
(= (binary-alias $name) (App (App (Const ($name) ()) (Nat 1)) (Nat 2)))
!(answers "a direct alias of the sealed operation"
   (collapse (give "def" ("HiddenAlias") 0 (bin-type) (Const ("Nat" "newBinary") ()))) Accepted)
!(holds "the checked alias has the same opaque head"
   (collapse (literal-conflict (binary-alias "HiddenAlias") (Nat 0) (Nat 0))))
!(answers "a new definition wrapping the operation"
   (collapse (give "def" ("Wrapped") 0 (bin-type)
      (Lam (NN) (Lam (NN) (App (App (Const ("Nat" "newBinary") ()) 1) 0))))) Accepted)
!(refused "a lambda is not a direct alias"
   (collapse (literal-conflict (binary-alias "Wrapped") (Nat 0) (Nat 0))))
(= (predicate-type) (Pi (NN) (Pi (NN) (BB))))
(= (hidden-predicate $name $policy)
   (let* (($v (Lam (NN) (Lam (NN) (ff))))
          ($_goal (value-record "opaque" ("Nat" $name) 0 (predicate-type) $v))
          ($i (line (predicate-type))) ($j (line $v)))
     (kernel:hear-with $policy (Proof $i $j ()))))
(= (predicate-conflict $x $y)
   (let* (($target (App (App (App (at-one ("Eq")) (BB)) $x) $y))
          ($term (App (App (at-one ("Eq" "refl")) (BB)) $y)))
     (kernel:unequal-literals (known $term) (known $target))))
!(answers "an ordinary opaque predicate"
   (collapse (hidden-predicate "hostPredicate" "open")) Accepted)
!(refused "default mode keeps a host predicate open"
   (collapse (predicate-conflict (opaque-use "hostPredicate") (tt))))
!(answers "a declared opaque predicate"
   (collapse (hidden-predicate "hiddenPredicate" (OpaqueByDeclaration "standard"))) Accepted)
!(holds "the installed constructor differs from the opaque call"
   (collapse (predicate-conflict (opaque-use "hiddenPredicate") (tt))))
!(holds "even the hidden value cannot be read back"
   (collapse (predicate-conflict (ff) (opaque-use "hiddenPredicate"))))
!(answers "a direct definition of the predicate"
   (collapse (give "def" ("PredicateAlias") 0 (predicate-type) (Const ("Nat" "hiddenPredicate") ()))) Accepted)
!(holds "the predicate alias has a checked equation"
   (collapse (predicate-conflict (binary-alias "PredicateAlias") (tt))))
!(answers "an alias for a constructor is no constructor"
   (collapse (give "def" ("NamedTrue") 0 (BB) (tt))) Accepted)
!(answers "only actual constructor names count"
   (collapse (predicate-conflict (opaque-use "hiddenPredicate") (Const ("NamedTrue") ()))) false)
!(refused "the operation must return the actual type"
   (collapse (predicate-conflict (opaque-use "newBinary") (tt))))
!(refused "a predicate gives no natural observation"
   (collapse (literal-conflict (opaque-use "hiddenPredicate") (Nat 0) (Nat 0))))
!(refused "the applied alias has no universe arguments"
   (collapse (predicate-conflict
               (App (App (Const ("PredicateAlias") (Zero)) (Nat 1)) (Nat 2)) (tt))))
!(refused "a numerical observation requires the actual Nat result"
   (collapse (kernel:opaque-comparison (known (BB))
      (known (App (Const ("Nat" "hiddenPredicate") ()) (Nat 1))) (known (Nat 2)) 1)))
; Replace just the alias equation. The sealed operation must be
; applied at its declared arity and have the same checked signature.
(= (changed-target $new)
   (let* (($c (kernel:name ("PredicateAlias"))) ($old (kernel:equation $c 0))
          ($rule (Equation $c 0 () (known (Const ("PredicateAlias") ())) (known $new) (known (predicate-type))))
          ($_out (remove-atom &kernel:equations $old)) ($_new (kernel:do Add $rule))
          ($answer (collapse (predicate-conflict (binary-alias "PredicateAlias") (tt))))
          ($_undo (remove-atom &kernel:equations $rule)) ($_back (kernel:do Add $old)))
     $answer))
!(refused "the target was applied at another universe"
   (changed-target (Const ("Nat" "hiddenPredicate") (Zero))))
!(refused "the target returns Nat instead of Bool"
   (changed-target (Const ("Nat" "newBinary") ())))
; Mutate only the terminal constructor's signature, leaving its
; membership and the sealed operation in place.
(= (changed-answer $params $type)
   (let* (($k (kernel:library Bool.true)) ($old (kernel:constant $k))
          ($new (Constant $k $params (known $type)))
          ($_out (remove-atom &kernel:constants $old)) ($_new (kernel:do Add $new))
          ($answer (collapse (predicate-conflict (opaque-use "hiddenPredicate") (tt))))
          ($_undo (remove-atom &kernel:constants $new)) ($_back (kernel:do Add $old)))
     $answer))
!(refused "a constructor still waiting for a field" (changed-answer () (Pi (NN) (BB))))
!(refused "an unapplied universe parameter" (changed-answer ((Param 0)) (BB)))
; A real Bool recursor remains stuck on an opaque major. Require
; both checked equations at Bool and the designated constructor.
(= (bool-elim $x)
   (App (App (App (App (at-one ("Bool" "rec")) (at-bool)) (tt)) (tt)) $x))
(= (typed-elimination (App $_f $x))
   (let* (($b (line (BB))) ($v (step (Var 0 $b))) ($i (line (tt))) ($j (line (ff)))
          ($m (line (App (at-one ("Bool" "rec")) (at-bool))))
          ($z (step (Conv (step (Symm (step (Beta ($v) $b ($j))))) $i)))
          ($s (step (Conv (step (Symm (step (Beta ($v) $b ($i))))) $i)))
          ($rec (step (App (step (App $m $z)) $s))) ($p (line $x)))
     (step (Conv (step (Beta ($v) $b ($p))) (step (App $rec $p))))))
(= (bool-observation $x $y $i $j)
   (against (App (App (App (at-one ("Eq")) (BB)) $x) $y)
            (App (App (at-one ("Eq" "refl")) (BB)) $y)
            (Apart (AtInputs () $i) (AtInputs () $j))))
!(answers "a hidden Boolean"
   (collapse (give "opaque" ("opaqueBoolean") 0 (BB) (tt))) Accepted)
!(answers "a transparent alias of that Boolean"
   (collapse (give "def" ("aliasBoolean") 0 (BB) (Const ("opaqueBoolean") ()))) Accepted)
(= (elimination $name) (bool-elim (Const ($name) ())))
!(holds "the typed eliminator has exactly the displayed input and result type"
   (collapse (let $x (elimination "opaqueBoolean") (proves (typed-elimination $x) $x $x (BB)))))
!(answers "the two branches are equal but the major is hidden"
   (let $x (elimination "opaqueBoolean") (bool-observation $x (tt) (typed-elimination $x) (line (tt)))) Refuted)
!(answers "the comparison works in the other direction"
   (let $x (elimination "opaqueBoolean") (bool-observation (tt) $x (line (tt)) (typed-elimination $x))) Refuted)
!(refused "a transparent name must be reduced first"
   (let $x (elimination "aliasBoolean") (bool-observation $x (tt) (typed-elimination $x) (line (tt)))))
!(refused "a constructor exposes its branch"
   (let $x (bool-elim (tt)) (bool-observation $x (tt) (typed-elimination $x) (line (tt)))))
!(refused "the proof must be for that exact major"
   (let $x (elimination "opaqueBoolean") (bool-observation $x (tt) (typed-elimination (bool-elim (tt))) (line (tt)))))
!(refused "the constructor must be the one witnessed"
   (let $x (elimination "opaqueBoolean") (bool-observation $x (tt) (typed-elimination $x) (line (ff)))))
!(refused "a failed proof does not install its declaration"
   (collapse (let* (($_goal (value-record "opaque" ("Nat" "uncheckedBinary") 0 (bin-type) (bin-value)))
                    ($i (line (bin-type))))
               (kernel:hear-with (OpaqueByDeclaration "open") (Proof $i $i ())))))
!(refused "a failed proof cannot leave an opacity marker"
   (collapse (opaque-key "uncheckedBinary")))
; Inspect the original constructor of the opposite major. A shared
; function name does not authorize reducing its hidden argument.
(= (other-answer $y $raw)
   (kernel:direct-answer (known (elimination "opaqueBoolean")) (known $y) (known $raw)))
!(answers "a visible branch at the same eliminator prefix"
   (collapse (other-answer (bool-elim (tt)) (bool-elim (tt)))) (known (tt)))
!(refused "the constructor tag in the source changed"
   (collapse (other-answer (bool-elim (tt)) (bool-elim (ff)))))
!(refused "a transparent alias is not a written constructor"
   (collapse (other-answer (elimination "NamedTrue") (elimination "NamedTrue"))))
!(refused "a different minor premise gives a different prefix"
   (collapse (let $y (App (App (App (App (at-one ("Bool" "rec")) (at-bool)) (ff)) (tt)) (tt))
               (other-answer $y $y))))
; The release observation is made before any large power or shift
; is evaluated. ComputeFrom supplies exactly the resolved operands.
(= (limit-of $operation $count $base)
   (collapse (kernel:operation-limit (Compute (licence $operation) ($count $base)))))
!(answers "a scalar occupies one word" (collapse (kernel:release-bytes 0)) 8)
!(answers "the last one-limb input"
   (collapse (kernel:release-bytes 18446744073709551615)) 8)
!(answers "one more bit needs another limb"
   (collapse (kernel:release-bytes 18446744073709551616)) 16)
!(refused "the power fits the one-word size estimate" (limit-of pow 16777216 2))
!(answers "the adjacent power exceeds that estimate" (limit-of pow 16777217 2) PowerSize)
!(refused "the same estimate at a wider base" (limit-of pow 8388608 18446744073709551616))
!(answers "a wider base reaches the limit sooner"
   (limit-of pow 8388609 18446744073709551616) PowerSize)
!(refused "the one base does not grow" (limit-of pow 4294967295 1))
!(answers "the exponent must still fit a word at base one" (limit-of pow 4294967296 1) PowerCount)
!(answers "the same count check at zero" (limit-of pow 4294967296 0) PowerCount)
!(refused "a malformed base is not a size observation" (limit-of pow 4294967296 -1))
!(refused "a fractional count is not a kernel number" (limit-of pow 4294967296.5 2))
!(refused "a shift uses a different bound" (limit-of shiftLeft 16777217 1))
!(refused "a positive shift at the last full byte" (limit-of shiftLeft 1073741759 1))
!(answers "the first excess byte of a positive shift" (limit-of shiftLeft 1073741760 1) ShiftSize)
!(refused "a zero word ignores the amount" (limit-of shiftLeft 1099511627776 0))
!(answers "the licence and resolved result govern a compact step"
   (collapse (let $i (line (Nat 1099511627776))
      (kernel:operation-limit (ComputeFrom (licence pow) ((Result $i) (Literal 1)))))) PowerCount)
!(answers "a release-limited step issues no line"
   (collapse (let* (($n (get-state &kernel:line))
                    ($answer (kernel:hear-with (ByRelease "open")
                               (Step (Compute (licence pow) (1099511627776 1)))))
                    ($n (get-state &kernel:line)))
               $answer)) (Restricted PowerCount))
!(answers "a restricted arithmetic step stops the active request"
   (collapse (check:after (ByRelease "open")
               (Step (Compute (licence pow) (1099511627776 1))) Pending)) (Restricted PowerCount))
!(holds "the typed power equations remain available in the default mode"
   (collapse (let $i (compute pow (1099511627776 1))
               (proves $i (nat-application "pow" 1 1099511627776) (Nat 1) (NN)))))

; A factor bounded away from a positive target refutes either the
; proposed reflexivity point or the statement. A computation of the
; other operand is unnecessary, but all four terms have typing lines.
(= (product-line $mode $part $term)
   (if (== $mode (Open $part)) (scoped-line $term)
       (if (or (== $mode (Alias $part)) (== $mode Carrier))
           (as-alias "NumberAlias" (line $term))
           (line $term))))
(= (product-check $side $mode)
   (let* (($n (case $mode ((Zero 0) (Equal 7) ($_ 3))))
          ($target (Nat $n))
          ($expr (nat-application (if (== $mode Operator) "add" "mul") 7 4))
          ($other (case $mode ((First $expr) (Second $target) ($_ (Nat 2)))))
          ((Pair $x $r) (if (== $side Statement) (Pair $expr $other) (Pair $other $expr)))
          ($a (if (== $mode Carrier) (Const ("NumberAlias") ()) (NN)))
          ($t (known (App (App (App (at-one ("Eq")) $a) $x) $target)))
          ($v (known (App (App (at-one ("Eq" "refl")) $a) $r)))
          ($law (if (== $mode Law) (licence add) (licence mul)))
          ($i (product-line $mode Product (if (== $mode Expansion) (nat-application "mul" 7 8) $expr)))
          ($j (product-line $mode Factor (if (== $mode Factor) (Nat 8) (Nat 7))))
          ($k (product-line $mode Operand (if (== $mode Operand) (Nat 5) (Nat 4))))
          ($l (product-line $mode Target (if (== $mode Target) (Nat 1) $target)))
          ($m (product-line $mode Other (if (== $mode Other) (Nat 5) $other)))
          ($message (Apart (Product (if (== $mode Position) Statement $side) $law $i $j $k) (Endpoint $l $m)))
          ($name (kernel:name ("pending"))) ($kind (if (== $mode Kind) "def" "thm"))
          ($levels (if (== $mode Levels) ((Param 0)) ()))
          ($claims (if (== $mode Claim) ((Claim () (known $r) (known $a))) ()))
          ($goal (Value $kind (Constant $name $levels $t) $v $claims))
          ($old (kernel:constant (kernel:library Nat)))
          ($_hide (if (== $mode Missing) (remove-atom &kernel:constants $old) true))
          ($_reset (if (== $mode Missing) (change-state! &kernel:numbers false) true))
          ($_goal (kernel:ask $goal)) ($answer (collapse (kernel:hear $message)))
          ($_restore (if (== $mode Missing) (kernel:do Add $old) true))
          ($goal (get-state &kernel:asked)) (true (kernel:do Fresh $name))
          ($_done (change-state! &kernel:asked Nothing)))
     $answer))
!(answers "a product at the submitted point" (product-check Witness Valid) Refuted)
!(answers "a product at the stated left side" (product-check Statement Valid) Refuted)
!(refused "a stale licence without the natural family" (product-check Witness Missing))
!(refused "the product can be zero" (product-check Witness Zero))
!(refused "the product can equal the first factor" (product-check Witness Equal))
!(refused "a mismatched multiplication licence" (product-check Witness Law))
!(refused "the exposed operation must be multiplication" (product-check Witness Operator))
!(refused "the exposed product starts elsewhere" (product-check Witness Expansion))
!(refused "an observation at another first operand" (product-check Witness Factor))
!(refused "a line for another second operand" (product-check Witness Operand))
!(refused "a measurement of another target" (product-check Witness Target))
!(refused "a typing of another endpoint" (product-check Witness Other))
!(refused "a measurement assigned to the other position" (product-check Witness Position))
!(refused "an open product" (product-check Witness (Open Product)))
!(refused "an open second operand" (product-check Witness (Open Operand)))
!(refused "an open third endpoint" (product-check Witness (Open Other)))
!(refused "a product at an alias" (product-check Witness (Alias Product)))
!(refused "a second operand at an alias" (product-check Witness (Alias Operand)))
!(refused "another endpoint at an alias" (product-check Witness (Alias Other)))
!(refused "the carrier itself is an alias" (product-check Witness Carrier))
!(refused "a point at the first endpoint uses the ordinary observation" (product-check Witness First))
!(refused "a point at the second endpoint uses the ordinary observation" (product-check Statement Second))
!(refused "the declaration is not a theorem" (product-check Witness Kind))
!(refused "the declaration has level parameters" (product-check Witness Levels))
!(refused "the declaration has outstanding let annotations" (product-check Witness Claim))

!(holds "a visible field at the exact natural family"
   (collapse (kernel:visible-field (known (NN)) ((known (Nat 7))) 1)))
!(refused "a malformed numeral cannot observe a data field"
   (collapse (kernel:visible-field (known (NN)) ((kernel:node (Nat -1))) 1)))
!(refused "a numeral cannot stand in for a Boolean field"
   (collapse (kernel:visible-field (known (BB)) ((known (Nat 7))) 1)))

; On a local Boolean, differing methods can still be distinguished
; through a record field. A computed selector, an unrelated motive
; application, or a proposed type other than that result cannot use it.
(= (carrier-box) (Const ("CarrierBox") ()))
(= (pack-bit $b) (App (Const ("CarrierBox" "mk") ()) $b))
(= (install-box)
   (let* (($s (kernel:name ("CarrierBox"))) ($k (kernel:pair $s "mk"))
          ($t (known (Pi (BB) (carrier-box)))))
     (kernel:declare ((Constant $s () (known (Sort (Succ Zero)))) (Constant $k () $t)
                      (Inductive $s (Says ($s) 0 0 0 false (Features false false true true true)) ($k))))))
!(install-box)
(= (blocked-comparison $case)
   (let* (($f (known (at-one ("Bool" "rec"))))
          ($plain (or (== $case Plain) (== $case WrongType)))
          ($result (if $plain (BB) (carrier-box)))
          ($a (known (if (== $case WrongType) (carrier-box) $result)))
          ($m (known (Lam (BB) $result)))
          ($b (known (BB))) ($x (if (== $case Known) (known (tt)) (kernel:node (Local 0 $b))))
          ($y (if (== $case Changed) (kernel:node (Local 1 $b)) $x))
          ($u (known (if $plain (ff) (pack-bit (ff)))))
          ($v (known (if $plain (tt) (pack-bit (tt)))))
          ($w (if (== $case Same) $u $v)))
     (kernel:blocked-record $a $f ($x $u $u $m) $f ($y $u $w $m))))
!(holds "a difference under a common blocked field" (collapse (blocked-comparison Data)))
!(answers "a repeated method does not distinguish records" (collapse (blocked-comparison Same)) false)
!(refused "the constructor selects the unchanged method" (collapse (blocked-comparison Known)))
!(refused "different applications of the motive" (collapse (blocked-comparison Changed)))
!(refused "the proposed field has a different owner" (collapse (blocked-comparison WrongType)))
!(refused "the special observation requires a record" (collapse (blocked-comparison Plain)))
!(refused "an arbitrary natural recursion is not a finite choice"
   (collapse
     (let* (($f (known (at-one ("Nat" "rec")))) ($m (known (Lam (NN) (NN))))
            ($s (known (Lam (NN) (Lam (NN) 0)))) ($n (kernel:node (Local 0 (known (NN))))))
       (kernel:blocked-result $f ($n $s (known (Nat 0)) $m)))))

; A product alone proves no numerical result. Both operands must
; be typed and the other observation must give a positive number
; strictly below the first factor, in either order.
(= (multiple-line $k $n)
   (Multiple (licence mul) (line (nat-application "mul" $k $n)) (line (Nat $k)) (line (Nat $n))))
(= (product-pair $left $right $i $j)
   (against (nat-eq $left $right) (nat-refl $left) (Apart $i $j)))
!(answers "a proved multiple before a smaller exact numeral"
   (product-pair (nat-application "mul" 7 4) (Nat 3) (multiple-line 7 4) (exact 3)) Refuted)
!(answers "a proved multiple after a smaller exact numeral"
   (product-pair (Nat 3) (nat-application "mul" 7 4) (exact 3) (multiple-line 7 4)) Refuted)
!(refused "the actual other result can equal a product"
   (product-pair (Nat 6) (nat-application "mul" 3 2) (exact 6) (multiple-line 3 2)))
!(refused "unequal factors alone cannot separate two equal products"
   (product-pair (nat-application "mul" 2 3) (nat-application "mul" 3 2)
                 (multiple-line 2 3) (multiple-line 3 2)))
!(refused "a multiple cannot be compared to an abstract lower bound"
   (product-pair (nat-application "mul" 7 4) (nat-application "pow" 2 1)
                 (multiple-line 7 4) (LowerBits (licence pow) (line (Nat 2)) (line (Nat 1)))))
!(refused "the exact result must concern this side"
   (product-pair (Nat 2) (nat-application "mul" 7 4) (exact 3) (multiple-line 7 4)))

; The argument to this theorem is discarded. Its result has indices
; 1 and 1, irrespective of the supplied 7.
!(answers "a theorem at a fixed point"
   (collapse (give "thm" ("fixedProof") 0
       (Pi (NN) (nat-eq (Nat 1) (Nat 1))) (Lam (NN) (nat-refl (Nat 1))))) Accepted)
(= (fixed-proof) (App (Const ("fixedProof") ()) (Nat 7)))
(= (from-point $part $mode)
   (let* (($v (fixed-proof))
          ($i (case $mode
                ((Open (scoped-line $v))
                 (OtherProof (line (nat-refl (Nat 1))))
                 ($_ (line $v)))))
          ((Triple $l $r $other)
           (case $part
             ((Witness (Triple 1 2 3)) (Statement (Triple 3 2 1)) (Other (Triple 3 1 2)))))
          ($a (line (Nat (if (== $mode Argument) 7 $l)))) ($b (exact $r))
          ($c (line (Nat (if (== $mode Remaining) 7 $other)))))
     (against (nat-eq (Nat 3) (Nat 2)) $v
       (Apart (ExactAt (From $part $i) $a) (Endpoint $b $c)))))
!(answers "the two stated indices" (from-point Statement Valid) Refuted)
!(answers "the right index and the submitted result" (from-point Witness Valid) Refuted)
!(answers "the left index and the submitted result" (from-point Other Valid) Refuted)
!(refused "the supplied argument is not the point of the theorem" (from-point Witness Argument))
!(refused "the other side still has a typing obligation" (from-point Other Remaining))
!(refused "a shifted proof line retains its local" (from-point Witness Open))
!(refused "another term has the same proof type" (from-point Witness OtherProof))

; Alter one boundary in a raw typing line. No conclusion is installed.
(= (changed-point $fault)
   (let* (($name (kernel:name ("changedPoint" $fault)))
          ($e (kernel:node (Const $name ()))) ($nat (known (NN)))
          ($eq (known (at-one ("Eq")))) ($y (known (Nat 1))) ($w (known (Nat 2)))
          ($a (if (== $fault "carrier") (known (BB)) $nat))
          ($h (if (== $fault "head") (known (at-one ("Eq" "refl"))) $eq))
          ($p (if (== $fault "point") $w $y)) ($tail (if (== $fault "arity") ($w) ()))
          ($d (kernel:apply $h (cons $y (cons $p (cons $a $tail)))))
          ($t (if (== $fault "converted") (known (nat-eq (Nat 1) (plus 0 1))) $d))
          ($c (Constant $name () $t)) ($row (Line -715 () $e $e $d))
          ($_put (kernel:do Add $c)) ($_raw (add-atom &kernel:lines $row))
          ($type (known (nat-eq (Nat 3) (Nat 2))))
          ($answer (collapse (kernel:claimed-point $type $e (From Witness -715))))
          ($_drop (remove-atom &kernel:lines $row)) ($_out (remove-atom &kernel:constants $c)))
     $answer))
!(refused "the proof must have the declared type" (changed-point "converted"))
!(refused "the submitted result has another family" (changed-point "head"))
!(refused "the submitted result has unequal indices" (changed-point "point"))
!(refused "the carrier of the theorem is different" (changed-point "carrier"))
!(refused "the equality family has an extra parameter" (changed-point "arity"))

; The same name at two different levels under binders is not a
; submitted reflexivity proof. The actual telescope is opened in order.
(= (release-scope $j $domain)
   (let* (($p (Const ("ReleaseProof") ())) ($r (Const ("ReleaseProof" "rec") ()))
          ($t (Pi $p (Pi $p (nat-eq (App $r 1) (Nat 0)))))
          ($v (Lam $domain (Lam $p (nat-refl (App $r $j))))))
     (kernel:release-body 0 (known $t) (known $v) (known $t))))
(= (release-signature)
   (let* (($s (kernel:name ("ReleaseProof"))) ($k (kernel:pair $s "mk")) ($r (kernel:pair $s "rec"))
          ($p (known (Const ("ReleaseProof") ()))))
     (kernel:each Add
       ((Constant $s () (known (Sort Zero)))
        (Constant $k () (kernel:node (Pi $p $p)))
        (Constant $r () (kernel:node (Pi $p (known (NN)))))
        (Inductive $s (Says ($s) 0 0 0 false false) ($k))))))
!(release-signature)
!(answers "the same proof argument on the same side"
   (collapse (release-scope 1 (Const ("ReleaseProof") ()))) ProofMajor)
!(refused "a different local at the same domain"
   (collapse (release-scope 0 (Const ("ReleaseProof") ()))))
!(refused "a different abstraction domain"
   (collapse (release-scope 1 (NN))))
!(refused "starting another file forgets the declaration"
   (let* (($id (opaque-id "newBinary")) ($_start (kernel:start)))
     (collapse (kernel:at "opaque" $id))))

!(summary literals)
