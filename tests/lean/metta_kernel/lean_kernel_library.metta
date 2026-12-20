; What the kernel recognises as the types of the library. The declarations are put into the
; kernel's spaces as facts here, because most of them can be declared in no export.
!(import! &self "lean_kernel_writer.metta")
!(start)

; The answer to a question while FACTS are known, and nothing else.
(= (with $facts $question)
   (let* (($_added (kernel:each Add $facts)) ($_asked (change-state! &kernel:numbers false))
          ($found (collapse (asked $question))) ($_removed (kernel:each Forget $facts)))
     $found))
(= (kernel:do Forget $fact)
   (case $fact
     (((Constant $_c $_ps $_t) (remove-atom &kernel:constants $fact))
      ((Inductive $_c $_says $_ks) (remove-atom &kernel:inductives $fact)))))
(= (asked $question)
   (case $question
     ((Numbers (kernel:numbers))
      ((One $parts) (kernel:do OneConstructor $parts))
      ((Says $parts) (kernel:do Standard $parts))
      ((Verdict $constant)
       (if (kernel:of-library $constant (("propext") ("Classical" "choice") ("Quot" "sound"))) TheLibrarys AnAssumption))
      ((Quotient $kind $c $us $t) (quotient-record $kind $c $us $t)))))

(= (number-type) (kernel:name ("Nat")))
(= (zero) (kernel:name ("Nat" "zero")))
(= (succ) (kernel:name ("Nat" "succ")))
(= (other) (kernel:name ("Other")))
(= (numbers) (kernel:library Nat))
(= (NN) (kernel:node (Const (number-type) ())))
(= (a-type) (kernel:node (Sort (Succ Zero))))
(= (function) (let $t (NN) (kernel:node (Pi $t $t))))
(= (types-of-numbers)
   (let* (($n (number-type)) ($z (zero)) ($s (succ)) ($t (a-type)) ($u (NN)) ($v (function)))
     ((Constant $n () $t) (Constant $z () $u) (Constant $s () $v))))
(= (family $np $ni $cs $ks) (let $n (number-type) (Inductive $n (Says $cs $np $ni 0 true false) $ks)))
(= (right-family) (let* (($n (number-type)) ($z (zero)) ($s (succ))) (family 0 0 ($n) ($z $s))))

!(holds "the numbers of the library"
  (collapse (== (with (cons (right-family) (types-of-numbers)) Numbers) (true))))
!(answers "numbers that are no inductive type" (collapse (with (types-of-numbers) Numbers)) ())
!(answers "numbers with a parameter"
  (collapse (let* (($n (number-type)) ($z (zero)) ($s (succ))) (with (cons (family 1 0 ($n) ($z $s)) (types-of-numbers)) Numbers))) ())
!(answers "numbers with an index"
  (collapse (let* (($n (number-type)) ($z (zero)) ($s (succ))) (with (cons (family 0 1 ($n) ($z $s)) (types-of-numbers)) Numbers))) ())
!(answers "numbers in a block with another type"
  (collapse (let* (($n (number-type)) ($z (zero)) ($s (succ)) ($o (other)))
              (with (cons (family 0 0 ($n $o) ($z $s)) (types-of-numbers)) Numbers))) ())
!(answers "numbers in the block of another type"
  (collapse (let* (($z (zero)) ($s (succ)) ($o (other))) (with (cons (family 0 0 ($o) ($z $s)) (types-of-numbers)) Numbers))) ())
!(answers "numbers with a third constructor"
  (collapse (let* (($n (number-type)) ($z (zero)) ($s (succ)) ($o (other)))
              (with (cons (family 0 0 ($n) ($z $s $o)) (types-of-numbers)) Numbers))) ())
!(answers "numbers without a successor"
  (collapse (let* (($n (number-type)) ($z (zero))) (with (cons (family 0 0 ($n) ($z)) (types-of-numbers)) Numbers))) ())
!(answers "another zero"
  (collapse (let* (($n (number-type)) ($s (succ)) ($o (other))) (with (cons (family 0 0 ($n) ($o $s)) (types-of-numbers)) Numbers))) ())
!(answers "another successor"
  (collapse (let* (($n (number-type)) ($z (zero)) ($o (other))) (with (cons (family 0 0 ($n) ($z $o)) (types-of-numbers)) Numbers))) ())
!(answers "the constructors exchanged"
  (collapse (let* (($n (number-type)) ($z (zero)) ($s (succ))) (with (cons (family 0 0 ($n) ($s $z)) (types-of-numbers)) Numbers))) ())
!(answers "numbers that are said not to be recursive"
  (collapse (let* (($n (number-type)) ($z (zero)) ($s (succ)))
              (with (cons (Inductive $n (Says ($n) 0 0 0 false false) ($z $s)) (types-of-numbers)) Numbers))) ())
!(answers "the natural numbers have no nested family"
  (collapse (let* (($n (number-type)) ($z (zero)) ($s (succ)))
              (with (cons (Inductive $n (Says ($n) 0 0 1 true false) ($z $s)) (types-of-numbers)) Numbers))) ())
!(answers "the successor field is direct"
  (collapse (let* (($n (number-type)) ($z (zero)) ($s (succ)))
              (with (cons (Inductive $n (Says ($n) 0 0 0 true true) ($z $s)) (types-of-numbers)) Numbers))) ())
; Each of the three types is asked for. CHANGE gives the types that are put in.
(= (changed $first $second $third)
   (let* (($n (number-type)) ($z (zero)) ($s (succ)) ($i (right-family)))
     (with ($i (Constant $n () $first) (Constant $z () $second) (Constant $s () $third)) Numbers)))
!(answers "numbers that are propositions"
  (collapse (let* (($p (kernel:node (Sort Zero))) ($u (NN)) ($v (function))) (changed $p $u $v))) ())
!(answers "a zero that is a function"
  (collapse (let* (($t (a-type)) ($v (function))) (changed $t $v $v))) ())
!(answers "a successor that is a number"
  (collapse (let* (($t (a-type)) ($u (NN))) (changed $t $u $u))) ())
!(holds "the right types" (collapse (let* (($t (a-type)) ($u (NN)) ($v (function))) (== (changed $t $u $v) (true)))))

; ---- A type with one constructor of the library's type, and a name that says nothing.
(= (equality) (kernel:name ("Eq")))
(= (refl-constant $c) (kernel:do (FromLibrary $c) ("Eq" "refl")))
(= (eq-family $ks) (let $e (equality) (Inductive $e (Says ($e) 2 1 0 false false) $ks)))
!(holds "reflexivity"
  (collapse (let $r (kernel:name ("Eq" "refl")) (== (with ((eq-family ($r)) (refl-constant $r)) (One ("Eq" "refl"))) (true)))))
!(holds "reflexivity under another name"
  (collapse (let $r (other) (== (with ((eq-family ($r)) (refl-constant $r)) (One ("Eq" "refl"))) (true)))))
!(answers "two constructors"
  (collapse (let* (($r (kernel:name ("Eq" "refl"))) ($o (other)))
              (with ((eq-family ($r $o)) (refl-constant $r) (refl-constant $o)) (One ("Eq" "refl"))))) ())
!(answers "one of another type"
  (collapse (let* (($r (kernel:name ("Eq" "refl"))) ($t (a-type))) (with ((eq-family ($r)) (Constant $r () $t)) (One ("Eq" "refl"))))) (false))
!(answers "the right type without its level"
  (collapse (let* (($r (kernel:name ("Eq" "refl"))) ((Constant $_c $_ps $t) (refl-constant $r)))
              (with ((eq-family ($r)) (Constant $r () $t)) (One ("Eq" "refl"))))) (false))

; ---- An operation has the type of the library's. Lines that would prove the laws are put
; in, so that only the type of the constant is in question.
(= (add-typed $t $numbers)
   (let* (($c (kernel:name ("Nat" "add"))) ($_f (kernel:do Add (Constant $c () $t))) ($_n (change-state! &kernel:numbers $numbers))
          ((Family $_k $_name $clauses) (literal:family add)) ((cons $first (cons $second ())) $clauses)
          ($_i (law-line -10 $first)) ($_j (law-line -11 $second)) ($found (collapse (kernel:hear (Laws add (-10 -11)))))
          ($_r (kernel:do Forget (Constant $c () $t))) ($_l (remove-atom &kernel:lines (Line -10 $_s $_a $_b $_t)))
          ($_m (remove-atom &kernel:lines (Line -11 $_s1 $_a1 $_b1 $_t1))))
     (if (== $found ()) unlicensed licensed)))
(= (law-line $i (law $_key $vars $l $r $a))
   (let* (((Given $xs $n $env) (kernel:given $vars () 0 ())) ($b (kernel:written $env $n $l)) ($c (kernel:written $env $n $r))
          ($t (kernel:written $env $n $a)) ($s (kernel:scope $xs)))
     (add-atom &kernel:lines (Line $i $s $b $c $t))))
(= (binary $end) (let $t (NN) (let $u (kernel:node (Pi $t $end)) (kernel:node (Pi $t $u)))))
!(answers "addition of numbers" (collapse (let $t (binary (NN)) (add-typed $t true))) licensed)
!(answers "addition with another type" (collapse (let $t (binary (a-type)) (add-typed $t true))) unlicensed)
!(answers "addition without the type of numbers" (collapse (let $t (binary (NN)) (add-typed $t false))) unlicensed)
!(answers "a computation without the type of numbers"
  (collapse (let $_ (change-state! &kernel:numbers false) (collapse (step (Successor 3))))) ())

; Laws of no constant, here of a choice between two numbers, are about the truth values of the
; library. The lines for the three clauses are put in, with the number 7 for the choice itself.
(= (choice-typed $true $false)
   (let* (($c (kernel:name ("Bool" "true"))) ($d (kernel:name ("Bool" "false"))) ($facts ((Constant $c () $true) (Constant $d () $false)))
          ($_f (kernel:each Add $facts)) ($_n (change-state! &kernel:numbers true))
          ((Family $_k $_name (cons (have $x $vars $a $_e) $laws)) (literal:family cond)) ((cons $first (cons $second ())) $laws)
          ((Given $xs $n $env) (kernel:given $vars () 0 ())) ($f (kernel:node (Nat 7))) ($t (kernel:over Pi $xs (kernel:written $env $n $a)))
          ($_h (add-atom &kernel:lines (Line -12 () $f $f $t)))
          ($_i (law-line-in -13 ((Is $x $f)) $first)) ($_j (law-line-in -14 ((Is $x $f)) $second))
          ($found (collapse (kernel:hear (Laws cond (-12 -13 -14))))) ($_r (kernel:each Forget $facts))
          ($_l (remove-atom &kernel:lines (Line -12 $_s1 $_a1 $_b1 $_t1))) ($_m (remove-atom &kernel:lines (Line -13 $_s2 $_a2 $_b2 $_t2)))
          ($_o (remove-atom &kernel:lines (Line -14 $_s3 $_a3 $_b3 $_t3))))
     (if (== $found ()) unlicensed licensed)))
(= (law-line-in $i $outer (law $_key $vars $l $r $a))
   (let* (((Given $xs $n $env) (kernel:given $vars () 0 $outer)) ($b (kernel:written $env $n $l)) ($c (kernel:written $env $n $r))
          ($t (kernel:written $env $n $a)) ($s (kernel:scope $xs)))
     (add-atom &kernel:lines (Line $i $s $b $c $t))))
(= (truth) (let $c (kernel:name ("Bool")) (kernel:node (Const $c ()))))
!(answers "a choice by the truth values" (collapse (let $t (truth) (choice-typed $t $t))) licensed)
!(answers "a choice by a true of another type" (collapse (let* (($t (truth)) ($u (NN))) (choice-typed $u $t))) unlicensed)
!(answers "a choice by a false of another type" (collapse (let* (($t (truth)) ($u (NN))) (choice-typed $t $u))) unlicensed)

; ---- A type is a structure only if the numbers of its record fit the type. (They always do
; for the blocks that the kernel accepts.)
(= (structure-with $np $ni)
   (let* (($o (other)) ($k (zero)) ($t (function)) ($u (NN)) ($facts ((Inductive $o (Says ($o) $np $ni 0 false false) ($k)) (Constant $o () $t) (Constant $k () $u)))
          ($_a (kernel:each Add $facts)) ($found (collapse (kernel:structure $o))) ($_r (kernel:each Forget $facts)))
     $found))
!(answers "a type that is no product of one index into a sort" (collapse (structure-with 0 1)) ())
(= (one-index) (let* (($u (NN)) ($s (a-type))) (kernel:node (Pi $u $s))))
(= (structure-of-index $np $ni)
   (let* (($o (other)) ($k (zero)) ($t (one-index)) ($u (NN)) ($facts ((Inductive $o (Says ($o) $np $ni 0 false false) ($k)) (Constant $o () $t) (Constant $k () $u)))
          ($_a (kernel:each Add $facts)) ($found (collapse (kernel:structure $o))) ($_r (kernel:each Forget $facts)))
     (size-atom $found)))
!(answers "one index" (collapse (structure-of-index 0 1)) 1)
!(answers "one parameter" (collapse (structure-of-index 1 0)) 1)
!(answers "neither" (collapse (structure-of-index 0 0)) 0)
!(answers "both" (collapse (structure-of-index 1 1)) 0)
!(answers "the parameters before the indices" (collapse (kernel:params-in (4 3 2 1) 2 2)) (2 1))
!(answers "an argument missing" (collapse (collapse (kernel:params-in (3 2 1) 2 2))) ())
!(answers "an argument too many" (collapse (collapse (kernel:params-in (5 4 3 2 1) 2 2))) ())

; ---- The axioms of the library.
(= (constant $parts) (let $c (kernel:name $parts) (kernel:do (FromLibrary $c) $parts)))
(= (equivalence) (let* (($c (kernel:name ("Iff"))) ($k (kernel:name ("Iff" "intro")))) (Inductive $c (Says ($c) 2 0 0 false false) ($k))))
(= (eq-facts) (let $r (kernel:name ("Eq" "refl")) ((eq-family ($r)) (constant ("Eq")) (constant ("Eq" "refl")))))
(= (iff-facts) ((equivalence) (constant ("Iff")) (constant ("Iff" "intro"))))
(= (logic) (append (iff-facts) (eq-facts)))
(= (propext)
   (let* (((Axiom $arity $e $_ks) (axiom:statement ("propext"))) ($c (kernel:name ("propext"))))
     (kernel:from-library $c $arity $e)))
!(answers "the library's axiom" (collapse (with (logic) (Verdict (propext)))) (TheLibrarys))
!(answers "another statement under its name"
  (collapse (let* (($c (kernel:name ("propext"))) ($t (kernel:node (Pi (kernel:node (Sort Zero)) (kernel:node (Bound 0))))))
              (with (logic) (Verdict (Constant $c () $t))))) ())
!(answers "the axiom with an equality of two constructors"
  (collapse (let* (($r (kernel:name ("Eq" "refl"))) ($o (other)))
              (with (append (iff-facts) ((eq-family ($r $o)) (constant ("Eq")) (constant ("Eq" "refl")))) (Verdict (propext))))) ())
; What the axioms speak of must be the library's too. The constructor of the equality may have
; any name, those of the equivalence and of Nonempty may not.
(= (refl-facts $k $facts) (let $r (kernel:name $k) (append ((eq-family ($r)) (constant ("Eq")) (refl-constant $r)) $facts)))
!(answers "an equality whose constructor has another name"
  (collapse (with (refl-facts ("Eq" "refl2") (iff-facts)) (Verdict (propext)))) (TheLibrarys))
(= (no-axiom $title $facts $axiom) (verdict $title (== (with $facts (Verdict $axiom)) ())))
!(no-axiom "an equality of another type"
  (append (iff-facts) (let* (($r (kernel:name ("Eq" "refl"))) ($e (equality)) ($t (a-type)))
                        ((eq-family ($r)) (Constant $e () $t) (constant ("Eq" "refl"))))) (propext))
!(no-axiom "no equality" (iff-facts) (propext))
!(no-axiom "no equivalence" (eq-facts) (propext))
; The equivalence with NP parameters, NI indices, the block CS and the constructors KS.
(= (iff-with $np $ni $rec $cs $ks)
   (let* (($c (kernel:name ("Iff"))) ($bs (kernel:each FirstName $cs)) ($names (kernel:each Name $ks))
          ($facts (kernel:each (ConstantLike ("Iff" "intro")) $names)))
     (cons (Inductive $c (Says $bs $np $ni 0 $rec false) $names) (cons (constant ("Iff")) (append $facts (eq-facts))))))
(= (kernel:do (ConstantLike $parts) $c) (kernel:do (FromLibrary $c) $parts))
!(answers "the equivalence of the library"
  (collapse (with (iff-with 2 0 false ("Iff") (("Iff" "intro"))) (Verdict (propext)))) (TheLibrarys))
!(no-axiom "its constructor under another name" (iff-with 2 0 false ("Iff") (("Iff" "intro2"))) (propext))
!(no-axiom "a constructor of another type's name" (iff-with 2 0 false ("Iff") (("And" "intro"))) (propext))
!(no-axiom "two constructors" (iff-with 2 0 false ("Iff") (("Iff" "intro") ("Iff" "intro2"))) (propext))
!(no-axiom "no constructor" (iff-with 2 0 false ("Iff") ()) (propext))
!(no-axiom "one parameter and one index" (iff-with 1 1 false ("Iff") (("Iff" "intro"))) (propext))
!(no-axiom "two parameters and an index" (iff-with 2 1 false ("Iff") (("Iff" "intro"))) (propext))
!(no-axiom "recursive" (iff-with 2 0 true ("Iff") (("Iff" "intro"))) (propext))
!(no-axiom "in a block with another type" (iff-with 2 0 false ("Iff" "Other") (("Iff" "intro"))) (propext))
!(no-axiom "in a block after another type" (iff-with 2 0 false ("Other" "Iff") (("Iff" "intro"))) (propext))
!(no-axiom "an equivalence of another type"
  (append (eq-facts) (let* (($c (kernel:name ("Iff"))) ($t (a-type))) ((equivalence) (Constant $c () $t) (constant ("Iff" "intro"))))) (propext))
!(no-axiom "an equivalence with a constructor of another type"
  (append (eq-facts) (let* (($k (kernel:name ("Iff" "intro"))) ($t (a-type))) ((equivalence) (constant ("Iff")) (Constant $k () $t)))) (propext))

; Choice and Nonempty.
(= (library-axiom $parts)
   (let* (((Axiom $arity $e $_needed) (axiom:statement $parts)) ($c (kernel:name $parts))) (kernel:from-library $c $arity $e)))
(= (choice) (library-axiom ("Classical" "choice")))
(= (nonempty $np $ni $rec $k)
   (let* (($c (kernel:name ("Nonempty"))) ($i (kernel:name $k)) ($constant (kernel:do (FromLibrary $i) ("Nonempty" "intro"))))
     ((Inductive $c (Says ($c) $np $ni 0 $rec false) ($i)) (constant ("Nonempty")) $constant)))
!(answers "choice" (collapse (with (nonempty 1 0 false ("Nonempty" "intro")) (Verdict (choice)))) (TheLibrarys))
!(no-axiom "choice, when the constructor has another name" (nonempty 1 0 false ("Nonempty" "intro2")) (choice))
!(no-axiom "choice, when the type has an index" (nonempty 0 1 false ("Nonempty" "intro")) (choice))
!(no-axiom "choice, when the type is recursive" (nonempty 1 0 true ("Nonempty" "intro")) (choice))
!(no-axiom "choice without Nonempty" (eq-facts) (choice))
!(no-axiom "choice, when Nonempty has another type"
  (let* (((cons $i (cons $_c $more)) (nonempty 1 0 false ("Nonempty" "intro"))) ($c (kernel:name ("Nonempty"))) ($t (a-type)))
    (cons $i (cons (Constant $c () $t) $more))) (choice))

; Quot.sound and the quotient.
(= (sound) (library-axiom ("Quot" "sound")))
!(answers "Quot.sound" (collapse (with (cons (constant ("Quot")) (eq-facts)) (Verdict (sound)))) (TheLibrarys))
!(no-axiom "Quot.sound without the quotient" (eq-facts) (sound))
!(answers "an axiom of another name is an assumption"
  (collapse (let $c (other) (with (logic) (Verdict (Constant $c () 5))))) (AnAssumption))

; ---- The quotient. Its records are written as the library has them.
(= (quotient-record $kind $c $us $t)
   (let* (($n (name $c)) ($ps (parameters $us)) ($i (term $t)))
     (declare "quot" ((JsonPair "kind" $kind) (JsonPair "levelParams" $ps) (JsonPair "name" $n) (JsonPair "type" $i)))))
(= (relation) (Pi 0 (Pi 1 (Sort Zero))))
(= (quot-type) (Pi (Sort (Param 0)) (Pi (relation) (Sort (Param 0)))))
(= (mk-type) (Pi (Sort (Param 0)) (Pi (relation) (Pi 1 (App (App (Const ("Quot") ((Param 0))) 2) 1)))))
(= (quot $x) (App (App (Const ("Quot") ((Param 0))) $x) (one-less $x)))
(= (one-less $x) (- $x 1))
(= (ind-type)
   (Pi (Sort (Param 0)) (Pi (relation) (Pi (Pi (quot 1) (Sort Zero))
     (Pi (Pi 2 (App 1 (App (App (App (Const ("Quot" "mk") ((Param 0))) 3) 2) 0))) (Pi (quot 3) (App 2 0)))))))
; Every question is asked while the equality is known, and forgotten with all that it declares.
(= (quotient-with $facts $questions)
   (let* (($_a (kernel:each Add $facts)) ($found (ask-all $questions))
          ($all (collapse (match &kernel:constants (Constant $c $ps $t) (Constant $c $ps $t)))) ($_r (kernel:each Forget $all))
          ($inductives (collapse (match &kernel:inductives (Inductive $d $says $ks) (Inductive $d $says $ks))))
          ($_i (kernel:each Forget $inductives)) ($_heard (remove-atom &kernel:file (At "quot" $_kind $_c)))
          ($_e (remove-atom &kernel:equations (Equation $_c1 $_k1 $_ps1 $_l1 $_r1 $_t1))))
     $found))
(= (ask-all $questions)
   (case $questions ((() ()) ((cons $q $more) (cons (collapse (asked $q)) (ask-all $more))))))
(= (type-record) (Quotient "type" ("Quot") 1 (quot-type)))
(= (mk-record) (Quotient "ctor" ("Quot" "mk") 1 (mk-type)))
(= (ind-record) (Quotient "ind" ("Quot" "ind") 1 (ind-type)))
!(answers "the quotient's records"
  (collapse (quotient-with (eq-facts) ((type-record) (mk-record) (ind-record)))) ((Accepted) (Stored) (Stored)))
!(answers "another order, and some missing"
  (collapse (quotient-with (eq-facts) ((type-record) (ind-record) (mk-record)))) ((Accepted) (Stored) (Stored)))
!(answers "a let in a record"
  (collapse (quotient-with (eq-facts) ((type-record) (Quotient "ctor" ("Quot" "mk") 1 (Let (Sort (Succ Zero)) (Sort Zero) (mk-type)))))) ((Accepted) ()))
!(answers "a constructor before the type" (collapse (quotient-with (eq-facts) ((mk-record) (type-record)))) (() (Accepted)))
!(answers "the type twice" (collapse (quotient-with (eq-facts) ((type-record) (type-record)))) ((Accepted) ()))
!(answers "a constructor twice"
  (collapse (quotient-with (eq-facts) ((type-record) (mk-record) (mk-record)))) ((Accepted) (Stored) ()))
!(answers "another part twice"
  (collapse (quotient-with (eq-facts) ((type-record) (ind-record) (mk-record) (ind-record)))) ((Accepted) (Stored) (Stored) ()))
!(answers "another type"
  (collapse (quotient-with (eq-facts) ((type-record) (Quotient "ctor" ("Quot" "mk") 1 (quot-type))))) ((Accepted) ()))
; What is refused leaves nothing behind.
!(answers "another type, and then the right one"
  (collapse (quotient-with (eq-facts) ((Quotient "type" ("Quot") 1 (mk-type)) (type-record) (mk-record)))) (() (Accepted) (Stored)))
!(answers "another constructor, and then the right one"
  (collapse (quotient-with (eq-facts) ((type-record) (Quotient "ctor" ("Quot" "mk") 1 (quot-type)) (mk-record) (mk-record))))
  ((Accepted) () (Stored) ()))
!(answers "a name of another part"
  (collapse (quotient-with (eq-facts) ((type-record) (Quotient "ind" ("Quot" "mk") 1 (mk-type))))) ((Accepted) ()))
!(answers "the constructor under another name"
  (collapse (quotient-with (eq-facts) ((type-record) (Quotient "ctor" ("Quot" "other") 1 (mk-type))))) ((Accepted) ()))
!(answers "a level too many"
  (collapse (quotient-with (eq-facts) ((type-record) (Quotient "ctor" ("Quot" "mk") 2 (mk-type))))) ((Accepted) ()))
!(answers "a part that is none"
  (collapse (quotient-with (eq-facts) ((type-record) (Quotient "other" ("Quot" "mk") 1 (mk-type))))) ((Accepted) ()))
!(answers "no equality" (collapse (quotient-with () ((type-record)))) (()))
!(answers "an equality with another type"
  (collapse (let* (($r (kernel:name ("Eq" "refl"))) ($e (equality)) ($t (a-type)))
              (quotient-with ((eq-family ($r)) (Constant $e () $t) (constant ("Eq" "refl"))) ((type-record))))) (()))
!(answers "an equality with two constructors"
  (collapse (let* (($r (kernel:name ("Eq" "refl"))) ($o (other)))
              (quotient-with ((eq-family ($r $o)) (constant ("Eq")) (constant ("Eq" "refl"))) ((type-record))))) (()))
; The rule: a lifted function at a representative is the function at the element.
(= (rule-after-all)
   (let* (($_a (kernel:each Add (eq-facts))) ($_q (asked (type-record))) ($l (name ("Quot" "lift"))) ($m (name ("Quot" "mk")))
          ($i (step (Equation $l $m (Zero Zero)))) ((Proved $s $a $b $t) (kernel:line $i))
          ((Opened $xs $end) (lam-opened 6 0 () $a)) ((Opened $_ys $value) (lam-opened 6 0 () $b)) ((cons $x (cons $_h (cons $f $_more))) $xs))
     (== $value (kernel:node (App $f $x)))))
(= (lam-opened $count $n $xs $t)
   (if (== $count 0) (Opened $xs $t)
       (let* (((Lam $a $b) (kernel:form $t)) ($x (kernel:node (Local $n $a))))
         (lam-opened (- $count 1) (+ $n 1) (cons $x $xs) (kernel:open $b ($x))))))
!(holds "the rule of the quotient" (collapse (rule-after-all)))
!(summary library)
