!(import! &self "lean_accumulator.metta")
!(import! &self integer)
!(import! &self "proof/LiteralLaws.metta")

; Arithmetic on number literals. An operation is one step, and the reader
; computes its value, if the laws of its family hold in this file. The name
; of a constant only says which laws to try.

(= (lean:successor-form $n)
   (if (== $n 0) (lean:constant ("Nat" "zero") ())
       (App (lean:constant ("Nat" "succ") ()) (NatValue (- $n 1)))))

; A literal is the successor of the literal before it.
(= (lean:fold-number $n)
   (let (Reduced $_v $t $p) (lean:expand-number $n)
     (Reduced (NatValue $n) $t (lean:save ("Symm") ($p)))))

; Evaluate a term to a number literal, if it has one. An operation has one
; only when its operands do, so it is never unfolded to find out.
(= (lean:evaluate $a)
   (let (Spine $f $head $args) (lean:spine $a ())
     (case $head
       (((NatValue $_n) (let (Typed $t $p) (lean:infer $head) (Reduced $head $t $p)))
        ((Global ("Nat" "zero") () $_t $_r) (lean:fold-number 0))
        ((Global ("Nat" "rec") $_ls $_t (Recursor 3 0 $_role))
         (if (and (> (size-atom $args) 4) (== (lean:support $a) 0))
             (case (collapse (acc:entry $f $args))
               ((($answer) $answer)
                (() (lean:evaluate-next $a))))
             (lean:evaluate-next $a)))
        ((Global ("Nat" "succ") () $_t $_r)
         (let* (($x (car-atom $args)) ($inner (lean:ask (Evaluate $x)))
                ((Reduced (NatValue $n) $_type $_proof) $inner))
           (lean:go-on (lean:change-argument $f $x $inner) (lean:fold-number (+ $n 1)))))
        ((Global ("Nat" $name) () $_t (Definition $_h $_v))
         (if (lean:is-operation $name $args)
             (let (Some $found) (lean:try (Compute $name $args)) $found)
             (lean:evaluate-next $a)))
        ($_ (lean:evaluate-next $a))))))

(= (lean:evaluate-next $a)
   (let* ((false (== (lean:motion $a) Stuck)) ((Reduced $w $t $p) (lean:reduce $a)))
     (lean:go-on (Reduced $w $t $p) (lean:ask (Evaluate $w)))))

(= (lean:is-operation $name $args)
   (case (collapse (lean:operation $name))
     ((((Operation $_op $arity $_first $_kind)) (== (size-atom $args) $arity))
      ($_ false))))

; Compute an operation, if its laws hold here and all its operands are
; numbers. The equation starts at the operands as they are written. The operand
; that the definition looks at first comes first: if it is not a number, the
; others do not matter.
(= (lean:compute $name $args)
   (let* (((Operation $op $_arity $first $kind) (lean:operation $name))
          ($decisive (index-atom $args $first))
          ((Reduced (NatValue $_d) $_dt $_dp) (lean:ask (Evaluate $decisive)))
          ((Operands $numbers $equations) (lean:operands $args))
          ((Some (Licensed $family $_names)) (lean:try (Family $kind)))
          ($step (lean:save ("NatOp" $op $numbers) ($family)))
          ((Computed $value $type) (lean:at-operation $step $op $numbers))
          ($_result (case $value
                     (((NatValue $n) (if (< $n 4294967296) true
                                      (let $_ (collapse (lean:put &lean:numerals $step $n)) true)))
                      ($_ true))))
          ($c (lean:constant ("Nat" $name) ())) ($typed (lean:infer $c))
          ((Applied-to $term $literal $t $p) (lean:operands-changed $c $c $typed $args $equations)))
     (if (lean:identical $term $literal) (Reduced $value $type $step)
         (lean:go-on (Reduced $literal $t $p) (Reduced $value $type $step)))))

; The operands as numbers, and the equations that say so.
(= (lean:operands $args)
   (if (== $args ()) (Operands () ())
       (let* ((($x $others) (decons-atom $args)) ($equation (lean:ask (Evaluate $x)))
              ((Reduced (NatValue $n) $_t $_p) $equation)
              ((Operands $numbers $equations) (lean:operands $others)))
         (Operands (cons-atom $n $numbers) (cons-atom $equation $equations)))))

; Distinct argument expressions can name exactly the same licensed
; operation after evaluation. Its step already indexes the large numeral
; it produced. Reuse that result without evaluating the operation again.
(= (lean:at-operation $step $op $numbers)
   (if (or (== $op "pow") (== $op "shiftLeft"))
       (case (collapse (lean:get &lean:numerals $step))
         ((($n) (Computed (NatValue $n) (lean:constant ("Nat") ())))
          (() (lean:value $op $numbers))))
       (lean:value $op $numbers)))

; A power or a shift to the left pays for the size of its result, in words.
(= (lean:value $op $numbers)
   (let $charge (|-> ($bits) (lean:charge (integer:shift-right $bits 6)))
     (case (lean:result-of $op $numbers $charge)
       (((Number $n) (Computed (NatValue $n) (lean:constant ("Nat") ())))
        ((Truth $b) (Computed (lean:constant ("Bool" (if $b "true" "false")) ())
                              (lean:constant ("Bool") ())))))))

; From f = h and x = y to f x = h y, for each operand.
(= (lean:operands-changed $f $h $typed $args $equations)
   (if (== $args ()) (let (Typed $t $p) $typed (Applied-to $f $h $t $p))
       (let* ((($x $xs) (decons-atom $args)) (($equation $es) (decons-atom $equations))
              ((Reduced $y $t $q) $equation) ((Typed (Pi $a $b) $p) (lean:head $typed))
              ((Typed $_a $j) (lean:fit (Typed $t $q) $a))
              ($next (Typed ($b $x) (lean:save ("App") ($p $j)))))
         (lean:operands-changed (App $f $x) (App $h $y) $next $xs $es))))

; ---- Statements written with names. A statement is opened one layer at a
; time, like an expression of the file, with the values of the names that it
; mentions. A name that no binder introduced is a constant.
; Reuse the ordinary names of constants and literals. A second
; suspension around one leaf makes an independent search key.
(= (lean:statement $env $e)
   (case (collapse (lean:meaning $env $e))
     ((($value) $value)
      (() (case $e
            (((at $c $levels) (lean:constant (lean:name-of $c)
                               (lean:each (|-> ($l) (lean:level-number $env $l)) $levels)))
             ((lit $n) (NatValue $n))
             (Prop (Sort (lean:zero)))
             ((Sort $n) (Sort (lean:level-number $env $n)))
             ($_ (if (== (get-metatype $e) Symbol)
                     (lean:constant (lean:name-of $e) ())
                     (let (Mentions $names $values) (lean:mentions $env (lean:free-names $e))
                       (lean:suspend (Statement $names $e) $values))))))))))

(= (lean:open-statement $names $e $values)
   (let $env (lean:meanings $names $values)
     (case $e
       (((all $x $a $b) (Pi (lean:statement $env $a) (lean:statement-under $env $x $b)))
        ((fun $x $a $b) (Lam (lean:statement $env $a) (lean:statement-under $env $x $b)))
        ((proj $type $i $s) (Proj (lean:name-of $type) $i (lean:statement $env $s)))
        ((at $c $levels)
         (let $ls (lean:each (|-> ($l) (lean:level-number $env $l)) $levels)
           (lean:constant (lean:name-of $c) $ls)))
        ((argument $n $c) (lean:argument $n $c ()))
        ((argument $n $c $x) (lean:argument $n $c ((lean:statement $env $x))))
        ((lit $n) (NatValue $n))
        (Prop (Sort (lean:zero)))
        ((Sort $n) (Sort (lean:level-number $env $n)))
        ($_ (case (get-metatype $e)
              ((Expression
                (let* (((Split $f $end) (lean:split (- (size-atom $e) 1) $e)) ($x (car-atom $end))
                       ($function (if (== (size-atom $f) 1) (car-atom $f) $f)))
                  (App (lean:statement $env $function) (lean:statement $env $x))))
               (Symbol (lean:constant (lean:name-of $e) ()))
               ($_ (if (== $e 0) (lean:constant ("Nat" "zero") ())
                       (App (lean:constant ("Nat" "succ") ()) (lean:statement () (- $e 1))))))))))))

(= (lean:statement-under $env $x $b)
   (|-> ($v) (lean:statement (cons-atom (Is $x $v) $env) $b)))

(= (lean:name-of $symbol) (str:split "." (str:symbol->string $symbol)))

; The body of a definition applies something to arguments. Take the n-th.
(= (lean:argument $n $name $inputs)
   (let* (($c (lean:constant (lean:name-of $name) ()))
          ((Global $_c $_ls $_t (Definition $_h $body)) (lean:force $c))
          ((Spine $_f $_head $args) (lean:spine (lean:at $body $inputs) ())))
     (index-atom $args $n)))

; A level is a number, or the name of one.
(= (lean:level-number $env $n)
   (case (collapse (lean:meaning $env $n))
     ((($level) $level)
      (() (if (== $n 0) (lean:zero) (lean:succ (lean:level-number () (- $n 1))))))))

(= (lean:meaning $env $name)
   (let* ((($entry $others) (decons-atom $env)) ((Is $x $value) $entry))
     (if (== $x $name) $value (lean:meaning $others $name))))

(= (lean:meanings $names $values)
   (if (== $names ()) ()
       (let* ((($x $xs) (decons-atom $names)) (($v $vs) (decons-atom $values))
              ($rest (lean:meanings $xs $vs)))
         (cons-atom (Is $x $v) $rest))))

; Keep the first meaning of each name that is mentioned.
(= (lean:mentions $env $names)
   (if (or (== $env ()) (== $names ())) (Mentions () ())
       (let* ((($entry $others) (decons-atom $env)) ((Is $x $value) $entry)
              ($wanted (is-member $x $names))
              ($still (if $wanted (subtraction-atom $names ($x)) $names))
              ((Mentions $xs $vs) (lean:mentions $others $still)))
         (if $wanted (Mentions (cons-atom $x $xs) (cons-atom $value $vs)) (Mentions $xs $vs)))))

(= (lean:free-names $e)
   (case $e
     (((all $x $a $b) (lean:free-names-under $x $a $b))
      ((fun $x $a $b) (lean:free-names-under $x $a $b))
      ($_ (if (== (get-metatype $e) Expression) (lean:free-names-all $e) ($e))))))

(= (lean:free-names-under $x $a $b)
   (unique-atom (append (lean:free-names $a) (subtraction-atom (lean:free-names $b) ($x)))))

(= (lean:free-names-all $es)
   (if (== $es ()) ()
       (let ($e $others) (decons-atom $es)
         (unique-atom (append (lean:free-names $e) (lean:free-names-all $others))))))

; ---- Families of laws. Read the clauses in order, with the names known so far,
; and prove one role for each. The result is the step that cites them, and what
; its names mean.
(= (lean:prove-family $kind)
   (let* (((Family $_tag $_constant $clauses) (literal:family $kind))
          ($env (lean:each (|-> ($entry) (lean:abbreviation $entry)) (lean:notation)))
          ((Proved $meanings $keys $refs) (lean:prove-clauses $clauses $env () ())))
     (Licensed (lean:save ("Family" $kind $keys) $refs) $meanings)))

(= (lean:abbreviation ($x $e)) (Is $x (lean:statement () $e)))

(= (lean:prove-clauses $clauses $env $keys $refs)
   (if (== $clauses ()) (Proved $env $keys $refs)
       (let* ((($clause $others) (decons-atom $clauses))
              ((Meant $more $roles $steps) (lean:prove-clause $clause $env)))
         (lean:prove-clauses $others (append $more $env) (append $roles $keys)
                             (append $steps $refs)))))

; What a clause adds: meanings of names, and a role with the step that proves it.
(= (lean:prove-clause $clause $env)
   (case $clause
     (((family $key $kind)
       (let (Some (Licensed $step $meanings)) (lean:try (Family $kind))
         (Meant $meanings ($key) ($step))))
      ((abbrev $x $value) (Meant ((Is $x (lean:statement $env $value))) () ()))
      ((unfold $name $value)
       (let* (($c (lean:statement $env $name)) ($v (lean:statement $env $value))
              ((Typed $t $p) (lean:compare $c $v))
              (true (lean:answer-again (Reduce $c) (Reduced $v $t $p))))
         (Meant () () ())))
      ((have $x $vars $a $value)
       (let* (($t (lean:statement $env (lean:bind all $vars $a)))
              ($v (lean:statement $env (lean:bind fun $vars $value)))
              ((Typed $_t $p) (lean:check $v $t)))
         (Meant ((Is $x $v)) ($x) ($p))))
      ((law $key $vars $a $b $type)
       (Meant () ($key) ((lean:prove-law $env 0 () $vars $a $b $type)))))))

(= (lean:answer-again $question $answer)
   (let* (($space (get-state &lean:answers)) ($old (collapse (lean:get &lean:answers $question)))
          (true (lean:every (|-> ($data) (remove-atom $space (Entry $question $data))) $old)))
     (lean:add &lean:answers $question $answer)))

; All the variables of a clause, bound one after another.
(= (lean:bind $op $vars $body)
   (if (== $vars ()) $body
       (let* ((($var $others) (decons-atom $vars)) (($x $a) $var)
              ($rest (lean:bind $op $others $body)))
         ($op $x $a $rest))))

; A law holds for all values of its variables if it holds at new ones.
(= (lean:prove-law $env $n $xs $vars $a $b $type)
   (if (== $vars ())
       (let* (($equation (lean:compare (lean:statement $env $a) (lean:statement $env $b)))
              ((Typed $_t $p) (lean:fit $equation (lean:statement $env $type))))
         (Under $xs $p))
       (let* ((($var $others) (decons-atom $vars)) (($name $domain) $var)
              ($x (lean:variable $n (lean:statement $env $domain)))
              ($more (cons-atom (Is $name $x) $env)))
         (lean:prove-law $more (+ $n 1) (cons-atom $x $xs) $others $a $b $type))))

; ---- What the search knows of the operations.
; The operations: the name of the step, the number of operands, the operand that
; the definition looks at first, and the family.
(= (lean:operation $name)
   (case $name
     (("add" (Operation "add" 2 1 add))
      ("sub" (Operation "sub" 2 1 sub))
      ("mul" (Operation "mul" 2 1 mul))
      ("pow" (Operation "pow" 2 1 pow))
      ("shiftLeft" (Operation "shiftLeft" 2 1 shiftLeft))
      ("beq" (Operation "beq" 2 0 beq))
      ("ble" (Operation "ble" 2 0 ble))
      ("div" (Operation "div" 2 1 div))
      ("mod" (Operation "mod" 2 0 modWrap))
      ("modCore" (Operation "mod" 2 1 modCore))
      ("gcd" (Operation "gcd" 2 0 gcd))
      ("log2" (Operation "log2" 1 0 log2))
      ("land" (Operation "land" 2 0 land))
      ("lor" (Operation "lor" 2 0 lor))
      ("xor" (Operation "xor" 2 0 xor))
      ("shiftRight" (Operation "shiftRight" 2 1 shiftRight))
      ($_ (empty)))))

; The value, as the reader computes it. A power or a shift to the left pays
; for the size of its result first.
(= (lean:result-of $op $numbers $charge)
   (if (== (size-atom $numbers) 1) (lean:result-of-one $op (car-atom $numbers))
       (lean:result-of-two $op (index-atom $numbers 0) (index-atom $numbers 1) $charge)))

(= (lean:result-of-one $op $n)
   (case $op (("log2" (Number (max 0 (- (integer:bit-length $n) 1)))))))

(= (lean:result-of-two $op $m $n $charge)
   (case $op
     (("add" (Number (+ $m $n)))
      ("sub" (Number (max 0 (- $m $n))))
      ("mul" (Number (* $m $n)))
      ("pow" (Number (proof:power $m $n $charge)))
      ("shiftLeft" (Number (if (== $m 0) 0 (let true ($charge $n) (integer:shift-left $m $n)))))
      ("shiftRight" (Number (if (>= $n (integer:bit-length $m)) 0 (integer:shift-right $m $n))))
      ("beq" (Truth (== $m $n)))
      ("ble" (Truth (<= $m $n)))
      ("div" (Number (if (== $n 0) 0 (/ (- $m (% $m $n)) $n))))
      ("mod" (Number (lean:remainder $m $n)))
      ("gcd" (Number (lean:gcd $m $n)))
      ("land" (Number (integer:and $m $n)))
      ("lor" (Number (integer:or $m $n)))
      ("xor" (Number (integer:xor $m $n))))))

; Bound the size of the result before evaluating a power. A client
; supplies its own accounting function. Base zero and base one cost
; no work proportional to the exponent.
(= (proof:power $base $exponent $charge)
   (if (== $exponent 0) 1
       (if (<= $base 1) $base
           (let true ($charge (* $exponent (integer:bit-length $base)))
             (pow-math $base $exponent)))))

(= (lean:remainder $m $n) (if (== $n 0) $m (% $m $n)))
(= (lean:gcd $m $n) (if (== $m 0) $n (let $r (% $n $m) (lean:gcd $r $m))))

; How Lean writes x < y, x <= y, x - y, x + y, 0 and 1.
(= (lean:notation) (quote (
  (lt ((at LT.lt (0)) Nat instLTNat))
  (le ((at LE.le (0)) Nat instLENat))
  (minus ((at HSub.hSub (0 0 0)) Nat Nat Nat ((at instHSub (0)) Nat instSubNat)))
  (plus ((at HAdd.hAdd (0 0 0)) Nat Nat Nat ((at instHAdd (0)) Nat instAddNat)))
  (zero ((at OfNat.ofNat (0)) Nat (lit 0) (instOfNatNat (lit 0))))
  (one ((at OfNat.ofNat (0)) Nat (lit 1) (instOfNatNat (lit 1)))))))
