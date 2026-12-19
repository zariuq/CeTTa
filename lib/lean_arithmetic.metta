!(import! &self "proof/Naturals.metta")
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
        ((Global ("Nat" "zero") $_s () $_t $_r) (lean:fold-number 0))
        ((Global ("Nat" "succ") $_s () $_t $_r)
         (let* (($x (car-atom $args)) ($inner (lean:ask (Evaluate $x)))
                ((Reduced (NatValue $n) $_type $_proof) $inner))
           (lean:go-on (lean:change-argument $f $x $inner) (lean:fold-number (+ $n 1)))))
        ((Global ("Nat" $name) $_s () $_t (Definition $_i $_h $_v))
         (if (lean:is-operation $name $args)
             (let (Some $found) (lean:try (Compute $name $args)) $found)
             (lean:evaluate-next $a)))
        ($_ (lean:evaluate-next $a))))))

(= (lean:evaluate-next $a)
   (let* ((false (== (lean:motion $a) Stuck)) ((Reduced $w $t $p) (lean:reduce $a)))
     (lean:go-on (Reduced $w $t $p) (lean:ask (Evaluate $w)))))

(= (lean:is-operation $name $args)
   (case (collapse (literal:operation $name))
     ((((Operation $_op $arity $_first $_kind)) (== (size-atom $args) $arity))
      ($_ false))))

; Compute an operation, if its laws hold here and all its operands are
; numbers. The equation starts at the operands as they are written. The operand
; that the definition looks at first comes first: if it is not a number, the
; others do not matter.
(= (lean:compute $name $args)
   (let* (((Operation $op $_arity $first $kind) (literal:operation $name))
          ($decisive (index-atom $args $first))
          ((Reduced (NatValue $_d) $_dt $_dp) (lean:ask (Evaluate $decisive)))
          ((Operands $numbers $digits $equations) (lean:operands $args))
          ((Some (Licensed $family $_names)) (lean:try (Family $kind)))
          ($step (lean:save (append ("NatOp" $op) $digits) ((Closed $family))))
          ((Computed $value $type) (lean:value $op $numbers))
          ($c (lean:constant ("Nat" $name) ())) ($typed (lean:infer $c))
          ((Applied-to $term $literal $t $p) (lean:operands-changed $c $c $typed $args $equations)))
     (if (lean:identical $term $literal) (Reduced $value $type $step)
         (lean:go-on (Reduced $literal $t $p) (Reduced $value $type $step)))))

; The operands as numbers, and the equations that say so.
(= (lean:operands $args)
   (if (== $args ()) (Operands () () ())
       (let* ((($x $others) (decons-atom $args)) ($equation (lean:ask (Evaluate $x)))
              ((Reduced (NatValue $n) $_t $_p) $equation) ($text (str:number->string $n))
              ((Operands $numbers $digits $equations) (lean:operands $others)))
         (Operands (cons-atom $n $numbers) (cons-atom $text $digits)
                   (cons-atom $equation $equations)))))

; A power or a shift to the left pays for the size of its result, in words.
(= (lean:value $op $numbers)
   (let $charge (|-> ($bits) (lean:charge (integer:shift-right $bits 6)))
     (case (literal:value $op $numbers $charge)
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
(= (lean:statement $env $e)
   (case (collapse (lean:meaning $env $e))
     ((($value) $value)
      (() (let (Mentions $names $values) (lean:mentions $env (lean:free-names $e))
            (lean:suspend (Statement $names $e) $values))))))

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
          ((Global $_c $_s $_ls $_t (Definition $_i $_h $body)) (lean:force $c))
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
   (let* (((Family $tag $constant $clauses) (literal:family $kind))
          ($text (str:symbol->string $tag))
          ($env (lean:each (|-> ($entry) (lean:abbreviation $entry)) (literal:notation)))
          ((Proved $meanings $keys $refs) (lean:prove-clauses $clauses $env () ()))
          ($data (if (== $constant None) ("Family" $text)
                     (let $name (lean:name-of $constant) ("Family" $text (JsonArray $name))))))
     (Licensed (lean:save $data ((Roles $keys $refs))) $meanings)))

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
   (let* (($rows (get-state &lean:answers)) ($old (collapse (lean:get &lean:answers $question)))
          (true (lean:every (|-> ($data) (remove-atom $rows (row $question $data))) $old)))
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
