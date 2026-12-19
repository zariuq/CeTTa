; A streaming source adapter for declarations in lean4export
; 3.1.0. Read shared expression indices once, then open a referenced body
; in its actual environment. A proposed proof is checked separately
; against the original export. No parser result confers authority.
!(import! &self "lean_evidence.metta")
!(import! &self "lean_prelude.metta")
!(import! &self "proof/StandardAxioms.metta")
!(import! &self system)
!(import! &self str)

(= (lean:field $r $key)
   (let (JsonMatchesV1 ($x)) (json:get-all $r $key) $x))

(= (lean:name-in $r $key) (lean:get &lean:names (lean:field $r $key)))

(= (lean:names-of $ids) (lean:each (|-> ($i) (lean:get &lean:names $i)) $ids))

(= (lean:child $r $key) (lean:get &lean:references (lean:field $r $key)))

; Start a file. These tables hold what was read and what was admitted.
(= (lean:source)
   (let* (($_read (lean:renew (&lean:names &lean:levels &lean:references &lean:expressions
                               &lean:shared &lean:annotated)))
          ($_admitted (lean:renew (&lean:constants &lean:hidden &lean:clauses &lean:structures)))
          ($_proof (lean:new-proof)) ($_graph (change-state! &lean:graph 0))
          ($_name (lean:put &lean:names 0 ())))
     (lean:put &lean:levels 0 (lean:zero))))

(= (lean:component $kind $r)
   (let $prefix (lean:name-in $r "pre")
     (case $kind
       (("str" (append $prefix ((lean:field $r "str"))))
        ("num" (append $prefix ((lean:field $r "i"))))))))

; ---- Levels. A parameter is read by name.
(= (lean:level-entry $key $x)
   (case $key
     (("param" (UName (lean:get &lean:names $x)))
      ("succ" (lean:succ (lean:get &lean:levels $x)))
      ("max" (lean:max (lean:operand 0 $x) (lean:operand 1 $x)))
      ("imax" (lean:imax (lean:operand 0 $x) (lean:operand 1 $x))))))

(= (lean:operand $i (JsonArray $ids)) (lean:get &lean:levels (index-atom $ids $i)))

; Apply a function to the parameters of a level.
(= (lean:map-level $f $l)
   (case $l
     (((lean:zero) $l)
      ((lean:succ $u) (lean:succ (lean:map-level $f $u)))
      ((lean:max $a $b) (lean:max (lean:map-level $f $a) (lean:map-level $f $b)))
      ((lean:imax $a $b) (lean:imax (lean:map-level $f $a) (lean:map-level $f $b)))
      ($_ ($f $l)))))

; The values US stand for the parameters in the levels of a declaration. While it is
; proved itself, they are its own parameters, by number.
(= (lean:at-parameters $us $ls)
   (lean:each (|-> ($l) (lean:map-level (|-> ($x) (lean:parameter $us $x)) $l)) $ls))

(= (lean:parameter $us (UName $name))
   (case $us
     (((Parameters $keys) (lean:param (proof:index $keys $name)))
      ($_ (proof:lookup $us $name)))))

; ---- References. An expression of the file is referred to by one of
;   (Index I)                 a variable
;   (LevelRef U)              the sort of a level
;   (Citation NAME US MARKS)  a constant at levels
;   (Ref ID READS MARKS)      any other expression, stored as ID
; READS is what the expression reads from its surroundings: the relative indices
; of its variables, innermost first, and the names of its universe parameters.
(= (lean:reads $ref)
   (case $ref
     (((Index $n) (Reads ($n) ()))
      ((LevelRef $u) (Reads () (lean:level-reads $u)))
      ((Citation $_name $ls $_marks) (Reads () (lean:levels-read $ls)))
      ((Ref $_i $reads $_marks) $reads))))

(= (lean:level-reads $l)
   (case $l
     (((UName $_name) ($l))
      ((lean:succ $u) (lean:level-reads $u))
      ((lean:max $a $b) (lean:merge (lean:level-reads $a) (lean:level-reads $b)))
      ((lean:imax $a $b) (lean:merge (lean:level-reads $a) (lean:level-reads $b)))
      ($_ ()))))

(= (lean:levels-read $ls)
   (if (== $ls ()) ()
       (let ($l $others) (decons-atom $ls)
         (lean:merge (lean:level-reads $l) (lean:levels-read $others)))))

(= (lean:merge $a $b)
   (if (or (== $a $b) (== $b ())) $a
       (if (== $a ()) $b (unique-atom (msort (append $a $b))))))

(= (lean:union (Reads $is $xs) (Reads $js $ys))
   (Reads (lean:merge $is $js) (lean:merge $xs $ys)))

; Leave a binder. The variable it binds is the innermost one.
(= (lean:outside (Reads $is $xs))
   (let $outer (if (lean:bound (Reads $is $xs)) (cdr-atom $is) $is)
     (Reads (lean:shifted -1 $outer) $xs)))

(= (lean:shifted $by $is)
   (if (== $is ()) ()
       (let* ((($i $others) (decons-atom $is)) ($j (+ $i $by)) ($rest (lean:shifted $by $others)))
         (cons-atom $j $rest))))

(= (lean:bound (Reads $is $_xs)) (if (== $is ()) false (== (car-atom $is) 0)))

; Inside a binder the new variable is the innermost read, whether it is
; used or not.
(= (lean:inside (Reads $is $xs)) (Reads (cons-atom 0 (lean:shifted 1 $is)) $xs))

; A let is read as its body with the value in place. The value counts only
; where the body uses it.
(= (lean:reads-of $node)
   (case $node
     (((Projection $_name $_i $s) (lean:reads $s))
      ((Apply $f $x) (lean:union (lean:reads $f) (lean:reads $x)))
      ((Binder $_op $a $b) (lean:union (lean:reads $a) (lean:outside (lean:reads $b))))
      ((Binding $_t $v $b)
       (let $body (lean:reads $b)
         (lean:union (if (lean:bound $body) (lean:reads $v) (Reads () ()))
                     (lean:outside $body))))
      ($_ (Reads () ())))))

; What the annotations of an expression read as well: the types of its lets, and the
; values that are not used.
(= (lean:all-reads $ref)
   (if (lean:marked Let $ref) (let (Source $_e $all) (lean:get &lean:annotated $ref) $all)
       (lean:reads $ref)))

(= (lean:all-reads-of $node)
   (case $node
     (((Projection $_name $_i $s) (lean:all-reads $s))
      ((Apply $f $x) (lean:union (lean:all-reads $f) (lean:all-reads $x)))
      ((Binder $_op $a $b) (lean:union (lean:all-reads $a) (lean:outside (lean:all-reads $b))))
      ((Binding $t $v $b)
       (lean:union (lean:union (lean:all-reads $t) (lean:all-reads $v))
                   (lean:outside (lean:all-reads $b)))))))

; Replace every read by its position among the values of the enclosing
; expression, so that opening a term only selects. Variables come first.
; Often a part reads exactly what the whole does.
(= (lean:place (Reads $is $xs) $ref)
   (case $ref
     (((Index $n) (Slot (proof:index $is $n)))
      ((LevelRef $u) (SortAt (lean:place-level $is $xs $u)))
      ((Citation $name $ls $_marks)
       (CitationAt $name (lean:each (|-> ($l) (lean:place-level $is $xs $l)) $ls)))
      ((Ref $i (Reads $js $ys) $_marks)
       (if (and (== $is $js) (== $xs $ys)) (Part $i All)
           (Part $i (lean:positions 0 (append $is $xs) (append $js $ys))))))))

(= (lean:place-level $is $xs $l)
   (lean:map-level (|-> ($name) (Slot (+ (size-atom $is) (proof:index $xs $name)))) $l))

; Both lists are in one order, so a single walk finds every position.
(= (lean:positions $at $reads $uses)
   (if (== $uses ()) ()
       (let* ((($read $others) (decons-atom $reads)) ($next (+ $at 1)))
         (if (== $read (car-atom $uses))
             (cons-atom $at (lean:positions $next $others (cdr-atom $uses)))
             (lean:positions $next $others $uses)))))

(= (lean:placed $reads $node)
   (case $node
     (((Projection $name $i $s) (Projection $name $i (lean:place $reads $s)))
      ((Apply $f $x) (Apply (lean:place $reads $f) (lean:place $reads $x)))
      ((Binder $op $a $b)
       (Binder $op (lean:place $reads $a) (lean:place (lean:inside $reads) $b)))
      ((Binding $_t $v $b)
       (Zeta (if (lean:bound (lean:reads $b)) (lean:place $reads $v) Unread)
             (lean:place (lean:inside $reads) $b)))
      ($_ $node))))

; What occurs anywhere in an expression: a let (Let), a name under _nested, which
; Lean keeps for itself (Reserved), or a constant that rests on an axiom or an
; opaque constant (Hidden).
(= (lean:marks $ref)
   (case $ref
     (((Ref $_i $_reads $marks) $marks)
      ((Citation $_name $_ls $marks) $marks)
      ($_ ()))))

(= (lean:marked $mark $ref) (is-member $mark (lean:marks $ref)))

(= (lean:marks-of $node)
   (case $node
     (((Projection $name $_i $s) (lean:merge (lean:marks-of-name $name) (lean:marks $s)))
      ((Apply $f $x) (lean:merge (lean:marks $f) (lean:marks $x)))
      ((Binder $_op $a $b) (lean:merge (lean:marks $a) (lean:marks $b)))
      ((Binding $t $v $b)
       (lean:merge (Let) (lean:merge (lean:marks $t) (lean:merge (lean:marks $v) (lean:marks $b)))))
      ($_ ()))))

(= (lean:marks-of-name $name)
   (lean:merge (if (== $name ()) () (if (== (car-atom $name) "_nested") (Reserved) ()))
               (if (== (collapse (lean:get &lean:hidden $name)) ()) () (Hidden))))

; ---- Records of expressions, names and levels. An expression that is not used needs
; no proof, so nothing is checked here. The names of bound variables are only for
; display, and left out.
(= (lean:node (JsonPair $a $u) (JsonPair $b $v))
   (if (is-member $a ("in" "il" "ie")) (lean:enter $a $u $b $v) (lean:enter $b $v $a $u)))

(= (lean:enter $table $id $tag $x)
   (case $table
     (("in" (lean:put &lean:names $id (lean:component $tag $x)))
      ("il" (lean:put &lean:levels $id (lean:level-entry $tag $x)))
      ("ie" (lean:put-expression $id (lean:expression-entry $tag $x))))))

(= (lean:expression-entry $tag $x)
   (case $tag
     (("sort" (LevelRef (lean:get &lean:levels $x)))
      ("bvar" (Index $x))
      ("natVal" (Numeral $x))
      ("strVal" (StringRef $x))
      ("proj" (Projection (lean:name-in $x "typeName") (lean:field $x "idx")
                          (lean:child $x "struct")))
      ("app" (Apply (lean:child $x "fn") (lean:child $x "arg")))
      ("lam" (lean:binder-entry Lam $x))
      ("forallE" (lean:binder-entry Pi $x))
      ("const"
       (let* (((JsonArray $ids) (lean:field $x "us")) ($name (lean:name-in $x "name"))
              ($ls (lean:each (|-> ($i) (lean:get &lean:levels $i)) $ids)))
         (Citation $name $ls (lean:marks-of-name $name))))
      ("letE" (Binding (lean:child $x "type") (lean:child $x "value") (lean:child $x "body")))
      ("mdata" (Same (lean:child $x "expr"))))))

(= (lean:binder-entry $head $x)
   (Binder $head (lean:child $x "type") (lean:child $x "body")))

; Keep the source form of the expressions that contain a let, for the proofs
; of their annotations.
(= (lean:put-expression $i $e)
   (case $e
     (((Same $ref) (lean:put &lean:references $i $ref))
      ((Index $_n) (lean:put &lean:references $i $e))
      ((LevelRef $_u) (lean:put &lean:references $i $e))
      ((Citation $_name $_ls $_marks) (lean:put &lean:references $i $e))
      ($_ (let* (($reads (lean:reads-of $e)) ($placed (lean:placed $reads $e))
                 ($marks (lean:marks-of $e)) ($let (is-member Let $marks))
                 ($id (if $let (lean:write $i $placed) (lean:shared $i $placed)))
                 ($ref (Ref $id $reads $marks)) (true (lean:put &lean:references $i $ref)))
            (if $let (lean:put &lean:annotated $ref (Source $e (lean:all-reads-of $e))) true))))))

(= (lean:write $i $placed) (let true (lean:put &lean:expressions $i $placed) $i))

; A placed expression does not say how far away its variables are bound.
; Store it once for all the places that write it. An expression with a let
; keeps an entry of its own, since placing it erases an annotation.
(= (lean:shared $i $placed)
   (case (collapse (lean:get &lean:shared $placed))
     ((($known) $known)
      (() (let true (lean:add &lean:shared $placed $i) (lean:write $i $placed))))))

; ---- Opening. The source uses relative indices. Resolve each to the corresponding
; argument here. Neither beta reduction nor comparison manipulates those
; indices in the evaluator.
(= (lean:pending $us $env $ref)
   (case $ref
     (((Index $n) (index-atom $env $n))
      ((LevelRef $u) (Sort (car-atom (lean:at-parameters $us ($u)))))
      ((Citation $name $ls $_marks) (lean:constant $name (lean:at-parameters $us $ls)))
      ((Ref $i (Reads $is $xs) $_marks)
       (lean:suspend $i (append (lean:select $env $is) (lean:at-parameters $us $xs)))))))

; This is not lean:each, whose function would carry the whole environment to every slot.
(= (lean:select $env $slots)
   (if (== $slots ()) ()
       (let* ((($i $others) (decons-atom $slots)) ($value (index-atom $env $i))
              ($rest (lean:select $env $others)))
         (cons-atom $value $rest))))

(= (lean:constant $name $ls) (lean:suspend (Constant $name) $ls))

; The value of a part, from those of the enclosing expression.
(= (lean:part $env $part)
   (case $part
     (((Slot $i) (index-atom $env $i))
      ((Part $i $slots) (lean:suspend $i (if (== $slots All) $env (lean:select $env $slots))))
      ((CitationAt $name $ls)
       (lean:constant $name (lean:each (|-> ($l) (lean:level-at $env $l)) $ls)))
      ((SortAt $u) (Sort (lean:level-at $env $u)))
      (Unread Unread))))

(= (lean:level-at $env $u)
   (lean:map-level (|-> ($slot) (let (Slot $i) $slot (index-atom $env $i))) $u))

(= (lean:open-term $code $env)
   (case $code
     (((Constant $name) (lean:instance $name $env))
      ((Statement $names $e) (lean:open-statement $names $e $env))
      ((Over $body) (lean:open-over $body $env))
      (Applied
       (let* (($a (index-atom $env 0)) ($x (index-atom $env 1)))
         (Lam $a (|-> ($y) (App $x $y)))))
      ($i (lean:open-node (lean:get &lean:expressions $i) $env)))))

(= (lean:instance $name $ls)
   (let* (((Declared $slot $keys $type $role) (lean:get &lean:constants $name))
          ($us (proof:environment $keys $ls)) ($t (lean:pending $us () $type)))
     (case $role
       (((Equation $i $height $value)
         (Global $name $slot $ls $t (Definition $i $height (lean:pending $us () $value))))
        ((Proved $value) (Global $name $slot $ls $t (Theorem $us $value)))
        ($_ (Global $name $slot $ls $t $role))))))

(= (lean:open-node $node $env)
   (case $node
     (((Apply $f $x) (App (lean:part $env $f) (lean:part $env $x)))
      ((Projection $name $j $s) (Proj $name $j (lean:part $env $s)))
      ((Numeral $text)
       (let* ((false (== $text "")) (true (str:is-all-in digit $text))
              (true (lean:get &lean:structures Naturals)))
         (NatValue (str:string->number $text))))
      ((StringRef $text) (StrValue $text))
      ((Zeta $value $body)
       (let $v (lean:part $env $value) (lean:part (cons-atom $v $env) $body)))
      ((Binder Lam $a $b)
       (Lam (lean:part $env $a) (|-> ($x) (lean:part (cons-atom $x $env) $b))))
      ((Binder Pi $a $b)
       (Pi (lean:part $env $a) (|-> ($x) (lean:part (cons-atom $x $env) $b)))))))

; ---- Proofs of a declaration. What was found for the earlier ones is kept, until the
; tables hold more than one question may ask for. Then start anew, before any term
; of this declaration is written: the numbers of the old ones are given out again.
(= (lean:begin $budget)
   (let $_ (if (> (get-state &lean:next) $budget) (lean:new-proof) true)
     (lean:allow $budget "no-evidence")))

; Each question has the whole allowance.
(= (lean:allow $budget $phase)
   (let* (($_phase (change-state! &lean:phase $phase)) ($_refused (lean:renew (&lean:refused))))
     (change-state! &lean:left $budget)))

(= (lean:prove $budget $phase $v $t)
   (let* (($_ (lean:allow $budget $phase)) ((Typed $_t $root) (lean:check $v $t)))
     (lean:finish $root)))

(= (lean:finish $root)
   (let* (($lines (lean:publish $root)) ($_ (change-state! &lean:phase "no-evidence"))) $lines))

; The proofs of the lets of an expression. For (let x : T := v in b) the proof says that
; v has the type T, as a closed statement about functions of the variables that T and v
; mention. A part that was met before with the same values needs nothing new. Here the
; values count that the annotations read, not only those that the term does.
(= (lean:annotations $budget $us $env $ref)
   (if (lean:marked Let $ref)
       (let* (((Source $e (Reads $is $xs)) (lean:get &lean:annotated $ref))
              ($values (append (lean:select $env $is) (lean:at-parameters $us $xs))))
         (if (lean:new-part (Of $ref $values))
             (lean:annotations-of $budget $us $env $e (lean:supports $values)) ()))
       ()))

(= (lean:new-part $part)
   (if (== (collapse (lean:get &lean:met $part)) ()) (lean:add &lean:met $part ()) false))

; LEVEL is the first one above the variables of all these values.
(= (lean:annotations-of $budget $us $env $e $level)
   (case $e
     (((Projection $_name $_i $s) (lean:annotations $budget $us $env $s))
      ((Apply $f $x)
       (append (lean:annotations $budget $us $env $f) (lean:annotations $budget $us $env $x)))
      ((Binder $_op $a $b)
       (let* (($x (lean:variable $level (lean:pending $us $env $a)))
              ($before (lean:annotations $budget $us $env $a)))
         (append $before (lean:annotations $budget $us (cons-atom $x $env) $b))))
      ((Binding $a $value $b)
       (let* (($t (lean:pending $us $env $a)) ($v (lean:pending $us $env $value))
              ($before (append (lean:annotations $budget $us $env $a)
                               (lean:annotations $budget $us $env $value)))
              ($own (lean:annotation $budget $v $t)))
         (append (append $before $own) (lean:annotations $budget $us (cons-atom $v $env) $b)))))))

(= (lean:annotation $budget $v $t)
   (let* (($_ (lean:allow $budget "annotation")) ((Typed $_t $p) (lean:check $v $t))
          ($xs (lean:merge (lean:variables $v) (lean:variables $t)))
          ($root (lean:closed (reverse $xs) $p)))
     (if (lean:new-part $root) ((lean:finish $root)) ())))

; The function of the variables XS, innermost first, with the body that P is about.
(= (lean:closed $xs $p)
   (if (== $xs ()) $p
       (let* ((($x $others) (decons-atom $xs))
              ((Typed (Sort $_u) $domain) (lean:head (lean:infer (lean:type-of $x)))))
         (lean:closed $others (lean:save ("Lam") ($domain (Under ($x) $p)))))))

; The variables that a term mentions and those that their types mention, outermost first.
(= (lean:variables $e)
   (case $e
     (((Local $_n $_step) (lean:merge (lean:variables (lean:type-of $e)) ($e)))
      ((Delayed $k $_id) (if (== $k 0) () (lean:the &lean:variables $e)))
      ((App $f $x) (lean:merge (lean:variables $f) (lean:variables $x)))
      ((Proj $_r $_i $s) (lean:variables $s))
      ($_ ()))))

(= (lean:make &lean:variables (Delayed $_k $id))
   (let (Of $_code $env) (lean:get &lean:readings $id) (lean:variables-of $env)))

(= (lean:variables-of $es)
   (if (== $es ()) ()
       (let ($e $others) (decons-atom $es)
         (lean:merge (lean:variables $e) (lean:variables-of $others)))))

(= (lean:proofs-once $kind $us $type $value $budget)
   (let* (($t (lean:pending $us () $type)) ($v (lean:pending $us () $value))
          ($formation (if (== $kind "thm") (lean:prove $budget "formation" $t (Sort (lean:zero)))
                          (JsonArray ())))
          ($proof (lean:prove $budget "value" $v $t)) ($_lets (lean:renew (&lean:met)))
          ($lets (append (lean:annotations $budget $us () $type)
                         (lean:annotations $budget $us () $value))))
     (Proofs $formation $proof $lets)))

; If that fails and a recursion was held up by a proof, try once more with another
; proof in its place. One that rests on an axiom or an opaque constant need not have a
; constructor form.
(= (lean:proofs $kind $us $type $value $hidden $budget)
   (let* (($graph (get-state &lean:graph)) ($_first (change-state! &lean:proofs Opaque))
          ($found (collapse (lean:proofs-once $kind $us $type $value $budget)))
          ($held (and (== (get-state &lean:proofs) Wanted) (> (get-state &lean:left) 0))))
     (if (not (== $found ())) (car-atom $found)
         (if (not $held) (empty)
             (let* (($_new (lean:new-proof)) ($_graph (change-state! &lean:graph $graph))
                    ($_second (change-state! &lean:proofs (if $hidden Unfolded Rebuilt))))
               (lean:proofs-once $kind $us $type $value $budget))))))

; ---- Declarations. Prove every value before installing its name. Only a transparent
; definition publishes an equation. Only a theorem must inhabit Prop.
(= (lean:declaration $kind $record (History $mono $index) $budget)
   (let* (((Signature $name $keys $type) (lean:signature $record))
          ($value (lean:child $record "value")) ($slot (lean:slot $mono $keys))
          ($marks (lean:merge (lean:marks $type) (lean:marks $value)))
          ($hidden (or (== $kind "opaque") (is-member Hidden $marks)))
          ((Proofs $formation $proof $lets)
           (lean:proofs $kind (Parameters $keys) $type $value $hidden $budget))
          ($role (case $kind (("def" (Equation $index (lean:height $record) $value))
                              ("thm" (Proved $value))
                              ($_ Opaque))))
          (true (lean:declare $name (Declared $slot $keys $type $role) $hidden)))
     (lean:packet (History $slot (+ $index 1)) $name $keys $formation $proof $lets)))

(= (lean:signature $record)
   (let* (((JsonArray $params) (lean:field $record "levelParams")) ($keys (lean:names-of $params))
          (true (== (size-atom $keys) (size-atom (unique-atom $keys)))))
     (Signature (lean:name-in $record "name") $keys (lean:child $record "type"))))

; The slot of a constant without universe parameters is its number among these.
(= (lean:slot $mono $keys) (if (== $keys ()) (+ $mono 1) $mono))

; A definition stands above the ones that it uses. The export says how high.
; This only decides which side of a comparison is unfolded first.
(= (lean:height $record)
   (case (lean:field $record "hints")
     (((JsonObject ((JsonPair "regular" $n))) $n)
      ("abbrev" 1000000)
      ($_ 0))))

(= (lean:packet $history $name $keys $formation $proof $lets)
   (let* (($arity (size-atom $keys)) ($fields ((JsonArray $name) $arity $formation $proof)))
     (Proposed $history
       (JsonArray (if (== $lets ()) $fields (append $fields ((JsonArray $lets))))))))

; Every name is declared once. Those of the quotient belong to its records. A
; constant is hidden if it rests on an axiom or an opaque constant.
(= (lean:declare $name $declared $hidden)
   (if (is-member $name (("Quot") ("Quot" "mk") ("Quot" "lift") ("Quot" "ind")))
       (lean:refuse "reserved-name")
       (let true (lean:put &lean:constants $name $declared)
         (if $hidden (lean:put &lean:hidden $name true) true))))

; Stop at this declaration, and say why.
(= (lean:refuse $reason) (let $_ (change-state! &lean:phase $reason) (empty)))

; Only the formation of an axiom can be proved here. Admitting the assumption belongs
; to the verifier's policy, which defaults to a sealed environment.
(= (lean:assumption $record (History $mono $index) $budget)
   (let* (((Signature $name $keys $type) (lean:signature $record)) ($us (Parameters $keys))
          (true (lean:as-standard $name $keys $type)) ($slot (lean:slot $mono $keys))
          ((Typed (Sort $u) $p) (lean:head (lean:infer (lean:pending $us () $type))))
          ($sort (JsonArray ("axiom" (lean:level-code $u)))) ($proof (lean:finish $p))
          ($_lets (lean:renew (&lean:met))) ($lets (lean:annotations $budget $us () $type))
          (true (lean:declare $name (Declared $slot $keys $type Opaque) true)))
     (lean:packet (History $slot (+ $index 1)) $name $keys $sort $proof $lets)))

; ---- Inductive blocks. Keep direct references to the exported types and the right side
; of each computation. The verifier regenerates the whole block before
; consuming any use of its declarations or equations.
(= (lean:block $r (History $mono $index))
   (let* (((JsonArray $types) (lean:field $r "types")) ((JsonArray $ctors) (lean:field $r "ctors"))
          ((JsonArray $recs) (lean:field $r "recs"))
          ((Signature $name $keys $_type) (lean:signature (car-atom $types)))
          (true (lean:every (|-> ($t) (lean:install-family $t)) $types))
          (true (lean:every (|-> ($c) (lean:install-constructor $c)) $ctors))
          (true (lean:every (|-> ($t) (lean:install-structure $t)) $types))
          (true (lean:install-recursors $index $types (lean:in-order $types $recs) 0))
          ($_literals (collapse (lean:naturals))))
     (lean:packet (History $mono (+ $index 1)) $name $keys (JsonArray ()) (JsonArray ()) ())))

(= (lean:install $record $role)
   (let (Signature $name $keys $type) (lean:signature $record)
     (lean:declare $name (Declared 0 $keys $type $role) (lean:marked Hidden $type))))

; The types of a block mention no name that Lean keeps for itself.
(= (lean:unreserved $record)
   (if (lean:marked Reserved (lean:child $record "type")) (lean:refuse "reserved-name") true))

(= (lean:install-family $t)
   (let* ((true (lean:unreserved $t)) ((JsonArray $ids) (lean:field $t "ctors")))
     (lean:install $t (FamilyOf (lean:names-of $ids)))))

(= (lean:install-constructor $c)
   (let* ((true (lean:unreserved $c)) ($family (lean:name-in $c "induct")))
     (lean:install $c
       (ConstructorOf $family (lean:field $c "numParams") (lean:field $c "numFields")))))

; A type with one constructor has projections. If it has no indices and does not occur
; in its own fields, its elements are also equal to the constructor applied to
; theirs.
(= (lean:install-structure $t)
   (let* (($family (lean:name-in $t "name")) ($ni (lean:field $t "numIndices"))
          ($eta (and (== $ni 0) (== (lean:field $t "isRec") false)))
          ((Declared $_0 $_1 $_2 (FamilyOf $ctors)) (lean:get &lean:constants $family)))
     (if (== (size-atom $ctors) 1)
         (let* (($ctor (car-atom $ctors))
                ((Declared $_3 $_4 $_5 $role) (lean:get &lean:constants $ctor))
                ((ConstructorOf $_6 $np $nf) $role))
           (lean:put &lean:structures $family (Structure $ctor $np $ni $nf $eta)))
         true)))

; The computation rules of a block are numbered through: the rules of T.rec for
; each type T of the block, then those of rec_1, rec_2, .. for the types that
; are nested in it. The export may list the recursors in another order.
(= (lean:install-recursors $block $types $recs $number)
   (if (== $recs ()) true
       (let* ((($placed $others) (decons-atom $recs)) (($_place $rec) $placed)
              ((JsonArray $rules) (lean:field $rec "rules")) ($np (lean:field $rec "numParams"))
              ($n (+ $np (+ (lean:field $rec "numMotives") (lean:field $rec "numMinors"))))
              ($role (Recursor $block $n (lean:field $rec "numIndices")
                               (lean:only-form $types $rec $np $rules)))
              (true (lean:install $rec $role))
              (true (lean:install-clauses (lean:name-in $rec "name") $rules $number)))
         (lean:install-recursors $block $types $others (+ $number (size-atom $rules))))))

(= (lean:in-order $types $recs)
   (msort (lean:each (|-> ($rec) (let $place (lean:place-of $types (lean:name-in $rec "name"))
                                   ($place $rec)))
                     $recs)))

(= (lean:place-of $types $name)
   (let* (((Split $family $end) (lean:split (- (size-atom $name) 1) $name))
          ($ending (car-atom $end)))
     (if (== $ending "rec")
         (proof:index (lean:each (|-> ($t) (lean:name-in $t "name")) $types) $family)
         (+ (size-atom $types) (str:string->number (index-atom (str:split "_" $ending) 1))))))

(= (lean:install-clauses $rec $rules $number)
   (if (== $rules ()) true
       (let* ((($rule $others) (decons-atom $rules)) ($at (At $rec (lean:name-in $rule "ctor")))
              (true (lean:put &lean:clauses $at (Clause $number (lean:child $rule "rhs")))))
         (lean:install-clauses $rec $others (+ $number 1)))))

; The other form of a stuck major premise, if its type has a single constructor. Where
; rule K holds, it is the only element.
(= (lean:only-form $types $rec $np $rules)
   (if (and (== (size-atom $types) 1) (== (size-atom $rules) 1))
       (let $ctor (lean:name-in (car-atom $rules) "ctor")
         (if (lean:field $rec "k") (Only $ctor $np) (Single $ctor $np)))
       None))

; Four records make one admission of the quotient. Keep the signatures private
; until the last record. Replay checks the canonical types and the Eq block.
; Quot.lift has five fixed arguments and one field of Quot.mk.
(= (lean:quotient $r $prior)
   (let* (((Signature $name $keys $_t) (lean:signature $r))
          ($entry ((lean:field $r "kind") $name (size-atom $keys))))
     (case (Pair $prior $entry)
       (((Pair (History $mono $index) ("type" ("Quot") 1))
         (case (collapse (lean:eq-family))
           (((true) (Pending (QuotType $prior $r)))
            ($_ (lean:refuse "quotient-requires-equality")))))
        ((Pair (QuotType $history $q) ("ctor" ("Quot" "mk") 1))
         (Pending (QuotCtor $history $q $r)))
        ((Pair (QuotCtor $history $q $mk) ("lift" ("Quot" "lift") 2))
         (Pending (QuotLift $history $q $mk $r)))
        ((Pair (QuotLift (History $mono $index) $q $mk $lift) ("ind" ("Quot" "ind") 1))
         (let* ((true (lean:install-quotient $q Opaque))
                (true (lean:install-quotient $mk (ConstructorOf ("Quot") 2 1)))
                (true (lean:install-quotient $lift (Recursor $index 5 0 None)))
                (true (lean:install-quotient $r Opaque)) ($at (At ("Quot" "lift") ("Quot" "mk")))
                (true (lean:put &lean:clauses $at (Clause 0 Written))))
           (case (collapse (lean:quot-signatures))
             (((true) (lean:packet (History $mono (+ $index 1)) ("Quot") $keys
                                   (JsonArray ()) (JsonArray ()) ()))
              ($_ (lean:refuse "quotient-signature"))))))
        ($_ (lean:refuse "quotient-record"))))))

(= (lean:install-quotient $record $role)
   (let (Signature $name $keys $type) (lean:signature $record)
     (lean:put &lean:constants $name (Declared 0 $keys $type $role))))

; ---- The file, line by line.
(= (lean:record $line $prior $budget $r)
   (if (== $line 1)
       (let* (($format (lean:field (lean:field $r "meta") "format"))
              ("3.1.0" (lean:field $format "version")))
         Stored)
       (case $r
         (((JsonObject ($a $b)) (let true (lean:node $a $b) Stored))
          ((JsonObject ((JsonPair $kind $info)))
           (let $_ (lean:begin $budget) (lean:admit $kind $info $prior $budget)))))))

(= (lean:admit $kind $info $prior $budget)
   (case $kind
     (("axiom" (lean:assumption $info $prior $budget))
      ("inductive" (lean:block $info $prior))
      ("quot" (lean:quotient $info $prior))
      ($_ (let true (is-member $kind ("thm" "def" "opaque"))
            (lean:declaration $kind $info $prior $budget))))))

(= (lean:send $value)
   (progn (system:write stdout (json:stringify $value))
          (system:write stdout "\n")))

(= (lean:read-lines $count $line $prior $budget)
   (let $text (system:read-line)
     (if (== $text "")
         (case $prior
           (((History $_m $_i) (lean:send (JsonArray ("end" $count $line))))
            ($_ (lean:send (JsonArray ("decline" $count $line "incomplete-quotient"))))))
         (let $next (+ $line 1)
           (case (collapse (lean:record $next $prior $budget (json:parse $text)))
             (((Stored) (lean:read-lines $count $next $prior $budget))
              (((Pending $later)) (lean:read-lines $count $next $later $budget))
              (((Proposed $later $packet))
               (let $_ (lean:send $packet) (lean:read-lines (+ $count 1) $next $later $budget)))
              ; The phase that failed, or the allowance if it ran out.
              ($_ (lean:send (JsonArray ("decline" $count $next (get-state &lean:phase)))))))))))

(= (lean:propose-compact $budget)
   (let $_ (lean:source) (lean:read-lines 0 0 (History 0 0) $budget)))
