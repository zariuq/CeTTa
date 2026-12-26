; A streaming source adapter for declarations in lean4export
; 3.1.0 and 3.2.0. Open shared expressions
; in their actual environment. A proof that is found is checked separately
; against the original export. No parser result confers authority.
!(import! &self json)
!(import! &self "lean_evidence.metta")
!(import! &self "lean_prelude.metta")
!(import! &self "proof/StandardAxioms.metta")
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
          ($_release (change-state! &lean:release Historical))
          ($_proof (lean:new-proof)) ($_name (lean:put &lean:names 0 ())))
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
      ("byteArrayVal" (BytesRef (library:octets (lean:values (str:codepoint-values $x)))))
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
; of their annotations. Placing erases these.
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
            (if $let (lean:put &lean:annotated $ref $e) true))))))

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

; What a suspended term looks like. A number is an expression of the file, and (Node E K) a
; term of the kernel, see lean_blocks.metta.
(= (lean:open-term $code $env)
   (case $code
     (((Constant $name) (lean:instance $name $env))
      ((Node $e $k) (lean:open-kernel $e $k $env))
      ((Statement $names $e) (lean:open-statement $names $e $env))
      ((Over $body) (lean:open-over $body $env))
      (Applied
       (let* (($a (index-atom $env 0)) ($x (index-atom $env 1)))
         (Lam $a (|-> ($y) (App $x $y)))))
      ($i (lean:open-node (lean:get &lean:expressions $i) $env)))))

(= (lean:instance $name $ls)
   (let* (((Declared $keys $type $role) (lean:get &lean:constants $name))
          ($us (proof:environment $keys $ls)) ($t (lean:pending $us () $type)))
     (case $role
       (((Equation $height $value)
         (Global $name $ls $t (Definition $height (lean:pending $us () $value))))
        ((Proved $value) (Global $name $ls $t (Theorem $us $value)))
        ((Recursor $n $i (Inspect $family $large $form))
         (Global $name $ls $t (Recursor $n $i (lean:permission $family $large $form $ls))))
        ($_ (Global $name $ls $t $role))))))

(= (lean:open-node $node $env)
   (case $node
     (((Apply $f $x) (App (lean:part $env $f) (lean:part $env $x)))
      ((Projection $name $j $s) (Proj $name $j (lean:part $env $s)))
      ((Numeral $text)
       (let* ((false (== $text "")) (true (str:is-all-in digit $text))
              (true (lean:get &lean:structures Naturals)))
         (NatValue (str:string->number $text))))
      ((StringRef $text) (StrValue $text))
      ((BytesRef $xs) (ByteValue $xs))
      ((Zeta $value $body)
       (let $v (lean:part $env $value) (lean:part (cons-atom $v $env) $body)))
      ((Binder Lam $a $b)
       (Lam (lean:part $env $a) (|-> ($x) (lean:part (cons-atom $x $env) $b))))
      ((Binder Pi $a $b)
       (Pi (lean:part $env $a) (|-> ($x) (lean:part (cons-atom $x $env) $b)))))))

; ---- Proofs of a declaration. What was found for the earlier ones is kept, until the
; tables hold 600,000 terms and steps, which is about half a gigabyte. Then start anew,
; before any term of this declaration is written: the numbers of the old ones are given
; out again.
(= (lean:begin $budget)
   (let $_ (if (> (get-state &lean:next) 600000) (lean:new-proof) true)
     (lean:allow $budget "no-evidence")))

; Each question has the whole allowance.
(= (lean:allow $budget $phase)
   (let* (($_phase (change-state! &lean:phase $phase)) ($_refused (lean:renew (&lean:refused))))
     (change-state! &lean:left $budget)))

(= (lean:prove $budget $phase $v $t)
   (let* (($_ (lean:allow $budget $phase)) ((Typed $_t $p) (lean:check $v $t))
          ($_done (change-state! &lean:phase "no-evidence")))
     $p))

; The proofs of the type and of the value, and those about the lets in both. What is
; wanted besides the value depends on the reader, so the writer says it.
(= (lean:proofs-once $kind $us $type $value $claims $budget)
   (let* (($t (lean:pending $us () $type)) ($v (lean:pending $us () $value))
          ($formation (if (== $kind "thm") (lean:prove $budget "formation" $t (Sort (lean:zero)))
                          (writer:formation $t $budget)))
          ($proof (lean:prove $budget "value" $v $t))
          ($lets (writer:lets $us ($type $value) $claims $budget)))
     (Proofs $formation $proof $lets)))

; A hidden declaration need not expose its body. First try only
; unfolding theorems. An opaque proof can nevertheless have a checked
; constructor representative by proof irrelevance. Try that separately,
; with a fresh table so that a previously stuck head does not persist.
(= (lean:proofs $kind $us $type $value $claims $hidden $budget)
   (let* (($_first (change-state! &lean:proofs Opaque))
          ($found (collapse (lean:proofs-once $kind $us $type $value $claims $budget)))
          ($held (and (== (get-state &lean:proofs) Wanted) (> (get-state &lean:left) 0))))
     (if (not (== $found ())) (car-atom $found)
         (if (not $held) (empty)
             (let $tries (if $hidden (Unfolded Rebuilt) (Rebuilt))
               (lean:retry-proof $tries $kind $us $type $value $claims $budget))))))

(= (lean:retry-proof (cons $way $more) $kind $us $type $value $claims $budget)
   (let* (($_new (lean:new-proof)) ($_select (change-state! &lean:proofs $way))
          ($found (collapse (lean:proofs-once $kind $us $type $value $claims $budget))))
     (case $found
       (((cons $result ()) $result)
        (() (if (or (== $more ()) (== (get-state &lean:left) 0)) (empty)
                (lean:retry-proof $more $kind $us $type $value $claims $budget)))))))

; ---- Declarations. Prove every value before installing its name. Only a transparent
; definition has an equation. Only a theorem must inhabit Prop.
(= (lean:declaration $kind $record $claims $budget)
   (let* (((Signature $name $keys $type) (lean:signature $record))
          ($value (lean:child $record "value"))
          ($marks (lean:merge (lean:marks $type) (lean:marks $value)))
          ($hidden (or (== $kind "opaque") (is-member Hidden $marks)))
          ($proofs (lean:proofs $kind (Parameters $keys) $type $value $claims $hidden $budget))
          ($role (case $kind (("def" (Equation (lean:height $record) $value))
                              ("thm" (Proved $value))
                              ($_ Opaque))))
          (true (lean:declare $name (Declared $keys $type $role) $hidden)))
     $proofs))

(= (lean:signature $record)
   (let* (((JsonArray $params) (lean:field $record "levelParams")) ($keys (lean:names-of $params))
          (true (== (size-atom $keys) (size-atom (unique-atom $keys)))))
     (Signature (lean:name-in $record "name") $keys (lean:child $record "type"))))

; A definition stands above the ones that it uses. The export says how high.
; This only decides which side of a comparison is unfolded first.
(= (lean:height $record)
   (case (lean:field $record "hints")
     (((JsonObject ((JsonPair "regular" $n))) $n)
      ("abbrev" 1000000)
      ($_ 0))))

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
; to the reader's policy. The result has the level of the sort that the axiom is in.
(= (lean:assumption $record $claims $budget)
   (let* (((Signature $name $keys $type) (lean:signature $record)) ($us (Parameters $keys))
          (true (lean:as-standard $name $keys $type))
          ((Typed (Sort $u) $p) (lean:head (lean:infer (lean:pending $us () $type))))
          ($lets (writer:lets $us ($type) $claims $budget))
          (true (lean:declare $name (Declared $keys $type Opaque) true)))
     (Assumed $u $p $lets)))

; ---- Inductive blocks. Keep direct references to the exported types and the right side
; of each computation. The reader regenerates the whole block before
; consuming any use of its declarations or equations.
(= (lean:features) (== (get-state &lean:release) Declared))

(= (lean:note-features $types)
   (if (lean:features) true
       (case (collapse (lean:field (car-atom $types) "hasLargeElim"))
         ((() true) (($_allowed) (let $_ (change-state! &lean:release Declared) true))))))

(= (lean:block $r)
   (let* (((JsonArray $types) (lean:field $r "types")) ((JsonArray $ctors) (lean:field $r "ctors"))
          ((JsonArray $recs) (lean:field $r "recs"))
          (true (lean:note-features $types))
          (true (lean:every (|-> ($t) (lean:install-family $t)) $types))
          (true (lean:every (|-> ($c) (lean:install-constructor $c)) $ctors))
          (true (lean:every (|-> ($t) (lean:install-structure $t)) $types))
          (true (lean:every (|-> ($rec) (lean:install-recursor $types $rec)) $recs))
          ($_literals (collapse (lean:naturals))))
     true))

(= (lean:install $record $role)
   (let (Signature $name $keys $type) (lean:signature $record)
     (lean:declare $name (Declared $keys $type $role) (lean:marked Hidden $type))))

; The types of a block mention no name that Lean keeps for itself.
(= (lean:unreserved $record)
   (if (lean:marked Reserved (lean:child $record "type")) (lean:refuse "reserved-name") true))

(= (lean:install-family $t)
   (let* ((true (lean:unreserved $t)) ((JsonArray $ids) (lean:field $t "ctors"))
          (true (if (lean:features)
                    (lean:put &lean:structures (Large (lean:name-in $t "name"))
                              (lean:field $t "hasLargeElim"))
                    true)))
     (lean:install $t (FamilyOf (lean:names-of $ids)))))

(= (lean:install-constructor $c)
   (let* ((true (lean:unreserved $c)) ($family (lean:name-in $c "induct")))
     (lean:install $c
       (ConstructorOf $family (lean:field $c "numParams") (lean:field $c "numFields")))))

; Follow declared projections and eta when present. Earlier blocks infer
; projection from the constructor count, and eta from indices and recursion.
(= (lean:install-structure $t)
   (let* (($family (lean:name-in $t "name")) ($ni (lean:field $t "numIndices"))
          ($project (if (lean:features) (lean:field $t "hasProjections") true))
          ($eta (if (lean:features) (lean:field $t "hasEta")
                    (and (== $ni 0) (== (lean:field $t "isRec") false))))
          ((Declared $_1 $_2 (FamilyOf $ctors)) (lean:get &lean:constants $family)))
     (if (and $project (== (size-atom $ctors) 1))
         (let* (($ctor (car-atom $ctors))
                ((Declared $_4 $_5 $role) (lean:get &lean:constants $ctor))
                ((ConstructorOf $_6 $np $nf) $role))
           (lean:put &lean:structures $family (Structure $ctor $np $ni $nf $eta)))
         true)))

; The universe that the first family returns fixes whether the
; recursor takes a proof. Its own motive parameter, when present,
; precedes the parameters of the family, including for a nested case.
(= (lean:recursor-policy $types $rec $form)
   (if (lean:features)
       (let* (($type (car-atom $types)) ($family (lean:name-in $type "name"))
              ((JsonArray $params) (lean:field $type "levelParams"))
              ((JsonArray $levels) (lean:field $rec "levelParams")))
         (if (> (size-atom $levels) (size-atom $params))
             (Inspect $family true $form) NoRules))
       $form))

(= (lean:sort-of-family $e)
   (case (lean:force $e)
     (((Sort $l) $l)
      ((Pi $_a $body) (lean:sort-of-family ($body (Sort (lean:zero))))))))

(= (lean:permission $family $large $form $levels)
   (let* (($us (if $large (cdr-atom $levels) $levels))
          ($l (lean:sort-of-family (lean:declared-type $family $us))))
     (if (lean:level-eq $l (lean:zero)) (AsGiven $large $form) $form)))

(= (lean:active-rules $rules)
   (if (or (not (lean:features)) (== $rules ())) $rules
       (let* (($ctor (lean:name-in (car-atom $rules) "ctor"))
              ((Declared $_levels $_t (ConstructorOf $family $_params $_nf))
               (lean:get &lean:constants $ctor)))
         (if (lean:get &lean:structures (Large $family)) $rules ()))))

(= (lean:install-recursor $types $rec)
   (let* (((JsonArray $generated) (lean:field $rec "rules")) ($np (lean:field $rec "numParams"))
          ($rules (lean:active-rules $generated))
          ($n (+ $np (+ (lean:field $rec "numMotives") (lean:field $rec "numMinors"))))
          ($role (Recursor $n (lean:field $rec "numIndices")
                           (lean:recursor-policy $types $rec (lean:only-form $types $rec $np $rules))))
          (true (lean:install $rec $role)) ($name (lean:name-in $rec "name")))
     (lean:every (|-> ($rule) (lean:install-rule $name $rule)) $rules)))

(= (lean:install-rule $rec $rule)
   (lean:put &lean:clauses (At $rec (lean:name-in $rule "ctor")) (lean:child $rule "rhs")))

; Rule K requires a single family. Structure eta belongs to the actual
; major type, including a member of a mutual block or a nested container.
; The structure table checks projection and eta permissions at use.
(= (lean:only-form $types $rec $np $rules)
   (if (== (size-atom $rules) 1)
       (let $ctor (lean:name-in (car-atom $rules) "ctor")
         (if (lean:field $rec "k")
             (if (== (size-atom $types) 1) (Only $ctor $np) None)
             (Single $ctor $np)))
       None))

; A record of the quotient. Quot.lift has five fixed arguments and one field of Quot.mk,
; and the file does not write the right side of its rule.
(= (lean:quotient $r)
   (let* (((Signature $name $keys $type) (lean:signature $r)) ($kind (lean:field $r "kind"))
          ($role (case $kind (("ctor" (ConstructorOf ("Quot") 2 1)) ("lift" (Recursor 5 0 Quotient))
                              ($_ Opaque))))
          (true (lean:put &lean:constants $name (Declared $keys $type $role))))
     (if (== $kind "lift") (lean:put &lean:clauses (At $name ("Quot" "mk")) Written) true)))
