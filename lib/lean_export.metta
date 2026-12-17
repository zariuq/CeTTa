; A streaming source adapter for declarations in lean4export
; 3.1.0. Read shared expression indices once, then open a referenced body
; in its actual environment. A proposed proof is checked separately
; against the original export. No parser result confers authority.
!(import! &self "lean_evidence.metta")
!(import! &self "lean_prelude.metta")
!(import! &self system)
!(import! &self str)

(= (lean:field $r $key)
   (let (JsonMatchesV1 ($x)) (json:get-all $r $key) $x))

(= (lean:put $db $table $key $data)
   (let () (collapse (match $db ($table $key $v) $v))
     (add-atom $db ($table $key $data))))

(= (lean:get $db $table $key)
   (match $db ($table $key $data) $data))

(= (lean:source $projections $compact)
   (let* (($db (new-space))
          ($scratch (new-space))
          ($_start (add-atom $db (ProofSpace $scratch)))
          ($_mode (lean:put $db Options Projections $projections))
          ($_literal (lean:put $db Options Compact $compact))
          ($_a (lean:put $db Name 0 ()))
          ($_b (lean:put $db Level 0 (lean:zero))))
     $db))

(= (lean:component $db $kind $r)
   (let* (($pre (lean:get $db Name (lean:field $r "pre")))
          ($part (case $kind
                   (("str" (lean:field $r "str"))
                    ("num" (lean:field $r "i"))
                    ($_ (empty))))))
     (append $pre ($part))))

(= (lean:level-entry $db $key $x)
   (case $key
     (("param" (UName (lean:get $db Name $x)))
      ("succ" (lean:succ (lean:get $db Level $x)))
      ("max" (let (JsonArray ($a $b)) $x
               (lean:max (lean:get $db Level $a) (lean:get $db Level $b))))
      ("imax" (let (JsonArray ($a $b)) $x
                (lean:imax (lean:get $db Level $a) (lean:get $db Level $b))))
      ($_ (empty)))))

(= (lean:parameter $vars $name)
   (case $vars
     (((Parameters $keys) (lean:param (proof:index $keys $name)))
      ($_ (proof:lookup $vars $name)))))

(= (lean:constant $db $us $name $indices)
   (lean:instance $db $name
     (map-atom $indices $i (lean:resolve-level $us (lean:get $db Level $i)))))

(= (lean:instance $db $name $ls)
   (let* (((Declared $ordinal $keys $t $body) (lean:get $db Earlier $name))
          ($sub (proof:environment $keys $ls))
          ($reading (case $body
             (((Equation $k $v) (Definition $k (lean:pending $sub () $v)))
              ($_ $body)))))
     (Global $name $ordinal $ls (lean:pending $sub () $t) $reading)))

(= (lean:resolve-level $params $l)
   (case $l
     (((lean:zero) (lean:zero))
      ((UName $name) (lean:parameter $params $name))
      ((lean:succ $u) (lean:succ (lean:resolve-level $params $u)))
      ((lean:max $a $b) (lean:max (lean:resolve-level $params $a) (lean:resolve-level $params $b)))
      ((lean:imax $a $b) (lean:imax (lean:resolve-level $params $a) (lean:resolve-level $params $b))))))

; An address tells how many entries of the enclosing telescope the
; referenced term can use. Leaves are already small enough to pass
; directly. The reader never copies the rest of the subgraph.
(= (lean:width $ref)
   (case $ref
     (((Index $n) (+ 1 $n))
      ((Ref $_i $n) $n)
      ($_ 0))))

(= (lean:width-of $node)
   (case $node
     (((Projection $_name $_i $s) (lean:width $s))
      ((Apply $f $x) (max (lean:width $f) (lean:width $x)))
      ((Binder $_op $_l $a $b) (max (lean:width $a) (- (lean:width $b) 1)))
      ((Binding $_l $t $v $b)
       (max (max (lean:width $t) (lean:width $v)) (- (lean:width $b) 1)))
      ($_ 0))))

(= (lean:child $db $r $key)
   (lean:get $db Address (lean:field $r $key)))

(= (lean:deref $db $ref)
   (case $ref (((Ref $i $_n) (lean:get $db Expr $i)) ($_ $ref))))

(= (lean:scope $db $head $r)
   (let* (($name (lean:get $db Name (lean:field $r "name")))
          ($type (lean:child $db $r "type"))
          ($body (lean:child $db $r "body")))
     (Binder $head $name $type $body)))

(= (lean:expression-entry $db $tag $x)
   (case $tag
     (("sort" (LevelRef (lean:get $db Level $x)))
      ("bvar" (Index $x))
      ("natVal" (Numeral $x))
      ; Index literal leaves without forcing them. Unused source nodes
      ; need no proof, even when the target vocabulary lacks strings.
      ("strVal" (StringRef $x))
      ("proj" (if (lean:get $db Options Projections)
                  (Projection (lean:get $db Name (lean:field $x "typeName"))
                              (lean:field $x "idx") (lean:child $db $x "struct"))
                  (Unsupported $tag)))
      ("app" (Apply (lean:child $db $x "fn") (lean:child $db $x "arg")))
      ("lam" (lean:scope $db Lam $x))
      ("forallE" (lean:scope $db Pi $x))
      ("const" (let (JsonArray $levels) (lean:field $x "us")
                 (Citation (lean:get $db Name (lean:field $x "name")) $levels)))
      ("letE" (Binding (lean:get $db Name (lean:field $x "name"))
                        (lean:child $db $x "type") (lean:child $db $x "value")
                        (lean:child $db $x "body")))
      ("mdata" (lean:deref $db (lean:child $db $x "expr")))
      ($_ (empty)))))

; An annotation flag on the source DAG avoids traversing subtrees
; without lets. The occurrence order is type, value, binding, body.
(= (lean:annotated $db $id)
   (not (== (collapse (match $db (HasLet $id) true)) ())))

(= (lean:contains-let $db $expr)
   (case $expr
     (((Binding $_n $_t $_v $_b) true)
      ((Binder $_op $_l $a $b) (or (lean:annotated $db $a) (lean:annotated $db $b)))
      ((Projection $_name $_i $s) (lean:annotated $db $s))
      ((Apply $f $x) (or (lean:annotated $db $f) (lean:annotated $db $x)))
      ($_ false))))

(= (lean:put-expression $db $i $e)
   (case $e
     (((Index $_n) (lean:put $db Address $i $e))
      ((LevelRef $_u) (lean:put $db Address $i $e))
      ($_ (let* (($ref (Ref $i (lean:width-of $e)))
                 (true (lean:put $db Address $i $ref))
                 (true (lean:put $db Expr $i $e)))
            (if (lean:contains-let $db $e) (add-atom $db (HasLet $ref)) true))))))

(= (lean:enter $db $table $id $tag $x)
   (case $table
     (("in" (lean:put $db Name $id (lean:component $db $tag $x)))
      ("il" (lean:put $db Level $id (lean:level-entry $db $tag $x)))
      ("ie" (lean:put-expression $db $id (lean:expression-entry $db $tag $x)))
      ($_ (empty)))))

(= (lean:node $db (JsonPair $a $u) (JsonPair $b $v))
   (if (or (== $a "ie") (or (== $a "in") (== $a "il")))
       (lean:enter $db $a $u $b $v)
       (lean:enter $db $b $v $a $u)))

; The source uses relative indices. Resolve each to the corresponding
; argument here. Neither beta reduction nor comparison manipulates those
; indices in the evaluator.
(= (lean:pending $us $env $ref)
   (case $ref
     (((Index $n) (index-atom $env $n))
      ((LevelRef $u) (Sort (lean:resolve-level $us $u)))
      ((Ref $i $n)
       (let $kept (if (== $n 0) ()
                      (if (== $n (size-atom $env)) $env
                          (let (Split $xs $_) (lean:split $n $env) $xs)))
         (Delayed (|-> ($db) (lean:open-term $db $us $kept $i))))))))

; A numeral exposes one constructor at a time. Both names must
; resolve in the earlier environment. The independent reader checks
; admission of the Nat block and its own unary expansion bound.
(= (lean:numeral $db $n)
   (if (== $n 0)
       (lean:instance $db ("Nat" "zero") ())
       (let $k (- $n 1)
         (App (lean:instance $db ("Nat" "succ") ())
              (Delayed (|-> ($later) (lean:numeral $later $k)))))))

(= (lean:open-term $db $us $env $i)
   (case (lean:get $db Expr $i)
     (((Apply $f $x) (App (lean:pending $us $env $f)
                           (lean:pending $us $env $x)))
      ((Projection $name $j $s) (Proj $name $j (lean:pending $us $env $s)))
      ((Citation $name $ids) (lean:constant $db $us $name $ids))
      ((Numeral $text)
       (let* ((false (== $text "")) (true (str:is-all-in digit $text))
              (true (lean:naturals $db))
              ($n (str:string->number $text)))
         (if (lean:get $db Options Compact)
             (NatValue $n)
             (lean:numeral $db $n))))
      ((StringRef $text)
       (let true (lean:get $db Options Compact) (StrValue $text)))
      ((Binding $_n $_type $value $body)
       (lean:pending $us (cons-atom (lean:pending $us $env $value) $env) $body))
      ((Binder $op $name $a $b)
       ($op $name (lean:pending $us $env $a)
            (|-> ($x) (lean:pending $us (cons-atom $x $env) $b)))))))

(= (lean:prove $db $budget $phase $ctx $v $t)
   (let* (($g (match $db (ProofSpace $s) $s))
          ($_ (lean:work $g $budget))
          ($_phase (add-atom $g (checking $phase)))
          ((Typed $_t $root) (lean:check (Job $db $g) $ctx $v $t))
          ($proof (lean:publish $g $root))
          ($_end (remove-atom $g (checking $phase))))
     $proof))

(= (lean:annotations $db $budget $us $env $ctx $id)
   (if (lean:annotated $db $id)
       (case (lean:deref $db $id)
         (((Projection $_name $_i $s) (lean:annotations $db $budget $us $env $ctx $s))
          ((Apply $f $x)
           (append (lean:annotations $db $budget $us $env $ctx $f)
                   (lean:annotations $db $budget $us $env $ctx $x)))
          ((Binder $op $name $dom $body)
           (let* (($t (lean:pending $us $env $dom))
                  ($x (Local (size-atom $ctx))))
             (append (lean:annotations $db $budget $us $env $ctx $dom)
                     (lean:annotations $db $budget $us (cons-atom $x $env)
                       (cons-atom $t $ctx) $body))))
          ((Binding $name $type $value $body)
           (let* (($t (lean:pending $us $env $type))
                  ($v (lean:pending $us $env $value))
                  ($left (lean:annotations $db $budget $us $env $ctx $type))
                  ($right (lean:annotations $db $budget $us $env $ctx $value))
                  ($proof (lean:prove $db $budget "annotation" $ctx $v $t))
                  ($rest (lean:annotations $db $budget $us (cons-atom $v $env) $ctx $body)))
             (append (append $left $right) (cons-atom $proof $rest))))))
       ()))

(= (lean:signature $db $record)
   (let* (($name (lean:get $db Name (lean:field $record "name")))
          ((JsonArray $params) (lean:field $record "levelParams"))
          ($keys (map-atom $params $p (lean:get $db Name $p)))
          (true (== (size-atom $keys) (size-atom (unique-atom $keys)))))
     (Signature $name $keys (lean:child $db $record "type"))))

(= (lean:packet $next $name $arity $formation $value $lets)
   (let $fields ((JsonArray $name) $arity $formation $value)
     (Proposed $next (JsonArray (if (== $lets ()) $fields
                                     (append $fields ((JsonArray $lets))))))))

; Prove every value before installing its name. Only a transparent
; definition publishes an equation. Only a theorem must inhabit Prop.
(= (lean:declaration $db $kind $record (History $mono $index) $budget)
   (let* (((Signature $name $keys $ti) (lean:signature $db $record))
          ($arity (size-atom $keys))
          ($us (Parameters $keys))
          ($vi (lean:child $db $record "value"))
          ($t (lean:pending $us () $ti))
          ($v (lean:pending $us () $vi))
          ($lets (append (lean:annotations $db $budget $us () () $ti)
                         (lean:annotations $db $budget $us () () $vi)))
          ($formation (if (== $kind "thm")
                          (lean:prove $db $budget "formation" () $t (Sort (lean:zero)))
                          (JsonArray ())))
          ($value (lean:prove $db $budget "value" () $v $t))
          ($slot (if (== $arity 0) (+ $mono 1) $mono))
          ($body (if (== $kind "def") (Equation $index $vi) Opaque))
          ($_save (lean:put $db Earlier $name (Declared $slot $keys $ti $body))))
     (lean:packet (History $slot (+ $index 1)) $name $arity $formation $value $lets)))

; Only formation can be proved here. Admitting the assumption belongs to
; the verifier's policy, which defaults to a sealed environment.
(= (lean:assumption $db $record (History $mono $index) $budget)
   (let* (((Signature $name $keys $ti) (lean:signature $db $record))
          ($arity (size-atom $keys))
          ($us (Parameters $keys))
          ($t (lean:pending $us () $ti))
          ($lets (lean:annotations $db $budget $us () () $ti))
          ($g (match $db (ProofSpace $s) $s))
          ($_work (lean:work $g $budget))
          ($job (Job $db $g))
          ((Typed (Sort $u) $i) (lean:head $job () (lean:infer $job () $t)))
          ($sort (JsonArray ("axiom" (lean:level-code $u))))
          ($slot (if (== $arity 0) (+ $mono 1) $mono))
          ($_save (lean:put $db Earlier $name (Declared $slot $keys $ti Opaque))))
     (lean:packet (History $slot (+ $index 1)) $name $arity $sort (lean:publish $g $i) $lets)))

; Keep direct references to the exported types and the right side of
; each computation. The verifier regenerates the whole block before
; consuming any use of its declarations or equations.
(= (lean:install $db $record $role)
   (let (Signature $name $params $type) (lean:signature $db $record)
     (lean:put $db Earlier $name (Declared 0 $params $type $role))))

(= (lean:install-family $db $record)
   (let* (((JsonArray $ids) (lean:field $record "ctors"))
          ($ctors (map-atom $ids $i (lean:get $db Name $i)))
          (true (== (size-atom $ids) (size-atom $ctors))))
     (lean:install $db $record (FamilyOf $ctors))))

; Four records make one admission. Keep the signatures private until
; the last record. Replay checks the canonical types and the Eq block.
; Quot.lift has five fixed arguments and one field of Quot.mk.
(= (lean:quotient $db $r $prior)
   (let* (($kind (lean:field $r "kind"))
          ((Signature $name $params $t) (lean:signature $db $r))
          ($entry ($kind $name (size-atom $params))))
     (case (Pair $prior $entry)
       (((Pair (History $mono $index) ("type" ("Quot") 1))
         (case (collapse (lean:eq-family $db))
           (((true) (Pending (QuotType $prior $r)))
            ($_ (Stopped "quotient-requires-equality")))))
        ((Pair (QuotType $history $q) ("ctor" ("Quot" "mk") 1))
         (Pending (QuotCtor $history $q $r)))
        ((Pair (QuotCtor $history $q $mk) ("lift" ("Quot" "lift") 2))
         (Pending (QuotLift $history $q $mk $params $t)))
        ((Pair (QuotLift (History $mono $index) $q $mk $keys $type) ("ind" ("Quot" "ind") 1))
         (let* ((true (lean:install $db $q Opaque))
                (true (lean:install $db $mk Opaque))
                (true (lean:put $db Earlier ("Quot" "lift")
                         (Declared 0 $keys $type (Recursor $index 2 5 0 None))))
                (true (lean:put $db Arm (At ("Quot" "lift") ("Quot" "mk"))
                         (Clause 0 1 QuotLift)))
                (true (lean:install $db $r Opaque)))
           (case (collapse (lean:quot-signatures $db))
             (((true) (lean:packet (History $mono (+ $index 1)) ("Quot") 1
                                   (JsonArray ()) (JsonArray ()) ()))
              ($_ (Stopped "quotient-signature"))))))
        ($_ (Stopped "quotient-record"))))))

(= (lean:arm $db $names $rec $rule)
   (let* (($id (lean:field $rule "ctor"))
          ($c (lean:get $db Name $id))
          ($number (proof:index $names $id))
          ($n (lean:field $rule "nfields"))
          ($rhs (lean:child $db $rule "rhs")))
     (lean:put $db Arm (At $rec $c) (Clause $number $n $rhs))))

; A single constructor with no fields may supply the major premise up
; to equality. The program still has to prove that equality. A structure
; eta candidate here uses one family, no indices and large elimination.
(= (lean:singleton $db $block $types $rec $keys $rules)
   (case (Pair $types $rules)
     (((Pair ($type) ($rule))
       (let* (($fields (lean:field $rule "nfields"))
              ($ctor (lean:get $db Name (lean:field $rule "ctor"))))
         (if (== $fields 0)
             (if (lean:field $rec "k") (Some $ctor)
                 (let (Signature $head $params $_) (lean:signature $db $type)
                   (if (and (== (lean:field $type "numIndices") 0)
                            (and (== (lean:field $type "isRec") false)
                                 (== (size-atom $keys) (+ 1 (size-atom $params)))))
                       (let true (lean:put $db UnitLike $head (EtaEntry $block 1 $ctor))
                         (Some $ctor))
                       None)))
             None)))
      ($_ None))))

(= (lean:recursor $db $block $types $names $rec)
   (let* (((Signature $name $keys $type) (lean:signature $db $rec))
          ($p (lean:field $rec "numParams"))
          ($m (+ (lean:field $rec "numMotives") (lean:field $rec "numMinors")))
          ($i (lean:field $rec "numIndices"))
          ((JsonArray $rules) (lean:field $rec "rules"))
          ($arms (map-atom $rules $r (lean:arm $db $names $name $r)))
          (true (== (size-atom $rules) (size-atom $arms)))
          ($k (lean:singleton $db $block $types $rec $keys $rules))
          ($info (Recursor $block $p (+ $p $m) $i $k)))
     (lean:put $db Earlier $name (Declared 0 $keys $type $info))))

(= (lean:remember-structure $db $t $ctors)
   (case (lean:field $t "ctors")
     (((JsonArray ($id))
       (let* ((($ctor) (filter-atom $ctors $c (== (lean:field $c "name") $id)))
              ($type (lean:get $db Name (lean:field $t "name")))
              ($name (lean:get $db Name $id))
              ($p (lean:field $t "numParams"))
              ($i (lean:field $t "numIndices"))
              ($n (lean:field $ctor "numFields"))
              ($eta (and (== $i 0) (== (lean:field $t "isRec") false)))
              (true (lean:put $db Fields $type (Structure $name $p $i $n $eta))))
         (lean:put $db ConstructorOf $name $type)))
      ($_ true))))

(= (lean:block $db $r (History $mono $index))
   (let* (((JsonArray $types) (lean:field $r "types"))
          ((JsonArray $ctors) (lean:field $r "ctors"))
          ((JsonArray $recs) (lean:field $r "recs"))
          ((Signature $name $params $_) (lean:signature $db (car-atom $types)))
          ($names (map-atom $ctors $c (lean:field $c "name")))
          ($families (map-atom $types $t (lean:install-family $db $t)))
          (true (== (size-atom $types) (size-atom $families)))
          ($installs (map-atom $ctors $c
                       (lean:install $db $c (ConstructorOf (lean:get $db Name (lean:field $c "induct"))))))
          (true (== (size-atom $ctors) (size-atom $installs)))
          (true (if (lean:get $db Options Projections)
                    (let $info (map-atom $types $t (lean:remember-structure $db $t $ctors))
                      (== (size-atom $types) (size-atom $info)))
                    true))
          ($installed (map-atom $recs $rec (lean:recursor $db $index $types $names $rec)))
          (true (== (size-atom $recs) (size-atom $installed))))
     (lean:packet (History $mono (+ $index 1)) $name (size-atom $params)
                  (JsonArray ()) (JsonArray ()) ())))

(= (lean:record $db $line $prior $budget $r)
   (if (== $line 1)
       (let* (($format (lean:field (lean:field $r "meta") "format"))
              ("3.1.0" (lean:field $format "version")))
         Stored)
       (case $r
         (((JsonObject ((JsonPair "thm" $info))) (lean:declaration $db "thm" $info $prior $budget))
          ((JsonObject ((JsonPair "def" $info))) (lean:declaration $db "def" $info $prior $budget))
          ((JsonObject ((JsonPair "opaque" $info))) (lean:declaration $db "opaque" $info $prior $budget))
          ((JsonObject ((JsonPair "axiom" $info))) (lean:assumption $db $info $prior $budget))
          ((JsonObject ((JsonPair "inductive" $info))) (lean:block $db $info $prior))
          ((JsonObject ((JsonPair "quot" $info))) (lean:quotient $db $info $prior))
          ((JsonObject ($a $b)) (let true (lean:node $db $a $b) Stored))
          ($_ (empty))))))

(= (lean:send $value)
   (progn (system:write stdout (json:stringify $value))
          (system:write stdout "\n")))

(= (lean:stop $db $count $line)
   (let* (($g (match $db (ProofSpace $s) $s))
          ($reason (case (collapse (match $g exhausted true))
                     ((() (case (collapse (match $g (checking $tag) $tag))
                            ((($phase) $phase) ($_ "no-evidence"))))
                      ($_ "work-limit")))))
     (lean:send (JsonArray ("decline" $count $line $reason)))))

(= (lean:read $db $count $line $prior $budget)
   (let $text (system:read-line)
     (if (== $text "")
         (case $prior
           (((History $_m $_i) (lean:send (JsonArray ("end" $count $line))))
            ($_ (lean:send (JsonArray ("decline" $count $line "incomplete-quotient"))))))
         (let $next (+ $line 1)
           (case (collapse (lean:record $db $next $prior $budget (json:parse $text)))
             (((Stored) (lean:read $db $count $next $prior $budget))
              (((Pending $k)) (lean:read $db $count $next $k $budget))
              (((Stopped $reason)) (lean:send (JsonArray ("decline" $count $next $reason))))
              (((Proposed $k $record))
               (let $_ (lean:send $record)
                 (lean:read $db (+ $count 1) $next $k $budget)))
              ($_ (lean:stop $db $count $next))))))))

(= (lean:propose $budget)
   (lean:read (lean:source false false) 0 0 (History 0 0) $budget))

(= (lean:propose-projections $budget)
   (lean:read (lean:source true false) 0 0 (History 0 0) $budget))

(= (lean:propose-compact $budget)
   (lean:read (lean:source true true) 0 0 (History 0 0) $budget))
