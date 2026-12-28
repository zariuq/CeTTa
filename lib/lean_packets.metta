; The proofs of an export as packets, for a reader outside: one line of JSON for each
; declaration,
;   [name, number of universe parameters, formation, value, lets]
; where a proof is a list of lines, premises first. (lean:propose BUDGET) reads the export
; from the standard input and answers each declaration at once. Nothing here is trusted:
; the reader checks every line against the original export.
; (lean:propose-compact BUDGET) also uses references to earlier natural
; numbers in the same graph. Its three additional tags are NatOpFrom,
; NatLitFrom and NatExpandFrom. All other fields use the same format.
!(import! &self "lean_export.metta")
!(import! &self system)

; ---- A proof in print. Print exactly the steps that the answer rests on, premises
; first, each with the next free address. The reader takes a step at one scope. So
; a step is printed once, at the smallest scope that it can be read at: the
; innermost variable there is one that it mentions. From a scope with k more
; variables ["Weak",k,j] refers to line j of this graph, and ["Earlier",k,g,j] to line j
; of graph g, one that was printed before in this file. A step without premises is as
; short as that itself, so it is printed where it is used. A scope lists its
; variables, innermost first.
(= (lean:publish $root)
   (let* (($_tables (lean:renew (&lean:printed &lean:lines &packet:numbers))) ($_first (change-state! &lean:line 0))
          ($_root (writer:line () $root)) ($lines (get-state &lean:lines))
          ($all (collapse (match $lines (Entry $_slot $n $line) ($n (JsonArray $line)))))
          ($next (+ (get-state &lean:graph) 1)) ($_graph (change-state! &lean:graph $next)))
     (JsonArray (unkey-atom (msort $all)))))

; Scopes are persistent lists, with the innermost binder first. A number
; represents a whole list by its head and a number for the tail. Using it
; as a key avoids copying every enclosing binder at each reference.
(= (lean:scope-cons $x $tail) (lean:the &lean:scopes (Cell $x $tail)))

(= (lean:make &lean:scopes $cell)
   (let* (($id (get-state &lean:scope-id)) ($_next (change-state! &lean:scope-id (+ $id 1)))
          ($_save (lean:add &lean:cells $id $cell)))
     $id))

(= (lean:extend-scope $xs $tail)
   (if (== $xs ()) $tail
       (let ($x $more) (decons-atom $xs)
         (lean:scope-cons $x (lean:extend-scope $more $tail)))))

(= (lean:scope-index $scope $x)
   (let (Cell $head $tail) (lean:get &lean:cells $scope)
     (if (== $head $x) 0 (+ 1 (lean:scope-index $tail $x)))))

; Free-variable sets use the same cells in descending order of level,
; then of assumption number. A binding removes just that assumption.
(= (lean:above-local (Local $m $i) (Local $n $j))
   (if (== $m $n) (> $i $j) (> $m $n)))

(= (lean:scope-union $xs $ys)
   (if (or (== $xs $ys) (== $ys ())) $xs
       (if (== $xs ()) $ys
           (let* (((Cell $x $u) (lean:get &lean:cells $xs))
                  ((Cell $y $v) (lean:get &lean:cells $ys)))
             (if (== $x $y) (lean:scope-cons $x (lean:scope-union $u $v))
                 (if (lean:above-local $x $y)
                     (lean:scope-cons $x (lean:scope-union $u $ys))
                     (lean:scope-cons $y (lean:scope-union $xs $v))))))))

(= (lean:scope-less $xs $y)
   (if (== $xs ()) ()
       (let (Cell $x $tail) (lean:get &lean:cells $xs)
         (if (== $x $y) $tail
             (if (lean:above-local $y $x) $xs
                 (lean:scope-cons $x (lean:scope-less $tail $y)))))))

(= (lean:hide-scope $xs $bound)
   (if (or (== $xs ()) (== $bound ())) $xs
       (let ($x $more) (decons-atom $bound)
         (lean:hide-scope (lean:scope-less $xs $x) $more))))

(= (lean:scope-uses $xs $y)
   (if (== $xs ()) false
       (let (Cell $x $tail) (lean:get &lean:cells $xs)
         (if (== $x $y) true
             (if (lean:above-local $y $x) false (lean:scope-uses $tail $y))))))

; The longest removable prefix and the context remaining after weakening.
(= (lean:needed $scope $used $n)
   (if (== $scope $used) (Needed $n $scope)
       (let (Cell $x $tail) (lean:get &lean:cells $scope)
         (if (lean:scope-uses $used $x) (Needed $n $scope)
             (lean:needed $tail $used (+ 1 $n))))))

; Specialize an equation proved at variables. Abstract both sides with the
; same binders, apply congruence, then contract the two redexes. Inputs are
; typing lines in application order, variables innermost first. Each
; beta body must be a reflexive typing, even when obtained from an
; equation with different endpoints.
(= (writer:substitute $law $inputs)
   (let* (((OpenLaw $l $r $g) (lean:the &lean:operators $law))
          ($left (lean:save ("Betas") (cons-atom $l $inputs)))
          ($right (lean:save ("Betas") (cons-atom $r $inputs)))
          ($applied (lean:apply-law $g $inputs))
          ($back (lean:save ("Symm") ($left))) ($to (lean:save ("Trans") ($applied $right))))
     (lean:save ("Trans") ($back $to))))

; The address of a premise in print.
(= (writer:line $scope $premise)
   (case $premise
     (((Under $xs $p) (writer:line (lean:extend-scope $xs $scope) $p))
      ($_ (lean:the &lean:printed (At $scope $premise))))))

(= (lean:make &lean:printed (At $scope $address))
   (let (Step $rule $premises) (lean:get &lean:steps $address)
     (if (== $premises ()) (lean:print (lean:short-line $scope $address $rule))
         (let* (((Needed $k $own) (lean:needed $scope (lean:the &lean:mentions $address) 0))
                ((Line $g $j) (lean:the &lean:published (At $own $address))))
           (if (< $g (get-state &lean:graph)) (lean:print ("Earlier" $k $g $j))
               (if (== $k 0) $j (lean:print ("Weak" $k $j))))))))

; Where a step stands, at its own scope. If nowhere, print it now.
(= (lean:make &lean:published (At $scope $address))
   (let* (((Step $rule $premises) (lean:get &lean:steps $address)) ($g (get-state &lean:graph))
          ($places (lean:places $scope $rule $premises))
          ($n (lean:print (append (lean:rule-in-print $rule) $places)))
          ($_register (packet:register $address $rule $n)))
     (Line $g $n)))

; The premises of a family have keys. Those about the function of ("Betas") are read at a
; scope of its own, after the number of variables that this scope leaves out.
(= (lean:places $scope $rule $premises)
   (case $rule
     ((("Betas")
       (let* ((($body $inputs) (decons-atom $premises)) ($typing (lean:the &lean:typing $body))
              ((Needed $k $needed) (lean:needed $scope (lean:mentioned-by $typing) 0))
              ($own (lean:lines $needed $typing))
              ($rest (lean:lines $scope $inputs)))
         (cons-atom $k (append $own $rest))))
      (("Family" $_kind $keys)
       (let $places (lean:lines $scope $premises) ((JsonObject (lean:keyed $keys $places)))))
      ($_ (lean:lines $scope $premises)))))

(= (lean:keyed $keys $places)
   (if (== $keys ()) ()
       (let* ((($key $ks) (decons-atom $keys)) (($place $ps) (decons-atom $places))
              ($text (str:symbol->string $key)) ($rest (lean:keyed $ks $ps)))
         (cons-atom (JsonPair $text $place) $rest))))

; The proofs about a function with the body P below the binders XS: one for the domain of
; each, below the binders before it, and P.
(= (lean:make &lean:typing (Under $xs $p)) (append (lean:domains $xs) ((Under $xs $p))))
(= (lean:domains $xs)
   (if (== $xs ()) ()
       (let* ((($x $outer) (decons-atom $xs)) ($p (lean:as-type (lean:type-of $x)))
              ($before (lean:domains $outer)))
         (append $before ((Under $outer $p))))))

; The variables that a step mentions are those of its premises, except the ones
; bound on the way.
(= (lean:make &lean:mentions $address)
   (let (Step $rule $premises) (lean:get &lean:steps $address)
     (case $rule
       (((Assume $n $_a) (lean:scope-cons (Local $n $address) ()))
        (("Betas")
         (let ($body $inputs) (decons-atom $premises)
           (lean:mentioned-by (append (lean:the &lean:typing $body) $inputs))))
        ($_ (lean:mentioned-by $premises))))))

(= (lean:mentioned-by $premises)
   (if (== $premises ()) ()
       (let* ((($p $others) (decons-atom $premises)) ($xs (lean:mentioned $p))
              ($ys (lean:mentioned-by $others)))
         (lean:scope-union $xs $ys))))

(= (lean:mentioned $premise)
   (case $premise
     (((Under $xs $p) (lean:hide-scope (lean:mentioned $p) $xs))
      ($_ (lean:the &lean:mentions $premise)))))

; ---- The rules in print, with their data. A variable is called by its place in the scope,
; a constant without universe parameters by its number among these, and an equation by the
; declaration that it comes from and its number there.
; In a compact packet an operand may name a numeric operation already
; printed in this graph. The name is never a proof of the operation.
; Its equation and its family go to the reader as usual.
(= (packet:register $address $rule $line)
   (case $rule
     ((("NatOp" $_op $_ns)
       (if (get-state &packet:compact)
           (case (collapse (lean:get &lean:numerals $address))
             ((($n) (let $_ (collapse (lean:put &packet:numbers $n $line)) true))
              (() true)))
           true))
      ($_ true))))

(= (packet:operand $n)
   (if (< $n 4294967296) (str:number->string $n)
       (case (collapse (lean:get &packet:numbers $n))
         ((($i) (JsonArray ("Result" $i)))
          (() (case (collapse (lean:get &packet:numbers (+ $n 1)))
                ((($j) (JsonArray ("Predecessor" $j)))
                 (() (str:number->string $n)))))))))

(= (packet:inline $operands)
   (if (== $operands ()) true
       (case (car-atom $operands)
         (((JsonArray $_items) false)
          ($_ (packet:inline (cdr-atom $operands)))))))

(= (packet:literal $plain $compact $n)
   (if (get-state &packet:compact)
       (let $item (packet:operand $n)
         (case $item
           (((JsonArray $_items) ($compact $item))
            ($_ ($plain $item)))))
       ($plain (str:number->string $n))))

(= (packet:operation $op $ns)
   (if (get-state &packet:compact)
       (let* (($items (lean:each packet:operand $ns))
              ($tag (if (packet:inline $items) "NatOp" "NatOpFrom")))
         (append ($tag $op) $items))
       (append ("NatOp" $op) (lean:each (|-> ($n) (str:number->string $n)) $ns))))

(= (lean:short-line $scope $address $rule)
   (case $rule
     (((Assume $n $_a) (let $i (lean:scope-index $scope (Local $n $address)) ("Var" $i)))
      ($_ (lean:rule-in-print $rule)))))

(= (lean:rule-in-print $rule)
   (case $rule
     ((("SortEq" $u $v) ("SortEq" (lean:level-code $u) (lean:level-code $v)))
      (("ConstEq" $c $us $vs)
       (case (collapse (lean:get &lean:slots $c))
         ((($slot) ("CitedConstant" $slot))
          ($_ ("ConstEq" (JsonArray $c) (lean:levels-code $us) (lean:levels-code $vs))))))
      (("DefEq" $c $k $us)
       (let (Place $index $number) (lean:get &lean:equations (At $c $k))
         ("DefEq" $index $number (lean:levels-code $us))))
      (("NatLit" $n) (packet:literal "NatLit" "NatLitFrom" $n))
      (("NatExpand" $n) (packet:literal "NatExpand" "NatExpandFrom" $n))
      (("NatOp" $op $ns) (packet:operation $op $ns))
      (("Family" $kind $_keys)
       (let (Family $tag $constant $_clauses) (literal:family $kind)
         (append ("Family" (str:symbol->string $tag))
                 (if (== $constant None) () ((JsonArray (lean:name-of $constant)))))))
      ($_ $rule))))

(= (lean:level-code $l)
   (case $l
     (((lean:zero) (JsonArray ("zero")))
      ((lean:param $i) (JsonArray ("param" $i)))
      ((lean:succ $u) (JsonArray ("succ" (lean:level-code $u))))
      ((lean:max $u $v) (JsonArray ("max" (lean:level-code $u) (lean:level-code $v))))
      ((lean:imax $u $v) (JsonArray ("imax" (lean:level-code $u) (lean:level-code $v)))))))

(= (lean:levels-code $ls) (JsonArray (lean:each (|-> ($l) (lean:level-code $l)) $ls)))

; ---- What this reader wants proved. It finds the sort of a type by itself, unless the
; type has to be a proposition.
; Packet operands are named at emission time. Until then keep
; their ordinary numerical values for both packet encodings.
(= (writer:register $n $address)
   (let $_ (collapse (lean:put &lean:numerals $address $n)) $n))

(= (writer:joint-projections) false)

(= (writer:tables) (&lean:scopes &lean:cells &lean:typing &lean:mentions &lean:published &lean:variables))
(= (writer:formation $_t $_budget) ())

; The proofs of the lets of some expressions. For (let x : T := v in b) the proof says that
; v has the type T, as a closed statement about functions of the variables that T and v
; mention. A part that was met before with the same values needs nothing new. Here the
; values count that the annotations read, not only those that the term does.
(= (writer:lets $us $refs $_claims $budget)
   (let $_ (lean:renew (&lean:met))
     (foldl-atom $refs () $proofs $ref
       (append $proofs (lean:annotations $budget $us () $ref)))))

(= (lean:annotations $budget $us $env $ref)
   (if (lean:marked Let $ref)
       (let* (((Reads $is $xs) (lean:all-reads $ref)) ($e (lean:get &lean:annotated $ref))
              ($values (append (indices:select $env $is) (lean:at-parameters $us $xs))))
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
     (if (lean:new-part $root) ($root) ())))

; The function of the variables XS, innermost first, with the body that P is about.
(= (lean:closed $xs $p)
   (if (== $xs ()) $p
       (let* ((($x $others) (decons-atom $xs)) ($domain (lean:as-type (lean:type-of $x))))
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

; What an expression reads if its annotations are read as well: also the types of its lets,
; and the values that are not used.
(= (lean:all-reads $ref)
   (if (lean:marked Let $ref) (lean:the &lean:all-reads $ref) (lean:reads $ref)))

(= (lean:make &lean:all-reads $ref)
   (case (lean:get &lean:annotated $ref)
     (((Projection $_name $_i $s) (lean:all-reads $s))
      ((Apply $f $x) (lean:union (lean:all-reads $f) (lean:all-reads $x)))
      ((Binder $_op $a $b) (lean:union (lean:all-reads $a) (lean:outside (lean:all-reads $b))))
      ((Binding $t $v $b)
       (lean:union (lean:union (lean:all-reads $t) (lean:all-reads $v))
                   (lean:outside (lean:all-reads $b)))))))

; ---- The packets. (History MONO INDEX) counts the constants without universe parameters
; and the packets so far. Printing has an allowance of its own, since it may ask again for
; the type of a domain.
(= (lean:admit $kind $info $prior $budget)
   (case $kind
     (("axiom"
       (let* (((Assumed $u $p $lets) (lean:assumption $info () $budget))
              ($_left (lean:allow $budget "no-evidence"))
              ($sort (JsonArray ("axiom" (lean:level-code $u)))) ($proof (lean:publish $p)))
         (lean:constant-packet $kind $info $prior $sort $proof $lets)))
      ("inductive" (lean:block-packet $info $prior))
      ("quot" (lean:quotient-record $info $prior))
      ($_ (let* ((true (is-member $kind ("thm" "def" "opaque")))
                 ((Proofs $t $v $lets) (lean:declaration $kind $info () $budget))
                 ($_left (lean:allow $budget "no-evidence"))
                 ($formation (if (== $t ()) (JsonArray ()) (lean:publish $t)))
                 ($proof (lean:publish $v)))
            (lean:constant-packet $kind $info $prior $formation $proof $lets))))))

(= (lean:packet $history $name $keys $formation $proof $lets)
   (let* (($arity (size-atom $keys)) ($fields ((JsonArray $name) $arity $formation $proof)))
     (Proposed $history
       (JsonArray (if (== $lets ()) $fields (append $fields ((JsonArray $lets))))))))

; An equation comes from a definition.
(= (lean:constant-packet $kind $info (History $mono $index) $formation $proof $lets)
   (let* (((Signature $name $keys $_type) (lean:signature $info)) ($cited (== $keys ()))
          ($slot (if $cited (+ $mono 1) $mono))
          (true (if $cited (lean:put &lean:slots $name $slot) true))
          (true (if (== $kind "def")
                    (lean:put &lean:equations (At $name ()) (Place $index 0)) true))
          ($annotations (lean:each (|-> ($p) (lean:publish $p)) $lets)))
     (lean:packet (History $slot (+ $index 1)) $name $keys $formation $proof $annotations)))

(= (lean:block-packet $info (History $mono $index))
   (let* ((true (lean:block $info)) ((JsonArray $types) (lean:field $info "types"))
          ((JsonArray $recs) (lean:field $info "recs"))
          ($_rules (lean:number-rules $index $types $recs))
          ((Signature $name $keys $_type) (lean:signature (car-atom $types))))
     (lean:packet (History $mono (+ $index 1)) $name $keys (JsonArray ()) (JsonArray ()) ())))

; The computation rules of a block are numbered through: the rules of T.rec for
; each type T of the block, then those of rec_1, rec_2, .. for the types that
; are nested in it. The export may list the recursors in another order.
(= (lean:number-rules $index $types $recs)
   (foldl-atom (lean:in-order $types $recs) 0 $first $placed
     (let* ((($_place $rec) $placed) ((JsonArray $rules) (lean:field $rec "rules"))
            ($name (lean:name-in $rec "name")))
       (foldl-atom $rules $first $n $rule
         (let $_rule (lean:put &lean:equations (At $name (lean:name-in $rule "ctor"))
                                               (Place $index $n))
           (+ $n 1))))))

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

; Four records, in this order, make one packet. (Missing HISTORY RECORDS) is the state
; between them, with those that are still to come.
(= (lean:quotient-record $r $prior)
   (let* (((Signature $name $keys $_type) (lean:signature $r))
          ($record ((lean:field $r "kind") $name (size-atom $keys)))
          ((Missing $history $records)
           (case $prior (((History $_m $_i) (Missing $prior (lean:quotient-records))) ($_ $prior))))
          (($next $others) (decons-atom $records)))
     (if (not (== $record $next)) (lean:refuse "quotient-record")
         (if (and (== $history $prior) (== (collapse (lean:eq-family)) ()))
             (lean:refuse "quotient-requires-equality")
             (let true (lean:quotient $r)
               (if (== $others ()) (lean:quotient-packet $history $keys)
                   (Pending (Missing $history $others))))))))

(= (lean:quotient-records)
   (("type" ("Quot") 1) ("ctor" ("Quot" "mk") 1) ("lift" ("Quot" "lift") 2)
    ("ind" ("Quot" "ind") 1)))

(= (lean:quotient-packet (History $mono $index) $keys)
   (if (== (collapse (lean:quot-signatures)) ()) (lean:refuse "quotient-signature")
       (let true (lean:put &lean:equations (At ("Quot" "lift") ("Quot" "mk")) (Place $index 0))
         (lean:packet (History $mono (+ $index 1)) ("Quot") $keys
                      (JsonArray ()) (JsonArray ()) ()))))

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

(= (lean:send $value)
   (progn (system:write stdout (json:stringify $value))
          (system:write stdout "\n")))

(= (lean:read-lines $count $line $prior $budget)
   (let $text (system:read-line)
     (if (== $text end_of_file)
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

(= (lean:start)
   (let* (($_source (lean:source)) ($_full (change-state! &packet:compact false)) ($_scopes (change-state! &lean:scope-id 0))
          ($_numbers (lean:renew (&lean:slots &lean:equations &lean:all-reads))))
     (change-state! &lean:graph 0)))

(= (lean:propose $budget)
   (let $_ (lean:start) (lean:read-lines 0 0 (History 0 0) $budget)))

(= (lean:propose-compact $budget)
   (let* (($_ (lean:start)) ($_compact (change-state! &packet:compact true)))
     (lean:read-lines 0 0 (History 0 0) $budget)))
