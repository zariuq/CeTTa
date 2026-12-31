; A closed value witnesses its exact sort. A constructor of El(Nat)
; supplies no evidence for El(a), even when a is an input of this rule.
; The three built-in carriers have the closed literals "", 0 and False.
(= (inhabitant:literals LNil) LNil)
(= (inhabitant:literals (LCons ($kind $sort) $rest))
   (let $tail (inhabitant:literals $rest)
     (if (gslt:member $kind (gslt:tuple-list (String Integer Bool))) (LCons $sort $tail) $tail)))

; A free name supplied by the problem inhabits its declared sort
; throughout the local telescope. Both arguments are printed terms.
(= (inhabitant:ambient $sort $value)
   (gslt:format "(take (inhabitant $locals (e. {}) $k)) (make (* (@apply $k (e. {}))))" $sort $value))

(= (inhabitant:result $category $algebra)
   (case $algebra
     (((indexed $names $types $result) (gslt:pattern-sort $result))
      ($_ $category))))

; Keep the grammar's usual productivity test for fields. Only a
; closed result code may be shared between different telescopes.
(= (inhabitant:closed $result)
   (if (== (get-metatype $result) Expression) (== (gslt:names $result) LNil) True))
(= (inhabitant:add $known LNil) LNil)
(= (inhabitant:add $known (LCons (grule $label $category $fields $algebra $repr) $rest))
   (let* (($result (inhabitant:result $category $algebra))
          ($tail (inhabitant:add $known $rest)))
     (if (and (inhabitant:closed $result) (space-program:all-params-productive $known $fields))
         (LCons $result $tail) $tail)))
(= (inhabitant:close $terms $known)
   (let $more (gslt:filter-out (gslt:dedup (inhabitant:add $known $terms)) $known)
     (if (== $more LNil) $known (inhabitant:close $terms (gslt:append $more $known)))))
(= (inhabitant:known $terms $items)
   (inhabitant:close $terms (inhabitant:literals (gslt:literal-carriers $items))))

; Every successful match supplies a value at each explicit collection
; member. Different bag matchings can supply different values. This
; suffices for existence but cannot justify a unique reconstruction.
; A general function application need not reveal its argument.
(= (inhabitant:captured $pattern)
   (case $pattern
     (((coll $kind $members $tail)
       (gslt:append (gslt:option-list $tail) (gslt:collect-fields inhabitant:captured $members)))
      ((apply invoke $spine) (gslt:determined-names $pattern))
      ((apply $label $fields) (gslt:collect-fields inhabitant:captured $fields))
      ((lambda $_ $body) (inhabitant:captured $body))
      ((mlambda $_1 $_2 $body) (inhabitant:captured $body))
      ($other (gslt:determined-names $other)))))

; A positive call may solve a variable in any field by unification.
; Reserve explicit choice for result variables that the rule leaves
; wholly unspecified. Supplying an inhabitant to a guard alone does
; not supply it as the value of an output.
(= (inhabitant:used LNil) LNil)
(= (inhabitant:used (LCons $p $ps))
   (let $tail (inhabitant:used $ps)
     (case $p
       (((judgment $j $args) (gslt:append (gslt:names-list $args) $tail))
        ((onceof $asked) (inhabitant:used (LCons $asked $ps)))
        ((collecting $bag $each (judgment $j2 $args2))
         (LCons $bag (gslt:append (gslt:filter-out (gslt:names-list $args2) (LCons $each LNil)) $tail)))
        ((opening $hint $type $inside) (gslt:append (inhabitant:used $inside) $tail))
        ((assuming $fact $inside) (gslt:append (inhabitant:used $inside) $tail))
        ((proving "/=" $_ $_1 $_2 $_3) $tail)
        ((proving $op $from $to $s $t) (gslt:append (gslt:names $s) (gslt:append (gslt:names $t) $tail)))
        ($other $tail)))))

(= (inhabitant:positions LNil) LNil)
(= (inhabitant:positions (LCons (JudgmentPorts $j $ports $in $out $mode) $rest))
   (LCons ($j (Positions $in $out)) (inhabitant:positions $rest)))

; A positive answer also supplies the types of its matched output
; fields. Tests and negative observations never supply evidence.
(= (inhabitant:answers $ports LNil) LNil)
(= (inhabitant:answers $ports (LCons $p $ps))
   (let $next (inhabitant:answers $ports $ps)
     (case $p
       (((judgment $j $args)
         (let (LCons (Positions $in $out) LNil) (gslt:str-map-get $ports $j)
           (gslt:append (gslt:collect-fields inhabitant:captured (gslt:select-ports $out $args)) $next)))
        ((onceof $asked) (inhabitant:answers $ports (LCons $asked $ps)))
        ((collecting $bag $_each $_asked) (LCons $bag $next))
        ((opening $hint $type $inside) (gslt:append (inhabitant:answers $ports $inside) $next))
        ($other $next)))))

; An endpoint of the same type can witness a hidden domain, even if
; the type refers to earlier arguments. Compare the entire type code.
(= (inhabitant:evidence $given LNil) LNil)
(= (inhabitant:evidence $given (LCons ($name $type) $ctx))
   (let $tail (inhabitant:evidence $given $ctx)
     (if (gslt:member $name $given) (LCons $type $tail) $tail)))
(= (inhabitant:missing $known LNil) LNil)
(= (inhabitant:missing $known (LCons ($name $type) $ctx))
   (let $tail (inhabitant:missing $known $ctx)
     (case $type
       (((tbase $sort) (if (gslt:member $sort $known) $tail (LCons ($name $type) $tail)))
        ($_ $tail)))))
(= (inhabitant:needed $types LNil) LNil)
(= (inhabitant:needed $types (LCons ($name $type) $ctx))
   (let $tail (inhabitant:needed $types $ctx)
     (if (gslt:member $type $types) $tail (LCons $name $tail))))

(= (inhabitant:choices $known $ports $ctx $ps (judgment $head $args))
   (let* (((LCons (Positions $in $out) LNil) (gslt:str-map-get $ports $head))
          ($missing (inhabitant:missing $known $ctx)))
     (if (and (== $missing LNil) (== $out LNil)) LNil
       (let* (($input (gslt:select-ports $in $args))
              ($outputs (if (== $out LNil) LNil
                (gslt:filter-out (gslt:names-list (gslt:select-ports $out $args))
                  (gslt:append (gslt:names-list $input) (inhabitant:used $ps))))))
         (if (== $missing LNil) $outputs
           (let* (($given (gslt:append (gslt:collect-fields inhabitant:captured $input)
                            (inhabitant:answers $ports $ps)))
                  ($proofs (inhabitant:evidence (gslt:append $outputs $given) $ctx)))
             (gslt:append $outputs (inhabitant:needed $proofs $missing))))))))

; Issue exactly one typed request per free result, in telescope order.
; Later sorts can refer to values returned by earlier requests.
(= (inhabitant:requests $wanted LNil) LNil)
(= (inhabitant:requests $wanted (LCons ($name $type) $ctx))
   (let $tail (inhabitant:requests $wanted $ctx)
     (if (gslt:member $name $wanted)
         (LCons (gslt:binary-form "inhabited" (gslt:type-tree LNil $type)
                  (gslt:transform-variable inference right LNil LNil $name)) $tail)
         $tail)))
(= (inhabitant:goals $known $ports $rules $goals)
   (inhabitant:insert $known (gslt:str-map-build (inhabitant:positions $ports)) $rules $goals))
(= (inhabitant:insert $known $ports LNil LNil) LNil)
(= (inhabitant:insert $known $ports (LCons (dinference $name $ctx $ps $head) $rules)
                         (LCons (GoalClause $name $vars $goal $calls) $goals))
   (let* (($wanted (inhabitant:choices $known $ports $ctx $ps $head))
          ($body (if (== $wanted LNil) $calls (gslt:append $calls (inhabitant:requests $wanted $ctx)))))
     (LCons (GoalClause $name $vars $goal $body) (inhabitant:insert $known $ports $rules $goals))))

; Enumerate by the actual operations. A family head only selects which
; alternatives to emit. Each alternative matches its complete result,
; including every index, under the environment binder.
(= (inhabitant:key (token $name)) (if (str:starts-with $name "$") "*" $name))
(= (inhabitant:key (form (LCons (token $name) $args))) $name)
(= (inhabitant:keys $sort)
   (case $sort
     (((form (LCons (token "Arrow") (LCons $a (LCons $b LNil))))
       (LCons "Arrow" (gslt:append (inhabitant:keys $a) (inhabitant:keys $b))))
      ((form (LCons (token "Pi") (LCons $a (LCons (form (LCons $_ (LCons $b LNil))) LNil))))
       (LCons "Pi" (gslt:append (inhabitant:keys $a) (inhabitant:keys $b))))
      ((form (LCons (token $kind) (LCons $element LNil)))
       (if (gslt:member $kind (gslt:tuple-list ("HashSet" "HashBag" "Vec")))
           (LCons $kind (inhabitant:keys $element))
           (LCons $kind LNil)))
      ($other (LCons (inhabitant:key $other) LNil)))))

; A captured parameter already occurs in the requested result sort.
; Choose each remaining parameter once, before asking for later fields.
(= (inhabitant:fields $found LNil) LNil)
(= (inhabitant:fields $found (LCons $param $params))
   (let* (($name (gslt:param-name $param))
          ((some $type) (gslt:parameter-type $param))
          ($key (str:concat "$" $name))
          ($slot (if (gslt:member $name $found) $key (gslt:format "part{}" (gslt:length $params)))))
     (LCons (Field $key $slot (gslt:type-tree LNil $type)) (inhabitant:fields $found $params))))
(= (inhabitant:signature LNil) LNil)
(= (inhabitant:signature (LCons (grule $label $cat $params $algebra $repr) $rest))
   (let* (($code (inhabitant:result $cat $algebra))
          ($sort (gslt:type-tree LNil (tbase $code)))
          ($found (if (== (get-metatype $code) Expression) (gslt:determined-names $code) LNil))
          ($fields (inhabitant:fields $found $params)))
     (LCons (Constructor (inhabitant:key $sort) $label $sort $fields) (inhabitant:signature $rest))))

(= (inhabitant:field-keys (Field $key $slot $sort))
   (if (== $key $slot) LNil (inhabitant:keys $sort)))
(= (inhabitant:edges LNil) LNil)
(= (inhabitant:edges (LCons (Constructor $key $label $sort $fields) $rest))
   (let $body (gslt:collect-fields inhabitant:field-keys $fields)
     (gslt:asks-each $key $body (LCons ("*" $key) (inhabitant:edges $rest)))))

(= (inhabitant:instantiate LNil $type) $type)
(= (inhabitant:instantiate (LCons $renaming $rest) $type)
   (inhabitant:instantiate $rest (gslt:localize $renaming $type)))
(= (inhabitant:construct $label $reply $local $args $renamings LNil)
   (let $value (form (LCons (token (repr $label)) (gslt:reverse $args)))
     (gslt:binary-form "@apply" (token $reply) (gslt:binder-form "e" $value))))
(= (inhabitant:construct $label $reply $local $args $renamings (LCons (Field $key $slot $type) $rest))
   (let* (($field (gslt:binary-form "@apply" (token $slot) (token "e")))
          ($names (LCons (OpeningName $key $slot) $renamings))
          ($body (inhabitant:construct $label $reply $local (LCons $field $args) $names $rest)))
     (if (== $key $slot) $body
         (let $sort (inhabitant:instantiate $renamings (gslt:focus-term "e" $type))
           (gslt:unary-form "@" (gslt:ternary-form "inhabitant" (token $local)
             (gslt:binder-form "e" $sort) (gslt:binder-form $slot $body)))))))

(= (inhabitant:alternatives $wanted LNil) LNil)
(= (inhabitant:alternatives $wanted (LCons (Constructor $key $label $sort $fields) $rest))
   (let $tail (inhabitant:alternatives $wanted $rest)
     (if (gslt:member $key $wanted)
         (let* (($pattern (gslt:binder-form "e" (gslt:focus-term "e" $sort)))
                ($used (gslt:step-tokens $pattern LNil))
                ($reply (gslt:unused-binder-name "$resume" $used))
                ($local (gslt:unused-binder-name "$local" $used))
                ($body (inhabitant:construct $label $reply $local LNil LNil $fields))
                ($call (gslt:ternary-form "inhabitant" (token $local) $pattern (token $reply)))
                ($text (gslt:format "(take {}) (make (* {}))" (gslt:transform-text $call) (gslt:transform-text $body))))
           (LCons ((gslt:format "case.{}" (gslt:length $rest)) $text) $tail))
         $tail)))

; In a function field, pack the old environment and the new variable.
; Only the body can read that variable. Returning the closure uses the
; same two projections, so a body can refer to an outer or inner name.
(= (inhabitant:abstractions)
   (gslt:tuple-list (
    ("lambda" (gslt:format "(take (inhabitant $g (e. (Arrow (@apply $a e) (@apply $b e))) $k)) (make (inhabitant (p. (variable (@apply $a {}) {} (@apply $g {}))) (p. (@apply $b {})) (r. (@apply $k (e. (x. (@apply r {})))))))"
               (frame:parent "p") (frame:variable "p") (frame:parent "p") (frame:parent "p") (frame:pair "e" "x")))
    ("select" "(take (inhabitant (e. (variable (@apply $a e) (@apply $x e) (@apply $g e))) $s $k)) (make (inhabitant-variable (e. (variable (@apply $a e) (@apply $x e) (@apply $g e))) $s $k))")
    ("here" "(take (inhabitant-variable (e. (variable (@apply $a e) (@apply $x e) (@apply $g e))) $a $k)) (make (* (@apply $k $x)))")
    ("there" "(take (inhabitant-variable (e. (variable (@apply $a e) (@apply $x e) (@apply $g e))) $s $k)) (make (inhabitant-variable $g $s $k))")
   )))

; A constructor whose fields are already supplied by its indices
; produces an answer immediately, even in a recursive signature.
(= (inhabitant:order LNil) (Ordered LNil LNil))
(= (inhabitant:order (LCons (Constructor $key $label $sort $fields) $rest))
   (let* (((Ordered $ready $later) (inhabitant:order $rest))
          ($row (Constructor $key $label $sort $fields)))
     (if (== (gslt:collect-fields inhabitant:field-keys $fields) LNil)
         (Ordered (LCons $row $ready) $later)
         (Ordered $ready (LCons $row $later)))))

; A raw collection is a well-typed empty value followed by any
; finite number of extensions. Each head and remainder sees the
; same lexical environment. The carrier supplies its own equality.
(= (inhabitant:collection $kind $wanted $next)
   (if (gslt:member $kind $wanted)
       (let* (($sort (gslt:format "({} (@apply $t e))" $kind))
              ($call (gslt:format "(take (inhabitant $g (e. {}) $k))" $sort))
              ($end (gslt:format "{} (make (* (@apply $k (e. ({})))))" $call $sort))
              ($push (gslt:format "{} (make (inhabitant $g $t (x. (@ (inhabitant $g (e. {}) (xs. (@apply $k (e. ({} (@apply x e) (@rest (@apply xs e)))))))))))"
                         $call $sort $sort)))
         (LCons ((str:concat $kind ".empty") $end) (LCons ((str:concat $kind ".extend") $push) $next)))
       $next))
(= (inhabitant:introductions $wanted)
   (let* (($function (if (or (gslt:member "Arrow" $wanted) (gslt:member "Pi" $wanted))
                         (inhabitant:abstractions) LNil))
          ($dependent (if (gslt:member "Pi" $wanted)
            (LCons ("section" (gslt:format "(take (inhabitant $g (e. (Pi (@apply $a e) (x. (@apply $b e x)))) $k)) (make (inhabitant (p. (variable (@apply $a {}) {} (@apply $g {}))) (p. (@apply $b {} {})) (r. (@apply $k (e. (x. (@apply r {})))))))"
                   (frame:parent "p") (frame:variable "p") (frame:parent "p") (frame:parent "p")
                   (frame:variable "p") (frame:pair "e" "x"))) $function)
            $function)))
     (inhabitant:collection "HashBag" $wanted
       (inhabitant:collection "HashSet" $wanted
         (inhabitant:collection "Vec" $wanted $dependent)))))

(= (inhabitant:lines $prefix $lang LNil) LNil)
(= (inhabitant:lines $prefix $lang (LCons $first $more))
   (let* (($grammar (inhabitant:signature (gslt:language-terms $lang)))
          ($edges (gslt:str-map-build (inhabitant:edges $grammar)))
          ($roots (gslt:collect-fields inhabitant:keys (LCons $first $more)))
          ($wanted (gslt:leads-to $edges $roots LNil))
          ($methods (inhabitant:introductions $wanted))
          ($start ("start" "(take (inhabitant $s $k)) (make (inhabitant (e. empty) $s $k))"))
          ((Ordered $ready $later) (inhabitant:order $grammar))
          ($rows (inhabitant:alternatives $wanted (gslt:append $ready $later))))
     (gslt:step-lines (str:concat $prefix "inhabitant.") (LCons $start (gslt:append $methods $rows)) LNil)))

; A type parameter is supplied as a term. When that term is a
; nullary type constructor, the ordinary sort tag uses its bare name.
; Select only carriers whose variables actually occur as field sorts.
(= (inhabitant:kinds-in $context LNil) LNil)
(= (inhabitant:kinds-in $context (LCons $type $rest))
   (let $tail (inhabitant:kinds-in $context $rest)
     (case $type
       (((fvar $name)
         (case (gslt:lookup-type $context $name)
           (((some (tbase $kind)) (LCons $kind $tail))
            ($_ $tail))))
        ($other $tail)))))
(= (inhabitant:kinds (grule $label $result $_ $algebra $_2))
   (case $algebra
     (((indexed $names $types $out)
       (inhabitant:kinds-in (gslt:telescope-context $names $types) (LCons $out $types)))
      ($other LNil))))
(= (inhabitant:nullaries $kinds LNil) LNil)
(= (inhabitant:nullaries $kinds (LCons (grule $label $result $params $algebra $repr) $more))
   (let $tail (inhabitant:nullaries $kinds $more)
     (if (and (== $params LNil) (gslt:member $result $kinds)) (LCons (repr $label) $tail) $tail)))

; A pair of sorts is read left to right. Avoid two paths through a
; pair of nullary applications by testing the left tag before the
; right one. Check the tags after matching. Matching a constant in
; the request itself would instantiate an open destination of a walk.
(= (inhabitant:normal-left LNil) "")
(= (inhabitant:normal-left (LCons $type $rest))
   (gslt:format " (check (/= $from {})){}" $type (inhabitant:normal-left $rest)))
; Only the equational page has an exchange service. A standalone
; spelling rule would advertise a service with no laws behind it.
(= (inhabitant:exchange $entry)
   (case $entry
     (((WithFacts "redex" $_ $_1) (some "exchange $facts "))
      ("redex" (some "exchange "))
      ($other none))))
(= (inhabitant:sort-cases $focus $exchange $normal LNil) LNil)
(= (inhabitant:sort-cases $focus $exchange $normal (LCons $s $ss))
   (let* (($id (gslt:length $ss))
          ($later (inhabitant:sort-cases $focus $exchange $normal $ss))
          ($tail (case $exchange
                   ((none $later)
                    ((some $ask) (LCons ((gslt:format "law.{}" $id) (conversion:alias $ask $s)) $later))))))
     (gslt:append (gslt:tuple-list (
       ((gslt:format "plain.{}" $id) (gslt:format "(take ({}$s $v $k)) (check (= $s {})) (make ({}({}) $v $k))" $focus $s $focus $s))
       ((gslt:format "left.{}" $id) (gslt:format "(take ({}(sorts $from $to) $v $k)) (check (= $from {})) (make ({}(sorts ({}) $to) $v $k))" $focus $s $focus $s))
       ((gslt:format "right.{}" $id) (gslt:format "(take ({}(sorts $from $to) $v $k)) (check (= $to {})){} (make ({}(sorts $from ({})) $v $k))" $focus $s $normal $focus $s))
     )) $tail)))
(= (inhabitant:indexed LNil) False)
(= (inhabitant:indexed (LCons (grule $_ $_1 $_2 $algebra $_3) $rest))
   (case $algebra
     (((indexed (LCons $_4 $_5) $_6 $_7) True)
      ($plain (inhabitant:indexed $rest)))))
; A judgment can depend on a sort parameter even when all term
; constructors are monomorphic. Its sort codes have the same aliases
; as indices introduced by a constructor.
(= (inhabitant:port-kinds (djudgment $_ (PortTelescope $names $types) $_1 $_2))
   (if (== $names LNil) LNil
       (inhabitant:kinds-in (gslt:telescope-context $names $types) $types)))
(= (inhabitant:port-kinds (JudgmentPorts $j $tel $in $_ $mode))
   (inhabitant:port-kinds (djudgment $j $tel (gslt:length $in) $mode)))
(= (inhabitant:constant-sorts $terms $items)
   (inhabitant:codes $terms (gslt:items-of-kind judgment $items)))
(= (inhabitant:codes $terms $ports)
   (let $kinds (gslt:dedup (gslt:append (gslt:collect-fields inhabitant:kinds $terms)
                                       (gslt:collect-fields inhabitant:port-kinds $ports)))
     (if (== $kinds LNil) LNil (gslt:dedup (inhabitant:nullaries $kinds $terms)))))
(= (inhabitant:sort-lines $prefix $terms $sorts $entry $walk)
   (let* (((Site $operator $_) (obligation:address $entry LNil))
          ($focus (str:concat $operator " "))
          ($normal (inhabitant:normal-left $sorts))
          ($cases (inhabitant:sort-cases $focus (inhabitant:exchange $entry) $normal $sorts))
          ; A homogeneous step determines its destination. It cannot
          ; use another endpoint pair as a sort, or grow one out of
          ; a wholly unknown source by matching this rule again.
          ($rows (if (or $walk (or (inhabitant:indexed $terms) (not (== $sorts LNil))))
                   (LCons ("same" (gslt:format "(take ({}(sorts $from $to) $v $k)) (absent ({}(sorts (sorts $l $r) $to) $v $k)){} (tell (= $from $to)) (make ({}$from $v $k))" $focus $focus $normal $focus)) $cases)
                   $cases)))
     (gslt:step-lines (str:concat $prefix "sort.") $rows LNil)))
