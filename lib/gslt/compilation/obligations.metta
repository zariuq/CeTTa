; A premise consumes an argument scoped over the current frame and
; resumes with a value over that same frame. The stack of hypothetical
; facts, if used, is an additional closed argument. It is never a fact
; in the surrounding space.
(= (obligation:stack none) LNil)
(= (obligation:stack (Bindings $g)) (LCons $g LNil))
(= (obligation:stack (Facts $p $live $stack))
   (if (gslt:member "~>" $live) (LCons $stack LNil) LNil))
(= (obligation:close $e $names LNil) LNil)
(= (obligation:close $e $names (LCons $stack LNil))
   (LCons (gslt:under $names (gslt:focus-term $e $stack)) LNil))

(= (obligation:entry $name LNil) $name)
(= (obligation:entry $name (LCons (LocalContext $prefix $live) LNil))
   (WithFacts $name $prefix $live))
(= (obligation:address $entry $tokens)
   (case $entry
     ((TypedFocus
       (let $g (gslt:unused-binder-name "$locals" $tokens)
         (Site (str:concat "focus " $g) (Bindings (token $g)))))
      ((WithFacts $name $prefix $live)
       (let $arg (gslt:unused-binder-name "$facts" $tokens)
         (Site (gslt:format "{} {}" $name $arg) (Facts $prefix $live (token $arg)))))
      ($name (Site $name none)))))
(= (obligation:child $entry $opening $mode)
   (let $name (case $mode ((presentation "redex") ((Views $_x $_y) "view-step") ($other "focus")))
     (case $entry
       ((TypedFocus
         (case $opening
           ((none "focus $locals")
            ((some $domain)
             (let* (($outer (frame:parent "p"))
                    ($sort (gslt:transform-text (gslt:focus-term "e" (gslt:type-tree LNil $domain)))))
               (gslt:format "focus (p. (variable (@apply (e. {}) {}) {} (@apply $locals {})))"
                 $sort $outer (frame:variable "p") $outer))))))
        ((WithFacts $_ $_1 $_2)
         (if (== $opening none) (str:concat $name " $facts")
             (gslt:format "{} (pair. (@apply $facts {}))" $name (frame:parent "pair"))))
        ($plain $name)))))
(= (obligation:empty-name $prefix)
   (let $name (str:concat $prefix "Empty") (repr $name)))
(= (obligation:public $entry $more)
   (case $entry
     ((TypedFocus
       (LCons ("outside" "(take (focus $s $p $k)) (make (focus (e. empty) $s $p $k))") $more))
      ((WithFacts $name $prefix $_)
       (LCons ("outside" (gslt:format "(take (focus $s $p $k)) (make (focus (e. ({})) $s $p $k))"
                         (obligation:empty-name $prefix))) $more))
      ($_ $more))))

(= (obligation:call $head $stack $fields)
   (form (LCons (token $head) (gslt:append $stack $fields))))
(= (obligation:sorts (form $parts))
   (case $parts
     (((LCons (token "sorts") $pair) $pair)
      ($_ (LCons (form $parts) (LCons (form $parts) LNil))))))
(= (obligation:sorts (token $sort))
   (if (str:starts-with $sort "(sorts ")
       (let (sorts $a $b) (parse $sort) (LCons (token (repr $a)) (LCons (token (repr $b)) LNil)))
       (LCons (token $sort) (LCons (token $sort) LNil))))
; A nested reduction can use literal presentations, while the
; enclosing observation still compares equation classes.
(= (obligation:operation $mode $op)
   (case $mode
     ((presentation (case $op (("~>" literal-step) ("~>*" literal-path) ($other $op))))
      ((Views $_ $_2) (case $op (("~>" listed-step) ("~>*" literal-path) ($other $op))))
      ($plain $op))))
(= (obligation:policy $items $equations)
   (case (gslt:items-of-kind internal $items)
     (((LCons (Listed $lines) LNil) (Views $lines (if (== $equations LNil) "focus" "redex")))
      ($modes (if (== $equations LNil) direct
                  (if (== $modes (LCons presentation LNil)) presentation equational))))))
(= (obligation:reading (Requests $mode $_)) $mode)
(= (obligation:request $op $stack $sort $subject $k)
   (let* (($end (LCons $subject (LCons $k LNil)))
          ((token $text) $sort)
          ($typed (gslt:focus-term "unit" (focus:sort-form $text))))
     (case $op
       (("=" (obligation:call "convert" $stack (LCons $typed $end)))
        (listed-step (obligation:call "view-step" $stack (LCons $typed $end)))
        (literal-step (obligation:call "redex" $stack (LCons $typed $end)))
        (literal-path (obligation:call "walk-raw" $stack (gslt:append (obligation:sorts $typed) $end)))
        ("~>" (obligation:call "focus" $stack (LCons $typed $end)))
        ("~>*" (obligation:call "walk" $stack (gslt:append (obligation:sorts $typed) $end)))))))

; Extend the same return convention across any number of binders. Never
; instantiate an expected output until the recursive call has answered.
(= (obligation:transition $op $facts $e $slot $names $sort $from $to $next)
   (let* (($subject (gslt:under $names (gslt:focus-term $e $from)))
          ($stack (obligation:close $e $names $facts))
          ($reply (obligation:reply $e $slot $names $to $next)))
     (gslt:unary-form "@" (obligation:request $op $stack $sort $subject
       (gslt:binder-form $slot $reply)))))

; A domain request is a choice of one well-sorted value, within the
; same lexical environment as a focus. A hidden domain has no consumer.
(= (obligation:inhabit $e $slot $names $sort $result $next)
   (let* (($asked (gslt:under $names (gslt:focus-term $e $sort)))
          ($reply (case $result
             ((LNil $next)
              ((LCons $v LNil)
               (obligation:reply $e $slot $names $v $next))))))
     (gslt:unary-form "@" (gslt:binary-form "inhabitant" $asked (gslt:binder-form $slot $reply)))))
(= (obligation:reply $e $slot $names $value $next)
   (if (reply:splices $value)
       (reply:match $e $slot $names $value (token $slot) $next)
       (obligation:compare $e $slot $names $value $next)))
(= (reply:match $e $slot $names $value $incoming $next)
   (let* (((Receiver $key $pattern $fields $wanted) (reply:receiver $value))
          ($parts (str:concat $slot "parts"))
          ($compare (obligation:compare $e $parts $names $wanted $next)))
     (gslt:unary-form "@" (gslt:ternary-form "receive" $key $incoming
                           (gslt:binder-form $parts $compare)))))
(= (obligation:compare $e $slot $names $value $next)
   (let* (($wanted (gslt:close-names $names (gslt:focus-term $e $value)))
          ($got (if (== $names (LCons $e LNil)) (token $slot)
                  (gslt:close-names $names
                     (gslt:binary-form "@apply" (token $slot) (gslt:package $names))))))
     (gslt:unary-form "@" (gslt:ternary-form "return-values" $wanted $got $next))))

; A remainder is a pattern at a receiving site. Splicing it in the
; outgoing continuation would require its value before the child ran.
; Split just the enclosing shells. The receiver returns a tuple of
; scoped fields, preserving each binder in both sides of the comparison.
(= (reply:splices (token $_)) False)
(= (reply:splices (form $children))
   (case $children
     (((LCons (token "@rest") $_) True)
      ($other (reply:any $children)))))
(= (reply:any LNil) False)
(= (reply:any (LCons $x $xs))
   (if (reply:splices $x) True (reply:any $xs)))

(= (reply:fields $locals $bound $n LNil) (Parts LNil LNil LNil $n))
(= (reply:fields $locals $bound $n (LCons $x $xs))
   (let* (((Parts $p $got $want $next) (reply:split $locals $bound $n $x))
          ((Parts $ps $received $wanted $end) (reply:fields $locals $bound $next $xs)))
     (Parts (LCons $p $ps) (gslt:append $got $received) (gslt:append $want $wanted) $end)))

(= (reply:split $locals $bound $n $value)
   (if (reply:splices $value)
       (let (form (LCons $head $args)) $value
         (case ($head $args)
           ((((token $label) (LCons $body LNil))
             (if (str:ends-with $label ".")
                 (let* (($x (str:char-slice $label 0 (- (str:char-length $label) 1)))
                        ($slot (gslt:format "binder{}" (gslt:length $bound)))
                        ((Parts $p $got $want $next)
                         (reply:split (LCons $x $locals) (LCons $slot $bound) $n $body)))
                   (Parts (gslt:binder-form $slot $p) $got $want $next))
                 (reply:shell $head $locals $bound $n $args)))
            ($other (reply:shell $head $locals $bound $n $args)))))
       (let* (($slot (token (gslt:format "$item{}" $n)))
              ($indices (LCons (token "frame") (gslt:tokens (gslt:reverse $bound))))
              ($p (form (LCons (token "@apply") (LCons $slot $indices)))))
         (Parts $p (LCons (gslt:close-names $bound $p) LNil)
                   (LCons (gslt:close-names $locals $value) LNil) (+ $n 1)))))
(= (reply:shell $head $locals $bound $n $args)
   (let (Parts $fields $got $want $next) (reply:fields $locals $bound $n $args)
     (Parts (form (LCons $head $fields)) $got $want $next)))

(= (reply:receiver $value)
   (let* (((Parts $pattern $got $want $end) (reply:split LNil LNil 0 $value))
          ($text (gslt:transform-text $pattern))
          ($key (token (repr $text)))
          ($fields (form (LCons (token "values") $got))))
     (Receiver $key (gslt:binder-form "frame" $pattern)
       (gslt:binder-form "frame" $fields) (form (LCons (token "values") $want)))))
(= (reply:need $value $tail)
   (if (reply:splices $value)
       (let (Receiver $key $p $fields $_) (reply:receiver $value)
         (obligation:add (Receive $key $p $fields) $tail))
       $tail))
; A judgment returns its projected output tuple, which can include
; both a proof and a collection to match at the continuation.
(= (reply:projected $head $args $tail)
   (if (reply:any $args) (obligation:add (Projected $head $args) $tail) $tail))
; A row is supplied whole. Splices are patterns on the returned fields,
; never constructors on a still unknown row.
(= (reply:row LNil $tail) $tail)
(= (reply:row (LCons $field $more) $tail)
   (reply:need $field (reply:row $more $tail)))
(= (reply:requests $scope LNil $more) $more)
(= (reply:requests $scope (LCons $use $uses) $more)
   (let $tail (reply:requests $scope $uses $more)
     (case ($scope $use)
       ((((some $ports) (Projected $j $args))
         (case (gslt:str-map-get $ports $j)
           (((LCons $n LNil)
             (let ($_ $outputs) (gslt:cut $n $args)
               (reply:need (form (LCons (token "values") $outputs)) $tail)))
            ($none (reply:row $args $tail)))))
        ((none (Projected $j $args)) (reply:row $args $tail))
        ($other $tail)))))
(= (reply:helpers LNil $tail) $tail)
(= (reply:helpers (LCons $use $uses) $tail)
   (let $next (reply:helpers $uses $tail)
     (case $use
       (((Receive $key $pattern $fields)
         (let $line (gslt:format "(take (receive {} {} $k)) (make (* (@apply $k {})))"
                      (gslt:transform-text $key) (gslt:transform-text $pattern) (gslt:transform-text $fields))
           (LCons ((gslt:format "receive.{}" (gslt:length $uses)) $line) $next)))
        ($_ $next)))))

; A path can finish at its current sort, step within that sort or
; change sort. Only a declared transition can unify the intermediate
; sort and the returned term. No global fuel occurs in the translation.
; The empty path in a quotient has every representative of the
; starting class. A literal request still returns its original term.
(= (obligation:walk False $tag $ambient $op $walk $finish $more)
   (LCons ((str:concat $tag "stay") (gslt:format "(take ({} {}$a $a $p $k)) (make {})" $walk $ambient $finish))
   (LCons ((str:concat $tag "cross") (gslt:format "(take ({} {}$a $b $p $k)) (make ({} {}(sorts $a $c) $p (r. (@ ({} {}$c $b r $k)))))" $walk $ambient $op $ambient $walk $ambient))
      $more)))
(= (obligation:walk True $tag $ambient $op $walk $finish $more)
   (let* (($path (if (== $walk "walk") "path-to" "path-raw"))
          ($next (service:advance "(point $a $p)" "(point $c r)" (gslt:format "{} {}$c $b r" $path $ambient))))
     (gslt:append (gslt:tuple-list (
       ((str:concat $tag "path") (gslt:format "(take ({} {}$a $b $p $k)) (make ({} {}$a $b $p (x. (pass. pass)) $k))" $walk $ambient $path $ambient))
       ((str:concat $tag "stay") (gslt:format "(take ({} {}$a $a $p $visited $k)) (make {})" $path $ambient $finish))
       ((str:concat $tag "cross") (gslt:format "(take ({} {}$a $b $p $visited $k)) (make ({} {}(sorts $a $c) $p (r. {})))" $path $ambient $op $ambient $next))
     )) $more)))
(= (obligation:walks $observed $entry $mode $more)
   (let* (($g (case $entry ((TypedFocus "$locals ") ((WithFacts $_ $prefix $_2) "$facts ") ($plain ""))))
          ($stay "(* (@apply $k $p))")
          ($finish (case (inhabitant:exchange $entry)
                     ((none $stay) ((some $_) (gslt:format "(convert {}$a $p $k)" $g)))))
          ($paths (obligation:walk $observed "walk." $g "focus" "walk" $finish $more))
          ($both (case $mode
                   ((presentation (obligation:walk $observed "literal." $g "redex" "walk-raw" $stay $paths))
                    ((Views $_ $_2) (obligation:walk $observed "listed." $g "view-step" "walk-raw" $stay $paths))
                    ($other $paths)))))
     (case $entry
       ((TypedFocus
         (LCons ("walk.public" "(take (walk $a $b $p $k)) (make (walk (e. empty) $a $b $p $k))") $both))
        ((WithFacts $_a $origin $_b)
         (LCons ("walk.public" (gslt:format "(take (walk $a $b $p $k)) (make (walk (e. ({})) $a $b $p $k))"
               (obligation:empty-name $origin))) $both))
        ($_c $both)))))

; Collect only the services used by the typed premises. A nested premise
; has the same calling convention as a root, including its answer slots.
(= (obligation:needs LNil $more) $more)
(= (obligation:needs (LCons $row $rows) $more)
   (let $body (case $row
         (((GoalClause $name $formals $head $calls) (obligation:inference-needs $calls $more))
          ((Instance $sort $l $r $calls $schema) (obligation:conditions $calls $more))
          ((EquationInstance $sort $views $l $r $calls $schema) (obligation:conditions $calls $more))))
     (obligation:needs $rows $body)))
(= (obligation:add $key $more)
   (if (gslt:member $key $more) $more (LCons $key $more)))
(= (obligation:inference-needs LNil $more) $more)
(= (obligation:inference-needs (LCons (form (LCons (token $head) $args)) $ps) $more)
   (let $tail (obligation:inference-needs $ps $more)
     (case ($head $args)
       ((("fresh" (LCons $_ $body)) (obligation:inference-needs $body $tail))
        (("prove" (LCons $test LNil)) (obligation:need $test $tail))
        (("prove" (LCons $test (LCons $_ LNil))) (obligation:need $test $tail))
        (("prove" (LCons $_ (LCons $_1 (LCons (token $op) (LCons $to $_2)))))
         (reply:need $to (if (== $op "~>*") (obligation:add path $tail)
                              (if (== $op "~>") (obligation:add step $tail) $tail))))
        (("inhabited" (LCons $type $_)) (obligation:add (Domain $type) $tail))
        ($_ (reply:projected $head $args $tail))))))
(= (obligation:conditions LNil $more) $more)
(= (obligation:conditions (LCons $call $calls) $more)
   (obligation:need $call (obligation:conditions $calls $more)))
(= (obligation:need (form (LCons (token $head) $args)) $more)
   (case ($head $args)
     ((("step" (LCons $_ (LCons $_1 (LCons $to LNil)))) (reply:need $to (obligation:add step $more)))
      (("instance-of" $_) (obligation:add step $more))
      (("provided" $_) (obligation:add provided $more))
      (("path" (LCons $_ (LCons $_1 (LCons $to LNil)))) (reply:need $to (obligation:add path $more)))
      (("fresh" $_) (obligation:add support $more))
      (("relation" (LCons (token $label) (LCons $_ $values)))
       (let (form (LCons (token $j) $terms)) (gslt:premise-call (form (LCons (token (parse $label)) $values)))
         (reply:projected $j $terms (obligation:add (Relation (parse $label))
              (if (reply:any $terms) (obligation:add row-match $more) $more)))))
      (("form-input" (LCons $sort $_)) (obligation:add form-input $more))
      (("inhabited" (LCons $sort $_)) (obligation:add (Domain $sort) $more))
      (("scope" (LCons $_ (LCons $b LNil))) (obligation:need $b $more))
      (("each" (LCons $_ (LCons $_1 (LCons $b LNil)))) (obligation:need $b (obligation:add each $more)))
      (("when" $body) (obligation:conditions $body $more))
      (($label (LCons $body LNil))
       (if (str:ends-with $label ".") (obligation:need $body $more) $more))
      ($_ $more))))
; Dependencies of a checked rule premise survive both a change to
; evidence ports and an enclosing block of hypothetical judgments.
(= (obligation:dependencies LNil $more) $more)
(= (obligation:dependencies (LCons $u $rest) $more)
   (let $tail (obligation:dependencies $rest $more)
     (case $u
       (((Relation $j) (LCons $j $tail))
        (step (LCons "~>" $tail))
        (path (LCons "~>" $tail))
        ($other $tail)))))
(= (obligation:asked $form $more)
   (obligation:dependencies (obligation:need $form LNil) $more))
(= (obligation:domains LNil) LNil)
(= (obligation:domains (LCons $feature $more))
   (let $tail (obligation:domains $more)
     (case $feature (((Domain $sort) (LCons $sort $tail)) ($_ $tail)))))

; A local member and each witness private to its visit are functions of
; the entire surrounding frame. Other metavariables remain shared by the
; visits. The binder names here were chosen hygienically by render-each.
(= (obligation:replace $old $new (token $x))
   (if (== $x $old) $new (token $x)))
(= (obligation:replace $old $new (form $children))
   (form (obligation:fields $old $new $children)))
(= (obligation:fields $old $new LNil) LNil)
(= (obligation:fields $old $new (LCons $x $xs))
   (LCons (obligation:replace $old $new $x) (obligation:fields $old $new $xs)))

(= (obligation:local-names (token $name))
   (if (str:starts-with $name "$!") (LCons $name LNil) LNil))
(= (obligation:local-names (form $fields))
   (case $fields
     (((LCons (token "each") $_) LNil)
      ($_ (gslt:collect-fields obligation:local-names $fields)))))

(= (obligation:open-locals $env $slot $names LNil $body $next)
   (obligation:premise $env $slot $names $body $next))
; A private domain request can bind its answer directly. In
; particular a collection splice must wait for the real remainder.
(= (obligation:open-locals $env $slot $names (LCons $x $xs) $body $next)
   (let $own (gslt:format "{}private{}" $slot (gslt:length $xs))
     (case $body
       (((form (LCons (token "when")
             (LCons (form (LCons (token "inhabited") (LCons $sort (LCons (token $field) LNil)))) $more)))
         (if (== $x $field)
             (let* (($e (gslt:last-or $names none))
                    ($value (gslt:binary-form "@apply" (token $own) (gslt:package $names)))
                    ($test (obligation:replace $x $value (form (LCons (token "when") $more))))
                    ($use (obligation:open-locals $env $slot $names $xs $test $next)))
               (obligation:inhabit $e $own $names $sort LNil $use))
             (obligation:local-variable $env $slot $names $x $xs $body $own $next)))
        ($_ (obligation:local-variable $env $slot $names $x $xs $body $own $next))))))
(= (obligation:local-variable $env $slot $names $x $xs $body $own $next)
   (let* (($value (form (LCons (token "@apply") (LCons (token $own)
                         (gslt:tokens (gslt:reverse $names))))))
          ($test (obligation:replace $x $value $body)))
     (gslt:unary-form "@" (gslt:unary-form "witness" (gslt:binder-form $own
         (obligation:open-locals $env $slot $names $xs $test $next))))))

(= (obligation:each $env $slot $e $names $value (form (LCons (token $label) (LCons $body LNil))) $next)
   (let* (($each (str:char-slice $label 0 (- (str:char-length $label) 1)))
          ($part (str:concat $slot "member"))
          ($rest (str:concat $slot "more"))
          ($at (gslt:binary-form "@apply" (token $part) (gslt:package $names)))
          ($test (obligation:replace $each $at $body))
          ($locals (gslt:dedup (obligation:local-names $body)))
          ($visit (obligation:open-locals $env (str:concat $slot "visit_") $names $locals $test (token $rest)))
          ($items (gslt:under $names (gslt:focus-term $e $value)))
          ($f (gslt:binder-form $part (gslt:binder-form $rest $visit))))
     (gslt:unary-form "@" (form (LCons (token "every")
       (LCons $items (LCons $items (LCons $f (LCons $next LNil)))))))))

; A set pattern can also match a rest which still contains the selected
; member. Require a strict residual so each step removes an occurrence.
(= (obligation:remove $kind)
   (gslt:format "(take (every $whole (e. (({} $t) (@apply $part e) (@rest (@apply $tail e)))) $body $k)) (check (/= $tail $whole)) (make (* (@apply $body $part (@ (every $tail $tail $body $k)))))" $kind))
(= (obligation:fold $more)
   (gslt:append (gslt:tuple-list (
      ("each.witness" "(take (witness $k)) (make (* (@apply $k $new)))")
      ("each.empty" "(take (every $whole (e. ($f)) $body $k)) (make (* $k))")
      ("each.vector" (obligation:remove "Vec"))
      ("each.bag" (obligation:remove "HashBag"))
      ("each.set" (obligation:remove "HashSet"))
   )) $more))

; Sibling premises are sequenced by the same continuation under a
; member, a binder, a law, or a top-level rewrite.
(= (obligation:premises $env $stem $names LNil $next) $next)
(= (obligation:premises $env $stem $names (LCons $p $ps) $k)
   (let* (($next (obligation:premises $env $stem $names $ps $k))
          ($slot (gslt:format "{}{}_" $stem (gslt:length $ps))))
     (obligation:premise $env $slot $names $p $next)))
(= (obligation:open $env $slot $names LNil $body $next)
   (obligation:premise $env $slot $names $body $next))
(= (obligation:open $env $slot $names (LCons $_ $ss) (form (LCons (token $label) (LCons $body LNil))) $next)
   (let $x (str:char-slice $label 0 (- (str:char-length $label) 1))
     (obligation:open $env $slot (LCons $x $names) $ss $body $next)))
(= (obligation:premise $env $slot $names $p $next)
   (let (Focused $scope $layer $issuers $e $stem $ambient) $env
     (case $p
       (((form (LCons (token "provided") (LCons (token $label) (LCons $sorts $args))))
         (obligation:external $e $names (parse $label) $sorts $args $next))
        ((form (LCons (token "relation") (LCons (token $label) (LCons $sorts $args))))
         (let $j (parse $label)
           (if (gslt:member $j $issuers) $next
               (gslt:focus-judgment $scope $layer (case $ambient (((Bindings $_) none) ($facts $facts)))
                 $e $names $slot $j $sorts $args $next))))
        ((form (LCons (token "fresh") (LCons $_ (LCons $name (LCons $term LNil)))))
         (support:scoped $e $names $name $term $next))
        ((form (LCons (token "each") (LCons $_ (LCons $value (LCons $body LNil)))))
         (obligation:each $env $slot $e $names $value $body $next))
        ((form (LCons (token "scope") (LCons (form (LCons (token "sorts") $sorts)) (LCons $body LNil))))
         (obligation:open $env $slot $names $sorts $body $next))
        ((form (LCons (token "when") $tests)) (obligation:premises $env $slot $names $tests $next))
        ((form (LCons (token "instance-of") (LCons $from (LCons $to LNil))))
         (gslt:unary-form "@" (gslt:ternary-form "return-values"
              (gslt:under $names (gslt:focus-term $e $from))
              (gslt:under $names (gslt:focus-term $e $to)) $next)))
        ((form (LCons (token "step") (LCons $sort (LCons $from (LCons $to LNil)))))
         (obligation:transition (obligation:operation (obligation:reading $layer) "~>") (obligation:stack $ambient) $e $slot $names $sort $from $to $next))
        ((form (LCons (token "path") (LCons $sort (LCons $from (LCons $to LNil)))))
         (obligation:transition (obligation:operation (obligation:reading $layer) "~>*") (obligation:stack $ambient) $e $slot $names $sort $from $to $next))
        ((form (LCons (token "form-input") (LCons $sort (LCons $value LNil))))
         (gslt:unary-form "@" (obligation:call "well" LNil
            (LCons (case $ambient (((Bindings $g) $g) ($_ (token "(e. empty)"))))
              (LCons (gslt:binder-form $e (gslt:focus-term $e $sort))
                (LCons (gslt:binder-form $e (gslt:focus-term $e $value)) (LCons $next LNil)))))))
        ((form (LCons (token "inhabited") (LCons $sort $result)))
         (obligation:inhabit $e $slot $names $sort $result $next))
        ($_ (gslt:bad "unknown premise in a checked rule" $p))))))

; A service request is a suspended computation. A relation with no
; local definition is supplied by matching typed rows in the space.
(= (obligation:external $e $names $j $sorts $args $next)
   (let* (($tuple (form (LCons (token "tuple") (gslt:focus-fields $e $args))))
          ($row (gslt:ternary-form "row" (token (repr $j)) $sorts (gslt:under $names $tuple))))
     (gslt:unary-form "@" (gslt:binary-form "lookup-row" $row $next))))
(= (obligation:outside $scope $issuers LNil) False)
(= (obligation:outside $scope $issuers (LCons $need $rest))
   (case $need
     (((Relation $j)
       (if (or (gslt:member $j $issuers) (case $scope
           ((none False)
            ((some $keys)
             (let (form (LCons (token $key) LNil)) (gslt:premise-call (form (LCons (token $j) LNil)))
               (not (== (gslt:str-map-get $keys $key) LNil)))))))
           (obligation:outside $scope $issuers $rest)
           True))
      ($_ (obligation:outside $scope $issuers $rest)))))
(= (obligation:helpers $scope $issuers $entry $uses $observed $mode)
   (let* (($start (obligation:public $entry (reply:helpers (reply:requests $scope $uses $uses) LNil)))
          ($paths (if (gslt:member path $uses) (obligation:walks $observed $entry $mode $start) $start))
          ($fold (if (gslt:member each $uses) (obligation:fold $paths) $paths)))
     (reading:helpers $mode $entry
       (if (or (gslt:member provided $uses) (obligation:outside $scope $issuers $uses))
         (LCons ("supply" "(take (lookup-row (row $j $s $p) $k)) (read (row $j $s $p)) (make (* $k))") $fold)
         $fold))))

; The same inverse constructor rules that check a given term can
; enumerate its missing fields. A free symbol is an observation of
; supplied syntax. It cannot witness a missing closed constructor.
(= (obligation:closed-clauses LNil) LNil)
(= (obligation:closed-clauses (LCons ($name $clause) $rows))
   (let $tail (obligation:closed-clauses $rows)
     (if (== $name "free") $tail (LCons ($name $clause) $tail))))
(= (obligation:forms $prefix $lang $uses $tail)
   (if (gslt:member form-input $uses)
       (gslt:step-lines (str:concat $prefix "operand.")
          (obligation:closed-clauses (formation:clauses $lang LNil)) $tail)
       $tail))
