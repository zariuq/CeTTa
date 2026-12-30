(= (gslt:judgment-ports $head LNil) none)
(= (gslt:judgment-ports $head (LCons (JudgmentPorts $name $types $inputs $outputs $observation) $rest))
   (if (== $head $name) (some (JudgmentPorts $name $types $inputs $outputs $observation)) (gslt:judgment-ports $head $rest)))

; A query chooses which positions to supply. Read and type the author's
; arguments in source order before projecting any rule for that observer.
(= (gslt:judgment-names LNil) LNil)
(= (gslt:judgment-names (LCons (djudgment $name $a $b $o) $rest))
   (LCons $name (gslt:judgment-names $rest)))

(= (gslt:read-projections LNil $declared $seen) LNil)
(= (gslt:read-projections (LCons $entry $rest) $declared $seen)
   (case $entry
     ((($name $positions)
       (if (and (gslt:member $name $declared)
                (and (not (gslt:member $name $seen)) (== (get-metatype $positions) Expression)))
           (LCons ($name (gslt:tuple-list $positions))
             (gslt:read-projections $rest $declared (LCons $name $seen)))
           (LCons (gslt:bad "an observation chooses positions for one declared judgment once" $entry) LNil)))
      ($other (LCons (gslt:bad "a judgment observation is a name and a list of input positions" $other) LNil)))))

(= (gslt:unselected-ports LNil $selected) LNil)
(= (gslt:unselected-ports (LCons $i $rest) $selected)
   (let $tail (gslt:unselected-ports $rest $selected)
     (if (gslt:member $i $selected) $tail (LCons $i $tail))))

(= (gslt:select-ports LNil $fields) LNil)
(= (gslt:select-ports (LCons $i $rest) $fields)
   (let (some $field) (gslt:nth $fields $i)
     (LCons $field (gslt:select-ports $rest $fields))))

; A question may want all answers of a judgment, or the first one, where an inference may have an
; allowance: (First ALLOWANCES), a list of (NAME UNITS). Both read the judgment as it is.
(= (gslt:plain-observation $observation)
   (case $observation ((ordinary True) ((First $allowances) True) ($other False))))
; Before elaboration a scheme checks its one subject and one result.
; Its type parameters then precede the subject in the input prefix.
(= (gslt:observation-shape $op $tel $types $arity)
   (if (gslt:plain-observation $op) True
       (and (case $tel (((PortTelescope LNil $_) (== $arity 1)) ($_ (> $arity 0))))
            (and (== (gslt:length $types) (+ $arity 1))
                 (if (== $op "=") (== (gslt:at $types (- $arity 1)) (gslt:at $types $arity))
                     (layer:motion $op))))))
(= (gslt:read-judgment-ports $chosen LNil) LNil)
(= (gslt:read-judgment-ports $chosen (LCons (djudgment $name $telescope $arity $observation) $rest))
   (let* (($types (gslt:port-types $telescope))
          ($positions (gslt:range-from 0 (gslt:length $types)))
          ($default (gslt:take $arity $positions))
          ($inputs (case (gslt:lookup-type $chosen $name) (((some $override) $override) (none $default)))))
     (if (not (gslt:observation-shape $observation $telescope $types $arity))
         (LCons (gslt:bad "a computed judgment needs one input and output at the observation's sorts" $name) LNil)
       (if (and (and (== $inputs (gslt:dedup $inputs)) (gslt:all-member $inputs $positions))
              (or (gslt:plain-observation $observation) (== $inputs $default)))
         (LCons (JudgmentPorts $name $telescope $inputs (gslt:unselected-ports $positions $inputs) $observation)
           (gslt:read-judgment-ports $chosen $rest))
         (LCons (gslt:bad "invalid input positions for this judgment observation" ($name $inputs)) LNil)))))

; The diagonal of the declared conversion supplies formation at the
; remaining indices. The declaration is part of the theory being read.
(= (gslt:read-formations $readings LNil) LNil)
(= (gslt:read-formations $readings (LCons (dformation $sort $name) $rest))
   (case (gslt:judgment-ports $name $readings)
     (((some (JudgmentPorts $j $telescope $in $out ordinary))
       (case (gslt:port-types $telescope)
         (((LCons $a (LCons $b (LCons $index $indices)))
           (if (and (== $a (tbase $sort)) (== $b $a))
               (LCons ($sort (Conversion $j $in $out (LCons $index $indices)))
                 (gslt:read-formations $readings $rest))
               (LCons (gslt:bad "a formation judgment needs both endpoints at its declared sort" ($sort $name)) LNil)))
          ($other (LCons (gslt:bad "formation needs a declared conversion judgment with an index" ($sort $name)) LNil)))))
      ($other (LCons (gslt:bad "formation needs a declared conversion judgment with an index" ($sort $name)) LNil)))))

(= (gslt:project-judgment $head $inputs $outputs $arguments)
   (form (LCons (token $head) (gslt:select-ports (gslt:append $inputs $outputs) $arguments))))

(= (gslt:inference-names LNil) LNil)
(= (gslt:inference-names (LCons ($name $type) $rest)) (LCons $name (gslt:inference-names $rest)))
(= (gslt:opening-names LNil) LNil)
(= (gslt:opening-names (LCons (Opening $name $sort) $rest)) (LCons $name (gslt:opening-names $rest)))
(= (gslt:opening-sorts LNil) LNil)
(= (gslt:opening-sorts (LCons (Opening $name $sort) $rest)) (LCons $sort (gslt:opening-sorts $rest)))
(= (gslt:opening-tokens LNil) LNil)
(= (gslt:opening-tokens (LCons (Opening $name $sort) $rest))
   (LCons (format-args "${}" ($name)) (gslt:opening-tokens $rest)))

; All occurrences of a name matter. A constructor with parameters can
; precede a nullary declaration of the same name.
(= (gslt:declared-nullary $name $terms)
   (gslt:member $name (gslt:nullaries (gslt:rules-of-label $name $terms))))
(= (gslt:inference-pattern $terms $context $pattern)
   (gslt:explicit-subst (gslt:resolve-by gslt:declared-nullary $terms (gslt:inference-names $context) $pattern)))
(= (gslt:inference-patterns $terms $context LNil) LNil)
(= (gslt:inference-patterns $terms $context (LCons $pattern $rest))
   (LCons (gslt:inference-pattern $terms $context $pattern) (gslt:inference-patterns $terms $context $rest)))
(= (gslt:inference-value $language $context $scope $type $pattern)
   (gslt:formed-inference-value $language $context $scope $type
      (gslt:inference-pattern (gslt:language-term-index $language) $context $pattern)))
(= (gslt:formed-inference-value $language $context $scope $type $resolved)
   (gslt:read-inference-value unique $language $context $scope $type $resolved))

; Read each argument at its declared port. A source occurrence selects
; one legal operation before projection. A query may request all readings.
(= (gslt:read-inference-value $mode $language $context $scope $type $resolved)
   (let $checked (gslt:dedup (gslt:tuple-list (collapse
            (gslt:carrier-annotations $language $context (gslt:opening-sorts $scope) LNil $type $resolved))))
     (case $checked
       ((LNil (literal:argument-error $language $type $resolved))
        ((LCons $first $rest)
         (if (and (== $mode unique) (not (== $rest LNil)))
             (gslt:bad "a judgment argument has multiple formations" ($resolved $type))
             (let $view (gslt:choose-formation $checked)
               (if (== $mode source)
                   (gslt:explicit-rule-pattern inference $view right (gslt:length $scope) LNil $resolved)
                   (gslt:transform-pattern (formed inference $view) right (gslt:opening-tokens $scope) LNil $resolved)))))))))

(= (gslt:inference-arguments $mode $lang $context $scope LNil LNil) LNil)
(= (gslt:inference-arguments $mode $lang $context $scope (LCons $type $types) (LCons $value $values))
   (LCons (gslt:read-inference-value $mode $lang $context $scope $type $value)
          (gslt:inference-arguments $mode $lang $context $scope $types $values)))

(= (gslt:write-judgment-call $lang $declared $context $scope $read $call)
   (gslt:write-judgment-call-in unique $lang $declared $context $scope $read $call))
(= (gslt:write-judgment-call-in $mode $lang $declared $context $scope $read (judgment $head $arguments))
   (case (gslt:judgment-ports $head $declared)
     (((some (JudgmentPorts $name $telescope $inputs $outputs $observation))
       (if (or $read (gslt:plain-observation $observation))
           (if (== (+ (gslt:length $inputs) (gslt:length $outputs)) (gslt:length $arguments))
               (let* (($values (gslt:port-patterns $telescope
                                 (gslt:inference-patterns (gslt:language-term-index $lang) $context $arguments)))
                      ($types (gslt:port-instance $telescope $values))
                      ($fields (gslt:inference-arguments $mode $lang $context $scope $types $values)))
                 (if (== $mode source) (judgment $head $fields)
                     (gslt:project-judgment $head $inputs $outputs $fields)))
               (gslt:bad "an inference call has the wrong number of arguments" $head))
           (gslt:bad "a computed judgment is defined by its declared computation" $head)))
      (none (gslt:bad "an inference calls an undeclared judgment" $head)))))

(= (gslt:write-judgment-proof $lang $context $scope $op $a $b $lhs $rhs)
   (let* (($left (gslt:inference-value $lang $context $scope $a $lhs))
          ($right (gslt:inference-value $lang $context $scope $b $rhs))
          ($input (gslt:transform-type-in (gslt:opening-tokens $scope) $a))
          ($output (gslt:transform-type-in (gslt:opening-tokens $scope) $b))
          ($sorts (if (== $a $b) $input (format-args "(sorts {} {})" ($input $output)))))
     (if (== $op "/=")
         (form (LCons (token "check") (LCons
           (form (LCons (token "apart") (LCons $left (LCons $right LNil)))) LNil)))
         (case $op
           (((UsingFacts $relation $type $stack)
             (gslt:proof-call $sorts $left $relation $right
               (LCons (gslt:inference-value $lang $context $scope $type $stack) LNil)))
            ($plain (gslt:proof-call $sorts $left $plain $right LNil)))))))

; A proof within a local block may need the same stack at its focus.
; Read that last argument in the lexical scope of the endpoints.
(= (gslt:proof-call $sorts $left $op $right $extra)
   (form (LCons (token "prove") (LCons (token $sorts)
           (LCons $left (LCons (token $op) (LCons $right $extra)))))))

; In a premise these words also introduce operations of the calculus.
; A quoted head identifies the named judgment of the source theory.
(= (gslt:premise-operators)
   ("fresh" "with" "each" "reset" "empty" "check" "read" "absent" "once" "collect" "prove" "inhabited" "by" "="))
(= (gslt:premise-call $call)
   (case $call
     (((form (LCons (token $name) $args))
       (if (gslt:member $name (gslt:tuple-list (gslt:premise-operators)))
           (form (LCons (token (repr $name)) $args))
           $call))
      ($other $other))))

; not J(a, ..) names the declared inputs of J. A question can take other ports (gslt:read-judgment-ports). If it takes
; fewer inputs, the others stand among its outputs, and what not leaves out is $_ there.
(= (gslt:write-absence $mode $lang $declared $context $scope (judgment $head $arguments))
   (case (gslt:judgment-ports $head $declared)
     (((some (JudgmentPorts $name $telescope $inputs $outputs $observation))
       (let* (($count (gslt:length $arguments)) ($given (gslt:range-from 0 $count))
              ($known (gslt:shared-names $given $outputs)) ($unknown (gslt:filter-out $outputs $given))
              ($ports (JudgmentPorts $name (condition:first-ports $count $telescope) $inputs $known $observation)))
         (if (not (gslt:all-member $inputs $given)) (gslt:bad "a question takes an output that not leaves out" $head)
             (case (gslt:write-judgment-call-in $mode $lang (LCons $ports LNil) $context $scope True (judgment $head $arguments))
               (((form $fields)
                 (gslt:unary-form "absent"
                   (gslt:premise-call (form (if (== $known LNil) $fields
                     (gslt:append $fields (gslt:replicate (gslt:length $unknown) (token "$_") LNil)))))))
                ($call (absent $call)))))))
      ($none (gslt:bad "an inference calls an undeclared judgment" $head)))))

; Additional sorts supplied by a question guide formation. The
; signature used for declaration checks remains the authored one.
(= (gslt:judgment-sort-names $lang)
   (case (gslt:language-types $lang)
     (((Supported $raw $_ $_1) (gslt:unwrap-types $raw))
      ($plain $plain))))
(= (gslt:read-judgment-premise $mode $lang $declared $context $scope $premise)
   (case $premise
     (((RuleTest $form)
       (if (== $mode source) $premise
           (case $form
             (((UnderFacts $type $stack $test)
               (gslt:binary-form "prove" $test (gslt:inference-value $lang $context $scope $type $stack)))
              ($plain (gslt:unary-form "prove" $plain))))))
      ((opening $hint $type $body)
       (if (gslt:all-member (gslt:base-sorts $type) (gslt:judgment-sort-names $lang))
           (let* (($used (gslt:append (gslt:inference-names $context) (gslt:opening-names $scope)))
                  ($name (gslt:transform-name (some $hint) $used))
                  ($next (LCons (Opening $name $type) $scope))
                  ($inside (gslt:read-judgment-premises $mode $lang $declared $context $next $body)))
             (if (== $mode source) (opening $hint $type $inside)
                 (let $binding (form (LCons (token (format-args "${}" ($name)))
                                       (LCons (token (gslt:transform-type-in (gslt:opening-tokens $scope) $type)) LNil)))
                   (form (LCons (token "fresh") (LCons $binding $inside))))))
           (gslt:bad "a fresh variable has an undeclared sort" ($hint $type))))
      ((assuming $fact $body)
       (let* (($given (gslt:write-judgment-call-in $mode $lang $declared $context $scope True $fact))
              ($inside (gslt:read-judgment-premises $mode $lang $declared $context $scope $body)))
         (if (== $mode source) (assuming $given $inside)
             (form (LCons (token "with") (LCons $given $inside))))))
      ((absent $asked) (gslt:write-absence $mode $lang $declared $context $scope $asked))
      ((onceof $asked2)
       (let $one (gslt:write-judgment-call-in $mode $lang $declared $context $scope True $asked2)
         (if (== $mode source) (onceof $one) (gslt:unary-form "once" (gslt:premise-call $one)))))
      ((collecting $all $each $asked3)
       (case (gslt:lookup-type $context $all)
         (((some (tcoll $kind $element))
           (let $every (gslt:write-judgment-call-in $mode $lang $declared (LCons ($each $element) $context) $scope True $asked3)
             (if (== $mode source) (collecting $all $each $every)
                 (gslt:ternary-form "collect" (token (gslt:format "${}" $all)) (token (gslt:format "${}" $each))
                   (gslt:premise-call $every)))))
          ($_ (gslt:bad "what collects the answers has no collection sort" $all)))))
      ((proving $op $a $b $lhs $rhs)
       (if (gslt:all-member (gslt:append (gslt:base-sorts $a) (gslt:base-sorts $b)) (gslt:judgment-sort-names $lang))
           (if (== $mode source)
               (let $terms (gslt:language-term-index $lang)
                 (proving $op $a $b
                   (gslt:read-inference-value source $lang $context $scope $a (gslt:inference-pattern $terms $context $lhs))
                   (gslt:read-inference-value source $lang $context $scope $b (gslt:inference-pattern $terms $context $rhs))))
               (gslt:write-judgment-proof $lang $context $scope $op $a $b $lhs $rhs))
           (gslt:bad "a claim has an undeclared sort" ($a $b))))
      ($call (gslt:premise-call (gslt:write-judgment-call-in $mode $lang $declared $context $scope True $call))))))
(= (gslt:read-judgment-premises $mode $lang $declared $context $scope LNil) LNil)
(= (gslt:read-judgment-premises $mode $lang $declared $context $scope (LCons $p $ps))
   (LCons (gslt:read-judgment-premise $mode $lang $declared $context $scope $p)
          (gslt:read-judgment-premises $mode $lang $declared $context $scope $ps)))

(= (gslt:inference-context-sorts LNil) LNil)
(= (gslt:inference-context-sorts (LCons ($name $sort) $rest))
   (gslt:append (gslt:base-sorts $sort) (gslt:inference-context-sorts $rest)))
; A splice in an input needs a value already bound by the caller or an
; earlier result. A splice in a returned pattern binds the remainder of
; that result. Both rules apply equally to a call and a path premise.
(= (gslt:is-bare-carrier $terms $head)
   (case (gslt:find-rule $head $terms)
     (((some (grule $l $c $params $algebra $repr))
       (case $algebra
         (((indexed $ns $ts $res) False)
          ($plain (gslt:uses-bare-collection (grule $l $c $params $algebra $repr))))))
      (none False))))

(= (gslt:is-coll-pattern $p)
   (case $p
     (((coll $k $xs $t) True)
      ($other False))))

(= (gslt:spliced-names $terms $p)
   (case $p
     (((coll $kind $elements $rest)
       (let $inner1 (gslt:spliced-names-list $terms $elements)
         (case $rest
           (((some $name) (LCons $name $inner1))
            (none $inner1)))))
      ((apply $head $args)
       (let $inner2 (gslt:spliced-names-list $terms $args)
         (case $args
           (((LCons $arg LNil)
             (if (and (gslt:is-bare-carrier $terms $head) (not (gslt:is-coll-pattern $arg)))
                 (gslt:append (gslt:names $arg) $inner2)
                 $inner2))
            ($more $inner2)))))
      ((lambda $hint $body) (gslt:spliced-names $terms $body))
      ((mlambda $arity $names $body) (gslt:spliced-names $terms $body))
      ((subst $body $value)
       (gslt:append (gslt:spliced-names $terms $body) (gslt:spliced-names $terms $value)))
      ((sort-arrow $d $r)
       (gslt:append (gslt:spliced-names $terms $d) (gslt:spliced-names $terms $r)))
      ((sort-pi $n $d $r)
       (gslt:append (gslt:spliced-names $terms $d) (gslt:spliced-names $terms $r)))
      ($leaf LNil))))

(= (gslt:spliced-names-list $terms LNil) LNil)
(= (gslt:spliced-names-list $terms (LCons $p $ps))
   (gslt:append (gslt:spliced-names $terms $p) (gslt:spliced-names-list $terms $ps)))

(= (gslt:unbound-rests LNil $bound) LNil)
(= (gslt:unbound-rests (LCons $r $rs) $bound)
   (if (gslt:member $r $bound)
       (gslt:unbound-rests $rs $bound)
       (LCons $r (gslt:unbound-rests $rs $bound))))

(= (gslt:call-ports $lang $declared $context (judgment $head $arguments))
   (case (gslt:judgment-ports $head $declared)
     (((some (JudgmentPorts $j $telescope $inputs $outputs $observation))
       (if (== (+ (gslt:length $inputs) (gslt:length $outputs)) (gslt:length $arguments))
           (let $values (gslt:port-patterns $telescope
                          (gslt:inference-patterns (gslt:language-terms $lang) $context $arguments))
             (some (CallPorts (gslt:select-ports $inputs $values) (gslt:select-ports $outputs $values))))
           none))
      (none none))))

(= (gslt:check-rests-bound $rests $bound)
   (case (gslt:unbound-rests $rests $bound)
     ((LNil none)
      ((LCons $r $more)
       (some (gslt:bad "a collection remainder in an inference must be bound by a conclusion input or a premise output" $r))))))

(= (gslt:check-premise-rests $lang $index $declared $context $bound LNil) (Ok $bound))
(= (gslt:check-premise-rests $lang $index $declared $context $bound (LCons $premise $rest))
   (case $premise
     (((RuleTest $form) (gslt:check-premise-rests $lang $index $declared $context $bound $rest))
      ((opening $hint $type $body)
       (case (gslt:check-premise-rests $lang $index $declared $context $bound $body)
         (((Ok $next) (gslt:check-premise-rests $lang $index $declared $context $next $rest))
          ($bad1 $bad1))))
      ((assuming $fact $body)
       (let $used (case (gslt:call-ports $lang $declared $context $fact)
                    (((some (CallPorts $ins $outs))
                      (gslt:append (gslt:spliced-names-list $index $ins) (gslt:spliced-names-list $index $outs)))
                     (none LNil)))
         (case (gslt:check-rests-bound $used $bound)
           (((some $err1) (some $err1))
            (none (case (gslt:check-premise-rests $lang $index $declared $context $bound $body)
                    (((Ok $next2) (gslt:check-premise-rests $lang $index $declared $context $next2 $rest))
                     ($bad2 $bad2))))))))
      ((proving $op $a $b $lhs $rhs)
       (let* (($terms (gslt:language-terms $lang))
              ($left (gslt:inference-pattern $terms $context $lhs))
              ($right (gslt:inference-pattern $terms $context $rhs)))
         (let* (($test (== $op "/="))
                ($inputs (if $test (LCons $left (LCons $right LNil)) (LCons $left LNil)))
                ($after (if $test $bound (gslt:append (gslt:names $right) $bound))))
           (case (gslt:check-rests-bound (gslt:spliced-names-list $index $inputs) $bound)
             (((some $err2) (some $err2))
              (none (gslt:check-premise-rests $lang $index $declared $context $after $rest)))))))
      ((absent (judgment $head3 $arguments3))
       (let $used3 (gslt:spliced-names-list $index (gslt:inference-patterns (gslt:language-terms $lang) $context $arguments3))
         (case (gslt:check-rests-bound $used3 $bound)
           (((some $err4) (some $err4))
            (none (gslt:check-premise-rests $lang $index $declared $context $bound $rest))))))
      ((onceof $one) (gslt:check-premise-rests $lang $index $declared $context $bound (LCons $one $rest)))
      ((collecting $all $each $every)
       (case (gslt:check-premise-rests $lang $index $declared $context (LCons $each $bound) (LCons $every LNil))
         (((Ok $_1) (gslt:check-premise-rests $lang $index $declared $context (LCons $all $bound) $rest))
          ($bad3 $bad3))))
      ($call
       (case (gslt:call-ports $lang $declared $context $call)
         (((some (CallPorts $ins2 $outs2))
           (case (gslt:check-rests-bound (gslt:spliced-names-list $index $ins2) $bound)
             (((some $err3) (some $err3))
              (none (gslt:check-premise-rests $lang $index $declared $context
                      (gslt:append $bound (gslt:names-list $outs2)) $rest)))))
          ; An unresolved premise cannot supply a sort for a conclusion.
          ; Diagnose its signature before reporting dependent sort errors.
          (none (case $call
            (((judgment $j $_)
              (case (gslt:judgment-ports $j $declared)
                ((none (some (gslt:bad "an inference calls an undeclared judgment" $j)))
                 ($_ (some (gslt:bad "an inference call has the wrong number of arguments" $j))))))
             ($_ (gslt:check-premise-rests $lang $index $declared $context $bound $rest)))))))))))

(= (gslt:check-inference-rests $lang $declared $context $premises $conclusion)
   (case (gslt:call-ports $lang $declared $context $conclusion)
     (((some (CallPorts $ins $outs))
       (let* (($index (gslt:language-term-index $lang))
              ($initial (gslt:names-list $ins)))
         (case (gslt:check-premise-rests $lang $index $declared $context $initial $premises)
           (((Ok $final) (gslt:check-rests-bound (gslt:spliced-names-list $index $outs) $final))
            ($err $err)))))
      (none none))))

; A value of the term gives the value of an unknown that stands outside the
; arguments of other unknowns and is applied to distinct bound variables, if
; at all. A member of a vector has a place, a member of a bag has none.
(= (gslt:determined-names $term)
   (case $term
     (((fvar $x) (LCons $x LNil))
      ((apply invoke (LCons (fvar $x) $spine))
       (case (gslt:bound-spine $spine)
         (((some $indices) (if (== (gslt:dedup $indices) $indices) (LCons $x LNil) LNil))
          (none LNil))))
      ((apply invoke $fields) LNil)
      ((apply $label $fields) (gslt:collect-fields gslt:determined-names $fields))
      ((lambda $hint $body) (gslt:determined-names $body))
      ((mlambda $count $hints $body) (gslt:determined-names $body))
      ((coll vec $members $tail)
       (gslt:append (gslt:option-list $tail) (gslt:collect-fields gslt:determined-names $members)))
      ($other LNil))))


; What not asks has to be known where it asks it, with all that is assumed there: it is an input of the conclusion or
; stands in a premise before. Nothing else finds a value for it, and without one no question about the inference is
; decided. The answer is (Known NAMES) or what is wrong.
(= (gslt:known-after $formals $known $assumed LNil) (Known $known))
(= (gslt:known-after $formals $known $assumed (LCons $premise $rest))
   (case $premise
     (((absent (judgment $head $arguments))
       (case (gslt:undeclared (gslt:shared-names $formals (gslt:append (gslt:names-list $arguments) $assumed)) $known)
         ((LNil (gslt:known-after $formals $known $assumed $rest))
          ((LCons $name $more) (gslt:bad "what is asked after not has no value there" $name)))))
      ((opening $hint $type $body)
       (case (gslt:known-after $formals $known $assumed $body)
         (((Known $next) (gslt:known-after $formals $next $assumed $rest)) ($bad $bad))))
      ((assuming (judgment $head2 $facts) $body2)
       (case (gslt:known-after $formals $known (gslt:append (gslt:names-list $facts) $assumed) $body2)
         (((Known $next2) (gslt:known-after $formals $next2 $assumed $rest)) ($bad2 $bad2))))
      ((judgment $head3 $arguments3)
       (gslt:known-after $formals (gslt:append (gslt:names-list $arguments3) (gslt:append $assumed $known)) $assumed $rest))
      ((onceof $one) (gslt:known-after $formals $known $assumed (LCons $one $rest)))
      ((collecting $all $each $every) (gslt:known-after $formals (LCons $all (gslt:append $assumed $known)) $assumed $rest))
      ((proving $op $a $b $lhs $rhs)
       (gslt:known-after $formals (gslt:append (gslt:names $lhs) (gslt:append (gslt:names $rhs) (gslt:append $assumed $known)))
         $assumed $rest))
      ($other (gslt:known-after $formals $known $assumed $rest)))))
(= (gslt:check-absences $declared $rests $formals $premises (judgment $head $arguments))
   (case (gslt:judgment-ports $head $declared)
     (((some (JudgmentPorts $name $telescope $inputs $outputs $observation))
       (if (or (== (condition:absences $premises) LNil)
               (not (gslt:all-member $inputs (gslt:range-from 0 (gslt:length $arguments))))) none
           (case (gslt:known-after $formals (gslt:names-list (gslt:select-ports $inputs $arguments)) LNil $premises)
             (((Known $names) none) ((gslt:bad $why $unknown) (some (gslt:bad $why ($rests $unknown))))))))
      ($undeclared none))))
(= (gslt:check-inference $lang $declared $name $context $premises $conclusion)
   (case (gslt:check-inference-rests $lang $declared $context $premises $conclusion)
     ((none (gslt:check-absences $declared $name (gslt:inference-names $context) $premises $conclusion)) ($bad $bad))))

; A formal belongs to the enclosing rule even if it is only used under fresh.
(= (gslt:read-goal $lang $declared (dinference $name $context $premises $conclusion))
   (let* (($formals (gslt:inference-names $context))
          ($undeclared (gslt:undeclared (gslt:inference-context-sorts $context) (gslt:judgment-sort-names $lang))))
     (if (not (== (gslt:dedup $formals) $formals)) (gslt:bad "an inference declares a name twice" $name)
       (case $undeclared
         ((LNil
           (case (gslt:check-inference $lang $declared $name $context $premises $conclusion)
             (((some $bad) $bad)
              (none
               (let* (($head (gslt:write-judgment-call $lang $declared $context LNil False $conclusion))
                      ($calls (gslt:read-judgment-premises unique $lang $declared $context LNil $premises)))
                 (GoalClause $name $formals (gslt:premise-call $head) $calls))))))
          ((LCons $sort $_) (gslt:bad "an inference has a name of an undeclared sort" ($name $sort))))))))
(= (gslt:read-goals $lang $declared LNil) LNil)
(= (gslt:read-goals $lang $declared (LCons $r $rest))
   (LCons (gslt:read-goal $lang $declared $r) (gslt:read-goals $lang $declared $rest)))

(= (gslt:port-base-sorts LNil) LNil)
(= (gslt:port-base-sorts (LCons $type $rest))
   (gslt:append (gslt:base-sorts $type) (gslt:port-base-sorts $rest)))
(= (gslt:check-port-sorts $lang LNil) none)
(= (gslt:check-port-sorts $lang (LCons (JudgmentPorts $name $telescope $_in $_out $_obs) $rest))
   (if (gslt:all-member (gslt:port-base-sorts (gslt:port-types $telescope)) (gslt:judgment-sort-names $lang))
       (gslt:check-port-sorts $lang $rest)
       (gslt:bad "a judgment uses an undeclared sort" $name)))

(= (gslt:local-judgments LNil) LNil)
(= (gslt:local-judgments (LCons $premise $rest))
   (let $tail (gslt:local-judgments $rest)
     (case $premise
       (((opening $name $type $body) (gslt:append (gslt:local-judgments $body) $tail))
        ((assuming (judgment $head $arguments) $body) (LCons $head (gslt:append (gslt:local-judgments $body) $tail)))
        ($other $tail)))))
(= (gslt:inference-families LNil) LNil)
(= (gslt:inference-families (LCons (dinference $n $context $premises $goal) $rest))
   (gslt:append (gslt:local-judgments $premises) (gslt:inference-families $rest)))
(= (gslt:judgment-presentation $items)
   (let* (($modes (gslt:declarations-of-kind judgment $items))
          ($rules (gslt:declarations-of-kind inference $items))
          ($families (gslt:dedup (gslt:inference-families (gslt:declaration-bodies $rules)))))
     (JudgmentPresentation $modes $rules $families)))

; Retain the originating declaration for every reading. Two different
; declarations with the same conclusion are two distinct proofs.
(= (gslt:inference-reading $lang $ports (item $origin $label (dinference $name $context $premises $goal)))
   (gslt:inference-in (literal:at $lang (inference $name)) $ports $origin $label $name $context $premises $goal))
(= (gslt:inference-in $lang $ports $origin $label $name $context $premises $goal)
   (item $origin $label
     (dinference $name $context
       (gslt:read-judgment-premises source $lang $ports $context LNil $premises)
       (gslt:write-judgment-call-in source $lang $ports $context LNil False $goal))))

(= (gslt:inference-readings $lang $ports LNil) LNil)
(= (gslt:inference-readings $lang $ports (LCons $here $rest))
   (let* (($forms (gslt:dedup (gslt:tuple-list (collapse (gslt:inference-reading $lang $ports $here)))))
          ($tail (gslt:inference-readings $lang $ports $rest)))
     (if (== $forms LNil) (LCons (gslt:bad "the sorts in this inference do not fit, or a name in it has none" $here) LNil)
         (gslt:append $forms $tail))))

(= (gslt:formed-equation-origin $name LNil)
   (gslt:bad "the formed equation has no originating declaration" $name))
(= (gslt:formed-equation-origin $name (LCons (item $origin $site (dequation (equation $label $c $ps $l $r $b))) $rest))
   (if (== $name $label) (formed $origin) (gslt:formed-equation-origin $name $rest)))

(= (gslt:formed-equation-items $items LNil) LNil)
(= (gslt:formed-equation-items $items (LCons $law $rest))
   (let (dinference $name $ctx $ps $goal) $law
     (LCons (item (gslt:formed-equation-origin $name $items) (lbl equation $name) $law)
       (gslt:formed-equation-items $items $rest))))

; Compilation, observation and transport read the same ordered clauses.
(= (gslt:judgment-clauses $lang $ports $items $rules)
   (let* (($declared (gslt:declaration-bodies (gslt:declarations-of-kind formation $items)))
          ($formations (gslt:read-formations $ports $declared)))
     (case (gslt:bad-in $formations)
       (((some (gslt:bad $reason $detail)) (gslt:invalid $reason $detail))
        (none (case (gslt:read-formation-equations $lang $formations)
          (((ConversionLaws $reading $equations)
            (let* (($marked (gslt:formed-equation-items (gslt:declarations-of-kind equation $items) $equations))
                   ($select (and (not (and (== $rules LNil) (== $marked LNil)))
                                 (gslt:has-collection-operation (gslt:language-terms $lang))))
                   ($ordinary (if $select (gslt:inference-readings $lang $ports $rules) $rules))
                   ($laws (if $select (gslt:inference-readings $lang $ports $marked) $marked)))
              (case (gslt:bad-in ($ordinary $laws))
                ((none (JudgmentClauses $reading $formations $ordinary $laws))
                 ((some (gslt:bad $reason $detail)) (gslt:invalid $reason $detail))))))
           ($issue $issue))))))))

; A lexical declaration denotes whole words. Use the same LBNF grammar
; and token compiler as the source reader, including language subtraction.
(= (gslt:regex-text LNil) "")
(= (gslt:regex-text (LCons $piece $rest))
   (gslt:format "{} {}" $piece (gslt:regex-text $rest)))

(= (gslt:token-rule $name LNil) none)
(= (gslt:token-rule $name (LCons $row $rest))
   (let $tail (gslt:token-rule $name $rest)
     (case $row
       (((lexToken $label $pattern)
          (if (== $label $name)
              (if (or (== $tail none) (== $tail (some $pattern))) (some $pattern)
                  (gslt:bad "conflicting token declarations" $name))
              $tail))
        ($_ $tail)))))

(= (gslt:read-token $sort $pattern)
   (let $text (if (== $pattern builtin) "Read . Word ::= Ident ;"
                    (gslt:format "token Lexeme {} ; Read . Word ::= Lexeme ;" (gslt:regex-text $pattern)))
     (case (lbnf:read-text $text)
       (((LbnfReadValueV1 $_ $_2 $document)
         (case (lbnf:lower-document $document "Token" "Word" (SyntaxLexicalPolicyV1 bnfc-documented))
           (((SyntaxGSLTAdmittedV1 $entry)
             (case (langdef:inspect-syntax-gslt (SyntaxGSLTAdmittedV1 $entry))
               (((SyntaxGSLTInspectionV1 $_3
                   (GSLTParserProfileLayerV2 $_4 $_5 $_6 $_7
                     (ParserTokenLayerV1 $_8 (LCons (RegularTokenDeclV1 "Lexeme" $_9 $rx TokenTextV1 $_10) $_11)
                         $_12 $_13 $_14)) $_15 $_16)
                  (Regular $rx))
                ((SyntaxGSLTInspectionV1 $_17
                   (GSLTParserProfileLayerV2 $_18 $_19 $_20 $_21
                     (ParserTokenLayerV1 $_22 (LCons (RegularTokenDeclV1 "Ident" $_23 $rx TokenIdentV1 $_24) $_25)
                         $_26 $_27 $_28)) $_29 $_30)
                  (if (== $pattern builtin) (Regular $rx) (gslt:bad "missing token language" $sort)))
                ($_31 (gslt:bad "missing token language" $sort)))))
            ($bad (gslt:bad "inadmissible token language" ($sort $bad))))))
        ($bad (gslt:bad "ill-formed token language" ($sort $bad)))))))

(= (gslt:literal-kind $grammar $origin $label $info)
   (case (gslt:token-rule $label $grammar)
     (((some $pattern)
       (if (== $info (some "raw"))
           (gslt:read-token $label $pattern)
           (gslt:bad "conflicting literal carriers" $label)))
      (none
       (case $info
         (((some "String") String)
          ((some "Int") Integer)
          ((some "Bool") Bool)
          ((some "raw")
           (case $origin
             (((origin implicit sort $_)
               (case $label (("String" String) ("Integer" Integer) ("Double" Double)
                             ("Char" (Regular rx-any)) ("Ident" (gslt:read-token $label builtin))
                             ($_2 none))))
              ($_3 none))))
          ($_4 none))))
      ($bad $bad))))

(= (gslt:carrier-rows $grammar LNil) LNil)
(= (gslt:carrier-rows $grammar (LCons (item $origin (lbl sort $label) (dsort $name $info)) $rest))
   (let $tail (gslt:carrier-rows $grammar $rest)
     (case (gslt:literal-kind $grammar $origin $label $info)
       ((none $tail) ($kind (LCons ($kind $name) $tail))))))

(= (gslt:literal-carriers $items)
   (gslt:carrier-rows (gslt:lexical-rules (gslt:items-of-kind grammar $items))
                      (gslt:declarations-of-kind sort $items)))

(= (gslt:write-carriers LNil) ())
(= (gslt:write-carriers (LCons ($kind $sort) $rest))
   (let $row (case $kind
              (((Regular $rx)
                (let $table (tcalc:token-automaton $rx)
                  (if (== (car-atom $table) dfa) (Token $sort $table)
                      (gslt:no-reading (token $sort)))))
               ($_ ($kind $sort))))
     (let $tail (gslt:write-carriers $rest) (cons-atom $row $tail))))

; A missing recognizer says nothing about the syntax of a token.
; Propagate it to the caller without constructing a partial signature.
(= (gslt:signature-rows $rows $whole)
   (if (== $rows ()) (cons-atom object-signature $whole)
       (let ($row $rest) (decons-atom $rows)
         (case $row
           (((gslt:no-reading $need) (gslt:no-reading $need))
            ($present (gslt:signature-rows $rest $whole)))))))
(= (gslt:object-signature $items)
   (let $rows (gslt:write-carriers (gslt:literal-carriers $items))
     (gslt:signature-rows $rows $rows)))

; ---- circles through not ----
; Transforms and proofs decide the judgments in layers, so layered refuses a circle. Equations ask at once what stands
; after not: there a circle does not end, and the reading is direct.
; A question that has to have no answer is decided before the one that asks it, so its judgment may not lead back there.
; A step or an equation asks all that the conditions of the rewrites and equations ask. It is "~>" here.
(= (gslt:asked-by LNil) LNil)
(= (gslt:asked-by (LCons $premise $rest))
   (let $more (gslt:asked-by $rest)
     (case $premise
       (((judgment $name $arguments) (LCons $name $more))
        ((query $name2 $arguments2) (LCons $name2 $more))
        ((absent $call) (gslt:append (gslt:asked-by (LCons $call LNil)) $more))
        ((onceof $one) (gslt:append (gslt:asked-by (LCons $one LNil)) $more))
        ((collecting $_4 $_5 $every) (gslt:append (gslt:asked-by (LCons $every LNil)) $more))
        ((opening $hint $type $body) (gslt:append (gslt:asked-by $body) $more))
        ((assuming $fact $body2) (gslt:append (gslt:asked-by $body2) $more))
        ((allof $from $member $body3) (gslt:append (gslt:asked-by (LCons $body3 LNil)) $more))
        ((RuleTest (UnderFacts $_ $_1 $form)) (obligation:asked $form $more))
        ((RuleTest $form) (obligation:asked $form $more))
        ((proving "/=" $a $b $l $r) $more)
        ((fresh $x $term) $more)
        ($computed (LCons "~>" $more))))))
(= (gslt:asked-in $declaration)
   (case $declaration
     (((dinference $name $context $premises $goal) (Asks $name (gslt:asked-by $premises)))
      ((equation $name2 $context2 $premises2 $l2 $r2 $b2) (Asks $name2 (gslt:asked-by $premises2)))
      ((rewrite $name3 $context3 $premises3 $l3 $r3 $b3) (Asks $name3 (gslt:asked-by $premises3))))))
(= (gslt:asks-each $from LNil $edges) $edges)
(= (gslt:asks-each $from (LCons $to $more) $edges) (LCons ($from $to) (gslt:asks-each $from $more $edges)))
(= (gslt:asked-edges LNil $edges) $edges)
(= (gslt:asked-edges (LCons $declaration $rest) $edges)
   (let (Asks $name $asked) (gslt:asked-in $declaration)
     (gslt:asks-each (case $declaration (((dinference $n $c $ps (judgment $head $arguments)) $head) ($step "~>"))) $asked
       (gslt:asked-edges $rest $edges))))
(= (gslt:computed-edges LNil) LNil)
(= (gslt:computed-edges (LCons (JudgmentPorts $name $telescope $inputs $outputs $observation) $rest))
   (let $more (gslt:computed-edges $rest)
     (if (gslt:plain-observation $observation) $more (LCons ($name "~>") $more))))
(= (gslt:leads-to $edges LNil $seen) $seen)
(= (gslt:leads-to $edges (LCons $name $todo) $seen)
   (if (gslt:member $name $seen) (gslt:leads-to $edges $todo $seen)
       (gslt:leads-to $edges (gslt:append (gslt:str-map-get $edges $name) $todo) (LCons $name $seen))))

; The first inference of a circle through not, (some NAME JUDGMENT) or none
(= (gslt:circle $edges $declared LNil) none)
(= (gslt:circle $edges $declared (LCons (dinference $name $context $premises (judgment $head $arguments)) $rest))
   (case (gslt:leading-back $edges $head (gslt:asked-by (condition:absences $premises)))
     ((none (gslt:circle $edges $declared $rest))
      ((some $asked) (some (gslt:asking-name $name $declared) $asked)))))
(= (gslt:leading-back $edges $head LNil) none)
(= (gslt:leading-back $edges $head (LCons $asked $more))
   (if (gslt:member $head (gslt:leads-to $edges (LCons $asked LNil) LNil)) (some $asked)
       (gslt:leading-back $edges $head $more)))
; The inference of not:J (condition:name) stands for the rewrite or the equation that asks it.
(= (gslt:asking-name $name LNil) $name)
(= (gslt:asking-name $name (LCons $declaration $rest))
   (if (not (condition:is-test $name)) $name
       (let (Asks $asking $asked) (gslt:asked-in $declaration)
         (if (gslt:member $name $asked) $asking (gslt:asking-name $name $rest)))))
; The first premise with not among some items, (some NAME JUDGMENT) or none
(= (gslt:first-absence $items) (let $declared (gslt:declared-in $items) (gslt:absence-in $declared $declared)))
(= (gslt:declared-in LNil) LNil)
(= (gslt:declared-in (LCons (item $origin $label $body) $rest))
   (let $more (gslt:declared-in $rest)
     (case $body
       (((dinference $name $context $premises $goal) (LCons $body $more))
        ((dequation $equation) (LCons $equation $more))
        ((drewrite $rewrite) (LCons $rewrite $more))
        ($other $more)))))
(= (gslt:absence-in $declared LNil) none)
(= (gslt:absence-in $declared (LCons $declaration $rest))
   (case $declaration
     (((dinference $name $context $premises $goal)
       (case (condition:absences $premises)
         (((LCons (judgment $judgment $arguments) $more) (some (gslt:asking-name $name $declared) $judgment))
          ($none (gslt:absence-in $declared $rest)))))
      ($other (gslt:absence-in $declared $rest)))))
(= (gslt:check-circles $ports (language $n $types $terms $equations $rewrites) $items)
   (if (== (gslt:first-absence $items) none) none
       (let* (($inferences (gslt:declaration-bodies $items))
              ($declared (gslt:append $equations (gslt:append $rewrites $inferences))))
         (case (gslt:circle (gslt:str-map-build (gslt:asked-edges $declared (gslt:computed-edges $ports))) $declared $inferences)
           (((some $declaration $asked) (some (gslt:bad "a judgment after not leads back to the one that asks" ($declaration $asked))))
            ($none none))))))

; Formation, the signature and stratification are checked before emission.
; A signature describes the source. It is never a second executable program.
(= (gslt:checked-judgments $layers $lang $ports $items $rules $families $projected)
   (case (gslt:judgment-clauses $lang $ports $items $rules)
     (((JudgmentClauses $reading $formations $ordinary $laws)
       (let* (($circle (if (== $layers layered) (gslt:check-circles $ports $reading (gslt:append $ordinary $laws)) none))
              ($sorts (gslt:check-port-sorts $lang $ports))
              ($signature (gslt:object-signature $items))
              ($source (gslt:declaration-bodies $ordinary))
              ($clauses (gslt:read-goals $reading $ports $source)))
         (case (gslt:bad-in ($signature $sorts $circle $clauses))
           (((some (gslt:bad $reason $detail)) (gslt:invalid $reason $detail))
            (none (case $signature
                    (((gslt:no-reading $_) $signature)
                     ($ok (CheckedJudgments $reading $formations $ports $clauses $laws $ordinary $signature $families $projected)))))))))
      ($issue $issue))))

(= (gslt:transform-theory $lang $value)
   (gslt:transform-theory-observing $lang $value LNil))

(= (gslt:transform-theory-observing $lang $value $observations)
   (gslt:transform-theory-at $lang $value $observations LNil))

(= (gslt:transform-theory-at $lang $value $observations $support)
   (gslt:compile-steps (gslt:supported $lang $support) $value $observations))

; Every target starts from the same goals: the sorts are checked, local
; assumptions are operands, and each inference is a clause with its
; formals, its goal and its premises. The answer is (Goals LANGUAGE PORTS
; CLAUSES ITEMS ORDINARY) or what is wrong with the declarations.
(= (gslt:goals-of $layers $lang (gvalue $items $exports $origins $collections $notation) $observations)
   (let $checked (gslt:check-declarations-in $layers $lang $items $observations)
     (case $checked
       (((CheckedJudgments $reading $formations $ports $clauses $laws $ordinary $_ $families $_2)
         (if (== $families LNil)
             (gslt:checked-goals $reading $ports $clauses $laws $items $ordinary)
             (hyp:lower $layers $checked (gvalue $items $exports $origins $collections $notation) $observations)))
        ($bad $bad)))))

(= (gslt:compile-declarations $lang $value $observations)
   (case (gslt:goals-of layered $lang $value $observations)
     (((Goals $reading $ports $clauses $items $ordinary)
       (gslt:step-program $reading $ports $clauses $items $ordinary))
      ($bad $bad))))

; The checked reading retains only structural equations. Each formed
; law is a rule of its conversion judgment with both endpoint diagonals
; and all the written conditions. Issue these in the same order as the
; source judgment reader, after the explicit inference clauses.
(= (gslt:checked-goals $reading $ports $clauses $laws $items $ordinary)
   (let $extra (gslt:read-goals $reading $ports (gslt:declaration-bodies $laws))
     (case (gslt:bad-in $extra)
       (((some $bad) (gslt:diagnostic $bad))
        (none (Goals $reading $ports (gslt:append $clauses $extra) $items
                (gslt:append $ordinary $laws)))))))

(= (gslt:check-declarations $lang $items $observations) (gslt:check-declarations-in layered $lang $items $observations))
(= (gslt:check-declarations-in $layers $source $items $observations)
   (let (JudgmentPresentation $judgments $rules $family-names) (gslt:judgment-presentation $items)
     (let* (($lang (if (== $rules LNil) $source (gslt:prepare-language $source)))
            ($declarations (gslt:declaration-bodies $judgments))
            ($choices (gslt:read-projections $observations (gslt:judgment-names $declarations) LNil)))
       (case (gslt:bad-in $choices)
         (((some (gslt:bad $reason $detail)) (gslt:invalid $reason $detail))
          (none
           (let $readings (gslt:read-judgment-ports $choices $declarations)
             (case (gslt:bad-in $readings)
               (((some (gslt:bad $reason $detail)) (gslt:invalid $reason $detail))
                (none
                 (gslt:checked-judgments $layers $lang $readings $items $rules $family-names (not (== $choices LNil)))))))))))))
