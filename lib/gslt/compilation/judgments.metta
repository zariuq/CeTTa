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
(= (gslt:write-allowances LNil) LNil)
(= (gslt:write-allowances (LCons ($name $units) $rest))
   (LCons (form (LCons (token $name) (LCons (token (repr $units)) LNil))) (gslt:write-allowances $rest)))

(= (gslt:read-judgment-ports $chosen LNil) LNil)
(= (gslt:read-judgment-ports $chosen (LCons (djudgment $name $telescope $arity $observation) $rest))
   (let* (($types (gslt:port-types $telescope))
          ($positions (gslt:range-from 0 (gslt:length $types)))
          ($default (gslt:take $arity $positions))
          ($inputs (case (gslt:lookup-type $chosen $name) (((some $override) $override) (none $default)))))
     (if (and (and (== $inputs (gslt:dedup $inputs)) (gslt:all-member $inputs $positions))
              (or (gslt:plain-observation $observation) (== $inputs $default)))
         (LCons (JudgmentPorts $name $telescope $inputs (gslt:unselected-ports $positions $inputs) $observation)
           (gslt:read-judgment-ports $chosen $rest))
         (LCons (gslt:bad "invalid input positions for this judgment observation" ($name $inputs)) LNil))))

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
(= (gslt:opening-names (LCons (BoundOpening $name $sort) $rest)) (LCons $name (gslt:opening-names $rest)))
(= (gslt:opening-names (LCons (Opening $name $sort) $rest)) (LCons $name (gslt:opening-names $rest)))
(= (gslt:opening-sorts LNil) LNil)
(= (gslt:opening-sorts (LCons (BoundOpening $name $sort) $rest)) (LCons $sort (gslt:opening-sorts $rest)))
(= (gslt:opening-sorts (LCons (Opening $name $sort) $rest)) (LCons $sort (gslt:opening-sorts $rest)))
(= (gslt:opening-tokens LNil) LNil)
(= (gslt:opening-tokens (LCons (BoundOpening $name $sort) $rest)) (LCons $name (gslt:opening-tokens $rest)))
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
         (form (LCons (token "prove") (LCons (token $sorts)
           (LCons $left (LCons (token $op) (LCons $right LNil)))))))))

; In a premise these words also introduce operations of the calculus.
; A quoted head identifies the named judgment of the source theory.
(= (gslt:premise-operators)
   ("fresh" "with" "each" "reset" "empty" "check" "read" "absent" "prove" "by" "="))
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

(= (gslt:read-judgment-premise $mode $lang $declared $context $scope $premise)
   (case $premise
     ((search-cutoff (if (== $mode source) search-cutoff (token "...")))
      ((opening $hint $type $body)
       (if (gslt:all-member (gslt:base-sorts $type) (gslt:language-types $lang))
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
      ((proving $op $a $b $lhs $rhs)
       (if (gslt:all-member (gslt:append (gslt:base-sorts $a) (gslt:base-sorts $b)) (gslt:language-types $lang))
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
(= (gslt:rule-parameters LNil) LNil)
(= (gslt:rule-parameters (LCons ($name $sort) $rest))
   (LCons (form (LCons (gslt:transform-variable inference right LNil LNil $name)
                       (LCons (gslt:type-tree LNil $sort) LNil)))
          (gslt:rule-parameters $rest)))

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
; A formal belongs to the enclosing rule even if it is only used under fresh.
; A goal carries a quoted success continuation. Opening a rule is
; one firing. The next premise can receive values from earlier ones
; through ordinary substitution into the quoted continuation.
(= (gslt:continue-goals LNil $k) (gslt:unary-form "*" $k))
(= (gslt:continue-goals (LCons $call $rest) $k)
   (let $next (if (== $rest LNil) $k (gslt:unary-form "@" (gslt:continue-goals $rest $k)))
     (case $call
       (((Under $sort $name $inside)
         (let $exit (gslt:unary-form "@" (gslt:unary-form "@exit" $next))
           (gslt:binary-form "@scope" $sort (gslt:binder-form $name (gslt:continue-goals $inside $exit)))))
        ($simple (gslt:binary-form "goal" $simple $next))))))

; A comparison that uses a reply runs at its own position. The
; compound head is distinct from every source judgment. Each sort
; has one test rule per relation used by the page.
(= (gslt:test-call $op $type $left $right)
   (form (LCons (gslt:unary-form $op $type) (LCons $left (LCons $right LNil)))))
(= (gslt:test-rule Exit $index)
   (let* (($k (token "$next"))
          ($exit (gslt:binder-form "x" (gslt:unary-form "@exit" $k)))
          ($take (gslt:unary-form "take" (gslt:binary-form "@scope" (token "$sort") $exit)))
          ($make (gslt:unary-form "make" (gslt:unary-form "*" $k))))
     (form (gslt:tuple-list ((token "transform") (token (repr "scope:exit")) $take $make)))))
(= (gslt:test-rule (Test $op $sort) $index)
   (let* (($type (gslt:type-tree LNil $sort)) ($x (token "$left")) ($y (token "$right")) ($k (token "$next"))
          ($name (gslt:format "test:{}:{}" $op $index))
          ($label (token (repr $name)))
          ($call (gslt:test-call $op $type $x $y))
          ($take (gslt:unary-form "take" (gslt:binary-form "goal" $call $k)))
          ($ports (form (gslt:tuple-list ((token "ports") (token "(0 1)")
                    (gslt:binary-form "in" $type $type) (token "(out)")))))
          ($check (gslt:unary-form "check" (gslt:binary-form $op $x $y)))
          ($make (gslt:unary-form "make" (gslt:unary-form "*" $k))))
     (form (gslt:tuple-list ((token "transform") $label $take $ports $check $make)))))
(= (gslt:late-tests LNil $called) LNil)
(= (gslt:late-tests (LCons $p $ps) $called)
   (case $p
     (((proving $op $a $b $x $y)
       (let $tail (gslt:late-tests $ps $called)
         (if $called (LCons (Test $op $a) $tail) $tail)))
      ((opening $hint $type $body)
       (LCons Exit (gslt:late-tests (gslt:append $body $ps) True)))
      ($call (gslt:late-tests $ps True)))))
(= (gslt:needed-tests LNil) LNil)
(= (gslt:needed-tests (LCons (dinference $name $ctx $ps $conclusion) $rs))
   (gslt:append (gslt:late-tests $ps False) (gslt:needed-tests $rs)))
(= (gslt:test-rules LNil $index) LNil)
(= (gslt:test-rules (LCons $op $rest) $index)
   (LCons (gslt:test-rule $op $index) (gslt:test-rules $rest (+ 1 $index))))

(= (gslt:returned-sorts LNil) LNil)
(= (gslt:returned-sorts (LCons (JudgmentPorts $j $tel $in $out $mode) $rest))
   (gslt:append (gslt:select-ports $out (gslt:port-types $tel)) (gslt:returned-sorts $rest)))
(= (gslt:reply-call $type $value $proposal)
   (gslt:test-call "return" $type $value $proposal))
(= (gslt:return-rules LNil $index) LNil)
(= (gslt:return-rules (LCons $sort $rest) $index)
   (let* (($type (gslt:type-tree LNil $sort)) ($x (token "$value")) ($k (token "$next"))
          ($name (gslt:format "return:{}" $index))
          ($label (token (repr $name)))
          ($call (gslt:reply-call $type $x $x))
          ($take (gslt:unary-form "take" (gslt:binary-form "goal" $call $k)))
          ($ports (form (gslt:tuple-list ((token "ports") (token "(0 1)")
                   (gslt:unary-form "in" $type) (gslt:unary-form "out" $type)))))
          ($make (gslt:unary-form "make" (gslt:unary-form "*" $k)))
          ($rule (form (gslt:tuple-list ((token "transform") $label $take $ports $make)))))
     (LCons $rule (gslt:return-rules $rest (+ 1 $index)))))

; Under a fresh binder, matching the shape of an answer before the
; premises compute its fields can demand a function of an unknown.
; Pass the proposal forward and match the actual result on return.
(= (gslt:reply-fields LNil LNil $used $k) (Reply LNil $k))
(= (gslt:reply-fields (LCons $type $types) (LCons $x $xs) $used $k)
   (let* (($fresh (gslt:unused-binder-name "answer" $used))
          ((Reply $args $tail) (gslt:reply-fields $types $xs (LCons $fresh $used) $k)))
     (case $x
       (((token $var) (Reply (LCons $x $args) $tail))
        ((form $items)
         (let* (($arg (gslt:transform-variable inference right LNil LNil $fresh))
                ($call (gslt:reply-call $type $x $arg)))
           (Reply (LCons $arg $args) (gslt:unary-form "@" (gslt:binary-form "goal" $call $tail)))))))))
(= (gslt:reply-head $ports $context (form (LCons (token $name) $args)) $goals $k)
   (case (gslt:judgment-ports $name $ports)
     (((some (JudgmentPorts $j (PortTelescope LNil $types) $inputs $outputs ordinary))
       (let* (($head (form (LCons (token $name) $args)))
              (($known $returned) (gslt:cut (gslt:length $inputs) $args))
              ($keys (gslt:field-tokens $returned LNil)))
         (if (or (== $outputs LNil)
                 (and (== $goals LNil) (not (gslt:member (token "@apply") $keys))))
           (Conclusion $head $k)
           (let* (($made (gslt:continue-goals $goals $k))
                  ($given (gslt:field-tokens $known (gslt:field-tokens (LCons $made LNil) LNil))))
             (if (== (gslt:result-checks $context $given $keys LNil) LNil)
               (let* (($sorts (gslt:mode-sorts (gslt:select-ports $outputs $types)))
                      ((Reply $fields $cont) (gslt:reply-fields $sorts $returned (gslt:inference-names $context) $k)))
                 (Conclusion (form (LCons (token $name) (gslt:append $known $fields))) $cont))
               (Conclusion $head $k))))))
      ($other (gslt:bad "a firing needs closed input sorts" $name)))))

(= (gslt:firing-body $lang $ports $context $scope LNil $guards $goals)
   (Sequence $guards (gslt:reverse $goals)))
(= (gslt:firing-body $lang $ports $context $scope (LCons $premise $rest) $guards $goals)
   (case $premise
     (((judgment $relation $args)
       (let $call (gslt:write-judgment-call $lang $ports $context $scope True $premise)
         (gslt:firing-body $lang $ports $context $scope $rest $guards (LCons $call $goals))))
      ((opening $hint $type $body)
       (if (gslt:all-member (gslt:base-sorts $type) (gslt:language-types $lang))
         (let* (($used (gslt:append (gslt:inference-names $context) (gslt:opening-names $scope)))
                ($name (gslt:transform-name (some $hint) $used))
                ($next (LCons (BoundOpening $name $type) $scope)))
           (case (gslt:firing-body $lang $ports $context $next $body LNil LNil)
             (((Sequence LNil $inside)
               (let $frame (Under (gslt:type-tree (gslt:opening-tokens $scope) $type) $name $inside)
                 (gslt:firing-body $lang $ports $context $scope $rest $guards (LCons $frame $goals))))
              ($bad $bad))))
         (gslt:bad "a fresh variable has an undeclared sort" ($hint $type))))
      ((proving $op $a $b $lhs $rhs)
       (if (and (== $a $b) (or (== $op "/=") (== $op "=")))
         (let* (($left (gslt:inference-value $lang $context $scope $a $lhs))
                ($right (gslt:inference-value $lang $context $scope $b $rhs)))
           (if (== ($scope $goals) (LNil LNil))
             (let $check (gslt:unary-form "check" (gslt:binary-form $op $left $right))
               (gslt:firing-body $lang $ports $context $scope $rest (LCons $check $guards) $goals))
             (let $call (gslt:test-call $op (gslt:type-tree LNil $a) $left $right)
               (gslt:firing-body $lang $ports $context $scope $rest $guards (LCons $call $goals)))))
         (gslt:bad "a direct comparison needs equality or apartness at one sort" $premise)))
      ($other (gslt:bad "premise needs a scoped continuation" $other)))))

; Only a formal occurring in the inputs or a premise receives a type
; check there. Check any other returned parameter at the point where
; it leaves the rule. A comparison alone cannot establish its type.
(= (gslt:field-tokens LNil $acc) $acc)
(= (gslt:field-tokens (LCons (form $children) $rest) $acc)
   (gslt:field-tokens $rest (gslt:field-tokens $children $acc)))
(= (gslt:field-tokens (LCons (token $text) $rest) $acc)
   (gslt:field-tokens $rest (LCons (token $text) $acc)))
(= (gslt:result-checks LNil $given $returned $body) $body)
(= (gslt:result-checks (LCons ($name $sort) $context) $given $returned $body)
   (let* (($var (gslt:transform-variable inference right LNil LNil $name))
          ($rest (gslt:result-checks $context $given $returned $body)))
     (if (or (gslt:member $var $given) (not (gslt:member $var $returned))) $rest
       (LCons (gslt:unary-form "check" (gslt:binary-form "formed" $var (gslt:type-tree LNil $sort))) $rest))))
(= (gslt:reply-guards $context $arguments $inputs $body)
   (let* ((($known $returned) (gslt:cut (gslt:length $inputs) $arguments))
          ($make (gslt:take 1 (gslt:reverse $body)))
          ($given (gslt:field-tokens $known (gslt:field-tokens $make LNil))))
     (gslt:result-checks $context $given (gslt:field-tokens $returned LNil) $body)))

; Field 1 of the first take is the projected call. Its required inputs
; must be supplied. A proposed answer can contain shared unknowns.
(= (gslt:firing-ports $ports $context (form (LCons (token $name) $arguments)) $body)
   (case (gslt:judgment-ports $name $ports)
     (((some (JudgmentPorts $j (PortTelescope LNil $types) $inputs $outputs ordinary))
       (let* (($checked (if (== $outputs LNil) $body (gslt:reply-guards $context $arguments $inputs $body)))
              ($in (form (LCons (token "in") (gslt:mode-sorts (gslt:select-ports $inputs $types)))))
              ($out (form (LCons (token "out") (gslt:mode-sorts (gslt:select-ports $outputs $types))))))
         (LCons (form (LCons (token "ports") (LCons (token "(0 1)") (LCons $in (LCons $out LNil))))) $checked)))
      ($other (gslt:bad "a firing needs closed input sorts" $name)))))

(= (gslt:rule-output (Firings $scoped) $lang $ports $name $context $premises $head)
   (let* (($fresh (gslt:unused-binder-name "next" (gslt:inference-names $context)))
          ($k (gslt:transform-variable inference right LNil LNil $fresh))
          ($sequence (gslt:firing-body $lang $ports $context LNil $premises LNil LNil)))
     (case (gslt:bad-in ($head $sequence))
       (((some $bad) $bad)
        (none
         (let* (((Sequence $guards $goals) $sequence)
                ($actual (if $scoped
                           (gslt:reply-head $ports $context $head $goals $k)
                           (Conclusion $head $k))))
           (case $actual
             (((Conclusion $pattern $tail)
               (let* (($take (gslt:unary-form "take" (gslt:binary-form "goal" $pattern $k)))
                      ($make (gslt:unary-form "make" (gslt:continue-goals $goals $tail)))
                      ($body (gslt:reverse (LCons $make $guards))))
                 (form (LCons (token "transform") (LCons (token (repr $name))
                   (LCons $take (gslt:firing-ports $ports $context $pattern $body)))))))
              ($error $error)))))))))

(= (gslt:rule-output Inferences $lang $ports $name $context $premises $head)
   (let* (($calls (gslt:read-judgment-premises unique $lang $ports $context LNil $premises))
          ($body (if (== $context LNil) $calls (LCons (form (gslt:rule-parameters $context)) $calls))))
     (form (LCons (token "infer") (LCons (token $name)
       (gslt:append $body (LCons (token "---") (LCons $head LNil))))))))

(= (gslt:write-inference $lang $declared $rule)
   (gslt:write-inference-as Inferences $lang $declared $rule))
(= (gslt:write-inference-as $target $lang $declared (dinference $name $context $premises $conclusion))
   (let* (($formals (gslt:inference-names $context))
          ($undeclared (gslt:undeclared (gslt:inference-context-sorts $context) (gslt:language-types $lang))))
     (if (not (== (gslt:dedup $formals) $formals)) (gslt:bad "an inference declares a name twice" $name)
       (case $undeclared
         ((LNil
           (case (gslt:check-absences $declared $name $formals $premises $conclusion)
             (((some $bad) $bad)
              (none
               (let $head (gslt:write-judgment-call $lang $declared $context LNil False $conclusion)
                 (gslt:rule-output $target $lang $declared $name $context $premises $head))))))
          ((LCons $sort $_) (gslt:bad "an inference has a name of an undeclared sort" ($name $sort))))))))
(= (gslt:write-inferences $lang $declared $rules)
   (gslt:write-inferences-as Inferences $lang $declared $rules))
(= (gslt:write-inferences-as $target $lang $declared LNil) LNil)
(= (gslt:write-inferences-as $target $lang $declared (LCons $r $rest))
   (LCons (gslt:write-inference-as $target $lang $declared $r)
          (gslt:write-inferences-as $target $lang $declared $rest)))

; An unnamed clause carries its complete source text as its label.
; Promoted equations keep a quoted label even for a single word.
(= (gslt:render-inference-names $render LNil) LNil)
(= (gslt:render-inference-names $render (LCons $item $rest))
   (let $form (case $item
          (((form (LCons (token "infer") (LCons (token $label) $tail)))
            (form (LCons (token "infer") (LCons (token ($render $label)) $tail))))
           ($other $other)))
     (LCons $form (gslt:render-inference-names $render $rest))))

(= (gslt:mode-ports LNil) LNil)
(= (gslt:mode-ports (LCons $i $rest))
   (LCons (token (format-args "$p{}" ($i))) (gslt:mode-ports $rest)))
(= (gslt:mode-positions LNil) LNil)
(= (gslt:mode-positions (LCons $i $rest))
   (LCons (token (format-args "{}" ($i))) (gslt:mode-positions $rest)))
(= (gslt:mode-sorts LNil) LNil)
(= (gslt:mode-sorts (LCons $type $rest))
   (LCons (gslt:type-tree LNil $type) (gslt:mode-sorts $rest)))
(= (gslt:port-base-sorts LNil) LNil)
(= (gslt:port-base-sorts (LCons $type $rest))
   (gslt:append (gslt:base-sorts $type) (gslt:port-base-sorts $rest)))
(= (gslt:mode-observation $name $inputs $outputs $op)
   (case $op
     ((ordinary LNil)
      ((First $allowances) (LCons (form (LCons (token "first") (gslt:write-allowances $allowances))) LNil))
      ($_ (if (and (and (== (gslt:length $inputs) 1) (== (gslt:length $outputs) 1))
                   (or (or (== $op "~>") (== $op "~>*")) (== $inputs $outputs)))
              (LCons (form (LCons (token "observe") (LCons (token $op) LNil))) LNil)
              (LCons (gslt:bad "a computed judgment needs one input and output at the observation's sorts" $name) LNil))))))
; The mode and each instance of a judgment use the same domain types.
; Resolve its earlier fields before rendering nested Pi and Arrow domains.
(= (gslt:judgment-domain $domain $written $scope)
   (let $body (gslt:instantiate-data $written (gslt:sort-indices $written 0) $domain)
     (gslt:transform-type-in $scope (gslt:indexed-type $body))))

(= (gslt:judgment-mode $name (PortTelescope LNil $types) $inputs $outputs $observation $projected)
       (let* (($ports (if $projected gslt:mode-positions gslt:mode-ports))
              ($in (form (LCons (token "in") ($ports $inputs))))
              ($out (form (LCons (token "out") ($ports $outputs))))
              ($input-types (gslt:select-ports $inputs $types))
              ($output-types (gslt:select-ports $outputs $types))
              ($sorts (form (LCons (token "sorts") (gslt:mode-sorts (gslt:append $input-types $output-types)))))
              ($observe (gslt:mode-observation $name $input-types $output-types $observation)))
         (form (LCons (token "mode") (LCons (token $name) (LCons $in (LCons $out (LCons $sorts $observe))))))))
; A computed scheme takes its sort arguments before the observed term.
; Compare the two domains in the same telescope, before instantiation.
(= (gslt:judgment-mode $name (PortTelescope (LCons $field $fields) $types) $inputs $outputs $observation $projected)
   (let* (($in (form (LCons (token "in") (gslt:mode-positions $inputs))))
          ($out (form (LCons (token "out") (gslt:mode-positions $outputs))))
          ($type (gslt:declaration-telescope gslt:judgment-domain (LCons $field $fields) $types $name LNil LNil))
          ($observe (if (== $observation ordinary) LNil
                        (gslt:mode-observation $name (gslt:take 1 (gslt:reverse (gslt:select-ports $inputs $types)))
                          (gslt:select-ports $outputs $types) $observation))))
     (form (LCons (token "mode") (LCons (token $name) (LCons $in (LCons $out
       (LCons (form (LCons (token "telescope") (LCons (token $type) LNil))) $observe))))))))
(= (gslt:write-judgment-modes $lang $projected LNil) LNil)
(= (gslt:write-judgment-modes $lang $projected (LCons (JudgmentPorts $name $telescope $inputs $outputs $observation) $rest))
   (if (gslt:all-member (gslt:port-base-sorts (gslt:port-types $telescope)) (gslt:language-types $lang))
       (LCons (gslt:judgment-mode $name $telescope $inputs $outputs $observation $projected)
         (gslt:write-judgment-modes $lang $projected $rest))
       (LCons (gslt:bad "a judgment uses an undeclared sort" $name) LNil)))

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
(= (gslt:write-judgment-families LNil) LNil)
(= (gslt:write-judgment-families (LCons $head $rest))
   (LCons (form (LCons (token "family") (LCons (token $head) (LCons (token $head) LNil))))
          (gslt:write-judgment-families $rest)))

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
       (((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
        (none (case (gslt:read-formation-equations $lang $formations)
          (((ConversionLaws $reading $equations)
            (let* (($marked (gslt:formed-equation-items (gslt:declarations-of-kind equation $items) $equations))
                   ($select (and (not (and (== $rules LNil) (== $marked LNil)))
                                 (gslt:has-collection-operation (gslt:language-terms $lang))))
                   ($ordinary (if $select (gslt:inference-readings $lang $ports $rules) $rules))
                   ($laws (if $select (gslt:inference-readings $lang $ports $marked) $marked)))
              (case (gslt:bad-in ($ordinary $laws))
                ((none (JudgmentClauses $reading $formations $ordinary $laws))
                 ((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))))))
           ($refused $refused))))))))

; A lexical declaration denotes whole words. Use the same LBNF grammar
; and token compiler as the source reader, including language subtraction.
(= (gslt:regex-text LNil) "")
(= (gslt:regex-text (LCons $piece $rest))
   (gslt:format "{} {}" $piece (gslt:regex-text $rest)))

(= (gslt:token-rule $name LNil) none)
(= (gslt:token-rule $name (LCons $row $rest))
   (let $tail (gslt:token-rule $name $rest)
     (case $row
       (((lexToken $name $pattern)
          (if (or (== $tail none) (== $tail (some $pattern))) (some $pattern)
              (gslt:bad "conflicting token declarations" $name)))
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
                      (gslt:bad "token automaton unavailable" ($sort $table)))))
               ($_ ($kind $sort))))
     (let $tail (gslt:write-carriers $rest) (cons-atom $row $tail))))

(= (gslt:object-signature $items)
   (let $rows (gslt:write-carriers (gslt:literal-carriers $items))
     (cons-atom object-signature $rows)))

; ---- circles through not ----
; A question that has to have no answer is decided before the one that asks it, so its judgment may not lead back there.
; A step or an equation asks all that the conditions of the rewrites and equations ask. It is "~>" here.
(= (gslt:asked-by LNil) LNil)
(= (gslt:asked-by (LCons $premise $rest))
   (let $more (gslt:asked-by $rest)
     (case $premise
       ((search-cutoff $more)
        ((judgment $name $arguments) (LCons $name $more))
        ((query $name2 $arguments2) (LCons $name2 $more))
        ((absent $call) (gslt:append (gslt:asked-by (LCons $call LNil)) $more))
        ((opening $hint $type $body) (gslt:append (gslt:asked-by $body) $more))
        ((assuming $fact $body2) (gslt:append (gslt:asked-by $body2) $more))
        ((allof $from $member $body3) (gslt:append (gslt:asked-by (LCons $body3 LNil)) $more))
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

; Emit only the constructor signature, port declarations and executable
; firings. Other observations need the judgment service.
(= (gslt:plain-ports LNil) True)
(= (gslt:plain-ports (LCons (JudgmentPorts $name $types $in $out $mode) $rest))
   (and (== $mode ordinary) (gslt:plain-ports $rest)))

(= (gslt:emit-page Firings $lang $ports $items $families $projected $support
       (JudgmentClauses $reading $formations $ordinary $laws))
   (case $reading
     (((language $name $types $terms LNil LNil)
       (if (and (gslt:plain-ports $ports)
                (== ($formations $laws $families $support) (LNil LNil LNil LNil)))
         (let* (($rules (gslt:declaration-bodies $ordinary))
                ($needed (gslt:dedup (gslt:needed-tests $rules)))
                ($scoped (gslt:member Exit $needed))
                ($tests (gslt:test-rules $needed 0))
                ($returns (if $scoped (gslt:return-rules (gslt:dedup (gslt:returned-sorts $ports)) 0) LNil))
                ($source (gslt:write-inferences-as (Firings $scoped) $reading $ports $rules))
                ($program (gslt:append $source (gslt:append $tests $returns)))
                ($signature (gslt:object-signature $items))
                ($modes (gslt:write-judgment-modes $lang $projected $ports)))
           (case (gslt:bad-in ($program $signature $modes))
             (((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
              (none (case (gslt:transform-language-at $reading LNil LNil)
                (((Compiled 0 $frames $text)
                  (Compiled (gslt:length $program) $frames
                    (gslt:format "{}{}\n{}" $text (repr $signature) (gslt:inference-text $program))))
                 ($refused $refused)))))))
         (gslt:refused "the judgment protocol needs its declared observations" $families)))
      ($other (gslt:refused "the firing target needs rules for rewrites or equations" $other)))))

(= (gslt:emit-page Inferences $lang $ports $items $family-names $projected $support
       (JudgmentClauses $reading $formations $ordinary $marked))
   (let* (($circle (gslt:check-circles $ports $reading (gslt:append $ordinary $marked)))
          ($modes (gslt:write-judgment-modes $lang $projected $ports))
          ($families (gslt:write-judgment-families $family-names))
          ($rules2 (gslt:render-inference-names gslt:inference-word
            (gslt:write-inferences $reading $ports (gslt:declaration-bodies $ordinary))))
          ($laws (gslt:render-inference-names repr
            (gslt:write-inferences $reading $ports (gslt:declaration-bodies $marked))))
          ($signature (gslt:object-signature $items))
          ($program (gslt:append $modes (gslt:append $families (gslt:append $rules2 $laws)))))
     (case (gslt:bad-in ($signature $program $circle))
       (((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
        (none (case (gslt:transform-language-at $reading $formations $support)
          (((Compiled $rewrites $frames $text)
            (Compiled (+ $rewrites (+ (gslt:length $ordinary) (gslt:length $marked)))
              $frames (gslt:format "{}{}\n{}"
   $text (repr $signature) (gslt:inference-text $program))))
           ($refused $refused))))))))

(= (gslt:transform-calculus $target $lang $ports $items $rules $family-names $projected $support)
   (case (gslt:judgment-clauses $lang $ports $items $rules)
     (((JudgmentClauses $reading $formations $ordinary $marked)
        (gslt:emit-page $target $lang $ports $items $family-names $projected $support
          (JudgmentClauses $reading $formations $ordinary $marked)))
      ($refused $refused))))

(= (gslt:transform-theory $lang $value)
   (gslt:transform-theory-observing $lang $value LNil))

(= (gslt:transform-theory-observing $lang $value $observations)
   (gslt:transform-theory-at $lang $value $observations LNil))

(= (gslt:transform-theory-at $lang $value $observations $support)
   (gslt:compile-judgment-theory Inferences $lang $value $observations $support))

(= (gslt:compile-judgment-theory $target $source (gvalue $items $exports $origins $collections $bare) $observations $support)
   (let (JudgmentPresentation $judgments $rules $family-names) (gslt:judgment-presentation $items)
     (let* (($lang (if (== $rules LNil) $source (gslt:prepare-language $source)))
            ($declarations (gslt:declaration-bodies $judgments))
            ($choices (gslt:read-projections $observations (gslt:judgment-names $declarations) LNil)))
       (case (gslt:bad-in $choices)
         (((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
          (none
           (let $readings (gslt:read-judgment-ports $choices $declarations)
             (case (gslt:bad-in $readings)
               (((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
                (none
                 (if (or (== $target ProofFirings)
                         (and (== $target Firings) (not (== $family-names LNil))))
                   (if (== ($choices $support) (LNil LNil))
                     (hyp:validated Firings (gvalue $items $exports $origins $collections $bare)
                       $lang $readings $rules $family-names (if (== $target ProofFirings) proofs declared))
                     (gslt:refused "a scoped checker requires the declared judgment ports" $choices))
                   (gslt:transform-calculus $target $lang $readings $items $rules
                     $family-names (not (== $choices LNil)) $support))))))))))))
