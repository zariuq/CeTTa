; In a space presentation the complete membership judgment and its
; elaborated negative form are read directly from the entry space.
; Do not discard other judgments while selecting this interpretation.
(= (gslt:membership-only $items $world $element $bag LNil) True)
(= (gslt:membership-only $items $world $element $bag (LCons $j $rest))
   (if (or (space-program:membership $items $world $element $bag $j)
           (space-program:negative-membership $items $world $element $bag $j))
       (gslt:membership-only $items $world $element $bag $rest)
       False))

; A whole-bag contraction may discard its tail. It needs the complete
; subject at a focus. Only a reaction that preserves the surrounding
; space can consume its individual members in place.
(= (gslt:framed-reactions $terms $bag $rules)
   (gslt:framed-at $terms $bag (space-program:any-congruence $terms $bag $rules) $rules))
(= (gslt:framed-at $terms $bag $congruent LNil) True)
(= (gslt:framed-at $terms $bag $congruent (LCons $rule $rules))
   (case (space-program:classify-rewrite $terms $bag $rule)
     ((RWOther False)
      ((RWReaction $_ $_1 none) (and $congruent (gslt:framed-at $terms $bag $congruent $rules)))
      ($_ (gslt:framed-at $terms $bag $congruent $rules)))))

; Direct reactions are a specialization. A failed side condition of
; that optimization leaves the entire checked source for the ordinary
; scoped translation, including equations and non-membership guards.
(= (gslt:direct-reactions $lang $items $observations)
   (let (language $name $types $terms $equations $rules) $lang
     (if (or (== $rules LNil) (not (== $observations LNil))) none
         (case (space-program:select-bag $terms)
           (((Ok (SpaceBag $kind $world $element $head $unit))
             (let $names (gslt:judgment-names (gslt:items-of-kind judgment $items))
               (if (and (gslt:membership-only $items $world $element $head $names)
                        (gslt:framed-reactions $terms (SpaceBag $kind $world $element $head $unit) $rules))
                   (case (gslt:document-language by-kind $lang)
                     (((gslt:language $checked) (space-program:compile-declared reflective $checked $items))
                      ($ambiguous none)))
                   none)))
            ($unframed none))))))
(= (gslt:compile-steps $lang (gvalue $items $exports $origins $collections $bare) $observations)
   (case (gslt:direct-reactions $lang $items $observations)
     (((SpaceCompiled $shape $lines $text) (Compiled (gslt:length $lines) 0 $text))
      ($general (gslt:compile-declarations $lang (gvalue $items $exports $origins $collections $bare) $observations)))))

(= (gslt:local-prefix $name $used)
   (if (gslt:rule-prefix-used $name $used)
       (gslt:local-prefix (str:concat $name "_") $used) $name))
(= (gslt:localize (OpeningName $x $y) (token $name)) (token (if (== $x $name) $y $name)))
(= (gslt:localize $opening (form $children)) (form (gslt:local-fields $opening $children)))
(= (gslt:local-fields $opening LNil) LNil)
(= (gslt:local-fields $opening (LCons $x $xs))
   (LCons (gslt:localize $opening $x) (gslt:local-fields $opening $xs)))

; A local name in a premise is a bound parameter. Carry the surrounding
; variables as one environment so the same clause works at every depth.
; A theory with no openings has no environment to carry.
(= (gslt:opens-in LNil) False)
(= (gslt:opens-in (LCons (GoalClause $name $formals $head $calls) $rest))
   (if (gslt:opens-here $calls) True (gslt:opens-in $rest)))
(= (gslt:opens-here LNil) False)
(= (gslt:opens-here (LCons $p $ps))
   (case $p
     (((form (LCons (token "fresh") $_)) True)
      ((form (LCons (token "prove") $_)) True)
      ((form (LCons (token "inhabited") $_)) True)
      ($_ (gslt:opens-here $ps)))))
(= (gslt:input-arities LNil) LNil)
(= (gslt:input-arities (LCons (JudgmentPorts $j $_ $inputs $_2 $_3) $rest))
   (let (form (LCons (token $name) LNil)) (gslt:premise-call (form (LCons (token $j) LNil)))
     (LCons ($name (gslt:length $inputs)) (gslt:input-arities $rest))))

(= (gslt:scope-steps none $items $checked) "")
(= (gslt:scope-steps (some $_) $items $checked)
   (let* (($used (gslt:transform-rule-names $items))
          ($enter (if $checked ""
                    (gslt:format "(transform {} (take (goal $p $k)) (make (under (e. $p) $k)))\n"
                          (gslt:written (gslt:unused-binder-name "Enter" $used))))))
     (gslt:format "{}(transform {} (take (return-values $a $b $k)) (tell (= $a $b)) (make (* $k)))\n"
       $enter (gslt:written (gslt:unused-binder-name "Return" $used)))))

; A frame takes a projection and a value for a closed frame. A live
; frame applies the projection to its components. A closed frame always
; takes the second argument. Projecting its parent therefore leaves it
; closed at any depth, and projecting a bound variable gives (bound).
(= (frame:closed) (token "(select. (otherwise. otherwise))"))
(= (frame:projection $t $names $x)
   (gslt:ternary-form "@apply" (token $t) (gslt:close-names $names (token $x))
     (if (== $x (gslt:last-or $names none)) (frame:closed) (token "(bound)"))))
(= (gslt:projections $t $names LNil) LNil)
(= (gslt:projections $t $names (LCons $x $xs))
   (LCons (frame:projection $t $names $x) (gslt:projections $t $names $xs)))
(= (gslt:under (LCons $e LNil) $term) (gslt:binder-form $e $term))
(= (gslt:under (LCons $x (LCons $y $ys)) $term)
   (let $names (LCons $x (LCons $y $ys))
     (gslt:binder-form "env"
       (form (LCons (token "@apply") (LCons (gslt:close-names $names $term)
          (gslt:projections "env" $names (gslt:reverse $names))))))))
(= (gslt:package (LCons $e LNil)) (token $e))
(= (gslt:package (LCons $x (LCons $y $ys)))
   (let* (($names (LCons $x (LCons $y $ys)))
          ($pick (gslt:unused-binder-name "pick" $names))
          ($other (gslt:unused-binder-name "otherwise" $names)))
     (gslt:binder-form $pick (gslt:binder-form $other
       (form (LCons (token "@apply") (LCons (token $pick) (gslt:tokens (gslt:reverse $names)))))))))
(= (frame:parent $name)
   (gslt:transform-text (frame:projection $name (LCons "v" (LCons "e" LNil)) "e")))
(= (frame:variable $name)
   (gslt:transform-text (frame:projection $name (LCons "v" (LCons "e" LNil)) "v")))
(= (frame:pair $e $x)
   (gslt:transform-text (gslt:package (LCons $x (LCons $e LNil)))))

; Constrain outputs on return. Unifying a requested answer before its
; premises run would ask the matcher to invert an arbitrary application.
(= (gslt:reply-fields $stem $env LNil) LNil)
(= (gslt:reply-fields $stem $env (LCons $_ $xs))
   (LCons (gslt:binary-form "@apply" (token (gslt:format "${}{}" $stem (gslt:length $xs))) $env)
          (gslt:reply-fields $stem $env $xs)))
(= (gslt:compare-fields $names $want $got $tail)
   (if (== $want LNil) $tail
       (LCons (Return (gslt:close-names $names (form (LCons (token "values") $want)))
                      (gslt:close-names $names (form (LCons (token "values") $got)))) $tail)))
; A fresh output is itself a return slot. Sharing it removes one
; equality step and its extra continuation. Keep the explicit comparison
; if the request, an earlier premise or a sibling has constrained it,
; or if the call crosses a binder or a search boundary.
(= (reply:independent $pending $used LNil) True)
(= (reply:independent $pending $used (LCons $out $more))
   (case $out
     (((token $x)
       (if (and (gslt:member $x $pending) (not (gslt:member $x $used)))
           (reply:independent $pending (LCons $x $used) $more) False))
      ($complex False))))
(= (gslt:scope-site $arities $e $names $stem $pending $receive (form (LCons (token $j) $args)) $tail)
   (let* (((LCons $n LNil) (gslt:str-map-get $arities $j))
          (($inputs $outputs) (gslt:cut $n $args))
          ($simple (and (== $receive direct) (== $names (LCons $e LNil))))
          ($share (if $simple (reply:independent $pending (gslt:step-tokens (form $inputs) LNil) $outputs) False)))
     (if $share
         (let $call (gslt:step-call (form (LCons (token $j) (gslt:focus-fields $e $args))))
           (Body (Under (gslt:under $names $call)) $tail))
         (gslt:receive-at $e $names $stem $pending (not (== $receive False)) $j $inputs $outputs $tail))))
(= (gslt:receive-at $e $names $stem $pending $receive $j $inputs $outputs $tail)
   (let* (((Held $given $held $received) (hyp:inputs $pending $e $names $stem (gslt:focus-fields $e $inputs)))
          ($binder (if (== $names (LCons $e LNil)) $e "env"))
          ($slots (gslt:reply-fields $stem (token $binder) $outputs))
          ($call (gslt:step-call (form (LCons (token $j) (gslt:append $given $slots)))))
          ($body (if (and $receive (reply:any $outputs))
                   (let* (($incoming (gslt:binder-form $binder (form (LCons (token "values") $slots))))
                          ($value (form (LCons (token "values") $outputs))))
                     (gslt:compare-fields $names $held $received
                       (LCons (Receive $e $stem $names $value $incoming) $tail)))
                   (if (and (== $outputs LNil) (== $held LNil)) $tail
                     (gslt:compare-fields $names (gslt:append $held (gslt:focus-fields $e $outputs))
                       (gslt:append $received (gslt:reply-fields $stem (gslt:package $names) $outputs)) $tail)))))
     (Body (Under (gslt:under $names $call)) $body)))

(= (gslt:scope-premises $first $normalize $arities $layer $e $names $stem $pending LNil $k) $k)
(= (gslt:scope-premises $first (Resolution $normalize $mode $joining $locals) $arities $layer $e $names $stem $pending (LCons $p $ps) $k)
   (let* (($suffix (gslt:format "{}{}_" $stem (gslt:length $ps)))
          ($later (if (== $pending LNil) LNil (gslt:filter-out $pending (gslt:step-tokens $p LNil))))
          ($tail (gslt:scope-premises $first (Resolution $normalize $mode $joining $locals) $arities $layer $e $names $stem $later $ps $k)))
     (case $p
       (((form (LCons (token "fresh") (LCons (form (LCons (token $x) $_)) $inside)))
         (let $v (gslt:format "{}{}" $e (gslt:length $names))
           (gslt:scope-premises $first (Resolution $normalize $mode $joining $locals) $arities $layer $e (LCons $v $names) $suffix $pending
             (gslt:local-fields (OpeningName $x $v) $inside) $tail)))
        ((form (LCons (token "inhabited") (LCons $sort $result)))
         (LCons (ChooseValue $e $suffix $names $sort $result) $tail))
        ((form (LCons (token "check") (LCons (form (LCons (token "apart") (LCons $a (LCons $b LNil)))) LNil)))
         (let* (($lhs (gslt:close-names $names (gslt:focus-term $e $a)))
                ($rhs (gslt:close-names $names (gslt:focus-term $e $b))))
           (LCons (gslt:unary-form "check" (gslt:binary-form "apart" $lhs $rhs)) $tail)))
        ((form (LCons (token "prove") (LCons $test (LCons $stack LNil))))
         (let (LCons (LocalContext $prefix $live) LNil) $locals
           (LCons (StepTest (Focused (some $arities) (Requests $mode (Calls $first)) LNil $e $suffix
                             (Facts $prefix $live $stack)) $suffix $names $test) $tail)))
        ((form (LCons (token "prove") (LCons $test LNil)))
         (LCons (StepTest (Focused (some $arities) (Requests $mode (Calls $first)) LNil $e $suffix none) $suffix $names $test) $tail))
        ((form (LCons (token "prove") (LCons $sort (LCons $a (LCons (token $op) (LCons $b $facts))))))
         (case $op
           (("~>" (LCons (FocusCall (obligation:operation $mode $op) $facts $e $suffix $names $sort $a $b) $tail))
            ("~>*" (LCons (FocusCall (obligation:operation $mode $op) $facts $e $suffix $names $sort $a $b) $tail))
            ("=" (let* (($l (gslt:close-names $names (gslt:focus-term $e $a)))
                        ($r (gslt:close-names $names (gslt:focus-term $e $b))))
                   (let $compare (if $joining
                        (JoinAt (gslt:under $names (gslt:focus-term $e $sort))
                                (gslt:under $names (gslt:focus-term $e $a))
                                (gslt:under $names (gslt:focus-term $e $b)))
                        (if $normalize (FocusCall $op $facts $e $suffix $names $sort $a $b)
                            (if (reply:splices $b)
                                (Receive $e $suffix $names $b (gslt:under $names (gslt:focus-term $e $a)))
                                (Return $l $r))))
                     (LCons $compare $tail))))
            ($_ (gslt:bad "a proof premise needs its path observation" $op)))))
        ((form (LCons (token "once") (LCons $asked LNil)))
         (let (Watched $question $reader) (watch:question $arities $e $names none $asked)
           (LCons (OneAnswer $question $reader) $tail)))
        ((form (LCons (token "collect") (LCons $type (LCons (token $bag) (LCons (token $each) (LCons $asked LNil))))))
         (let (Watched $question $reader) (watch:question $arities $e $names (some $each) $asked)
           (LCons (EveryAnswer $question $reader (gslt:binder-form $e (gslt:focus-term $e $type)) $e $bag) $tail)))
        ((form (LCons (token "absent") (LCons (form (LCons (token $j) $args)) LNil)))
         (let (LCons $n LNil) (gslt:str-map-get $arities $j)
           (if (== (gslt:length $args) $n)
               (LCons (NoAnswer (gslt:under $names (gslt:step-call
                 (form (LCons (token $j) (gslt:focus-fields $e $args)))))) $tail)
               (gslt:bad "a negative call needs the declared input positions" $j))))
        ((form (LCons (token $j) $args))
         (if (gslt:member $j (gslt:tuple-list ("absent" "prove" "with" "each" "reset" "read")))
             (gslt:bad "a goal needs a scoped premise" $j)
             (let (Body (Under $call) $next) (gslt:scope-site $arities $e $names $suffix $pending (if (== $layer none) direct True) $p $tail)
               (LCons (if (gslt:first-at $first $j) (FirstCall $call) (Under $call)) $next))))))))
; `not`, `once` and `collect` watch the same kind of search and differ in
; what they do with an answer and with the end. `not` is `collect` with a
; test for the empty bag. It stops at the first answer, since that settles
; the test. So these three are all: another observer would be one of them.
;
; `once` and `collect` ask the judgment with its inputs. An answer is
; compared with the outputs that the premise writes, under the names around
; it, and one that does not fit is a failure within the search. The element
; of a bag is new for every answer.
(= (watch:question $arities $e $names $each (form (LCons (token $j) $args)))
   (let* (((LCons $n LNil) (gslt:str-map-get $arities $j))
          (($inputs $outputs) (gslt:cut $n $args))
          ($question (gslt:under $names (gslt:step-call (form (LCons (token $j) (gslt:focus-fields $e $inputs))))))
          ($written (form (LCons (token "values") (gslt:focus-fields $e $outputs))))
          ($used (gslt:step-tokens $written LNil))
          ($got (gslt:unused-binder-name "got" $used))
          ($then (gslt:unused-binder-name "then" $used))
          ($answer (gslt:binary-form "@apply" (token $got) (gslt:package $names)))
          ($reader (gslt:binder-form $got (gslt:binder-form $then
             (gslt:ternary-form "return-values" (gslt:close-names $names $written)
               (gslt:close-names $names $answer) (token $then))))))
     (case $each
       ((none (Watched $question $reader))
        ((some $x)
         ; The element has no value when the question is asked.
         (if (gslt:member $x (gslt:step-tokens (form $inputs) LNil))
             (Watched (gslt:bad "what collect gathers has to be an output of its judgment" $j) $reader)
             (let $new (gslt:unused-binder-name "new" $used)
               (Watched $question (gslt:binder-form $new (gslt:localize (OpeningName $x $new) $reader))))))))))
; A collection carries its type, which the declaration of the bag's formal has.
(= (watch:typed $context LNil) LNil)
(= (watch:typed $context (LCons $call $rest))
   (LCons (case $call
            (((form (LCons (token "collect") (LCons (token $bag) $asked)))
              (let (some $type) (gslt:lookup-type $context (str:char-slice $bag 1 (str:char-length $bag)))
                (form (LCons (token "collect") (LCons (gslt:type-tree LNil $type) (LCons (token $bag) $asked))))))
             ((form (LCons (token $word) $inside))
              (if (gslt:member $word (gslt:tuple-list ("fresh" "with")))
                  (form (LCons (token $word) (watch:typed $context $inside))) $call))
             ($_ $call)))
         (watch:typed $context $rest)))
(= (watch:goals LNil LNil) LNil)
(= (watch:goals (LCons (dinference $name $context $_ps $_head) $rules) (LCons (GoalClause $name $formals $goal $calls) $goals))
   (LCons (GoalClause $name $formals $goal (watch:typed $context $calls)) (watch:goals $rules $goals)))
; The judgments that premises watch, (One J) for `once` and (Every J) for `collect`.
(= (watch:premises LNil) LNil)
(= (watch:premises (LCons $premise $rest))
   (let $more (watch:premises $rest)
     (case $premise
       (((onceof (judgment $j $_args)) (LCons (One $j) $more))
        ((collecting $_bag $_each (judgment $j2 $_args2)) (LCons (Every $j2) $more))
        ((opening $_hint $_type $inside) (gslt:append (watch:premises $inside) $more))
        ((assuming $_fact $under) (gslt:append (watch:premises $under) $more))
        ($_ $more)))))
(= (watch:roots LNil) LNil)
(= (watch:roots (LCons (dinference $_ $_1 $ps $_2) $rest))
   (gslt:append (watch:premises $ps) (watch:roots $rest)))
(= (watch:names LNil) LNil)
(= (watch:names (LCons $root $rest))
   (LCons (case $root (((One $j) $j) ((Every $j2) $j2) ($j3 $j3))) (watch:names $rest)))

; An observer waits until its question is closed, as `not` does. The one
; of a bag also waits for the pattern of its element, since every answer
; is compared with it anew. The caller's own unknowns stay in the cell.
; `once` hands an answer over and forgets the rest of the search. The bag
; lives in the observer, outside of the branches, and an answer in it is
; followed by a failure, so that the search goes on.
(= (watch:one)
   (gslt:tuple-list (
     ("first" "(take (run $c (one-answer $q $read $k))) (make (first-waits $q $read $c $k) (await (w. (reader. (context. (next. (clauses (take (first-waits w reader context next)) (check (= w $q)) (make (restart (one $q reader context next) end nil)))))))))")
     ("first-found" "(take (run (scan (one $q $read $c $k) $p end $s) (found-values $got))) (make (run (scan (one $q $read $c $k) $p end $s) (@apply $read $got (@ (fits)))))")
     ("first-fits" "(take (run (scan (one $q $read $c $k) $p end $s) (fits))) (make (run $c (* $k)))")
     ("first-none" "(take (failed (scan (one $q $read $c $k) $p end nil))) (make (failed $c))")
   )))
(= (watch:every)
   (gslt:tuple-list (
     ("every" "(take (run $c (every-answer $q $read $type $k))) (make (every-waits $q $read $type $c $k) (await (w. (reader. (type. (context. (next. (clauses (take (every-waits w reader type context next)) (check (= w $q) (= reader $read)) (make (restart (every $q $read type (e. ((@apply type e))) context next) end nil))))))))))")
     ("every-found" "(take (run (scan (every $q $read $type $bag $c $k) $p end $s) (found-values $got))) (make (run (scan (every $q $read $type $bag $c $k) $p end $s) (@apply $read $new $got (@ (fits $new)))))")
     ("every-fits" "(take (run (scan (every $q $read $type $bag $c $k) $p end $s) (fits $x))) (make (failed (scan (every $q $read $type (e. ((@apply $type e) (@apply $x e) (@rest (@apply $bag e)))) $c $k) $p end $s)))")
     ("every-end" "(take (failed (scan (every $q $read $type $bag $c $k) $p end nil))) (make (run $c (@apply $k $bag)))")
   )))
(= (watch:steps LNil $ones $bags) (gslt:append (if $ones (watch:one) LNil) (if $bags (watch:every) LNil)))
(= (watch:steps (LCons $root $rest) $ones $bags)
   (case $root
     (((One $_j) (watch:steps $rest True $bags))
      ((Every $_j2) (watch:steps $rest $ones True))
      ($_ (watch:steps $rest $ones $bags)))))
; The question is asked with a new slot for every output.
(= (watch:reading $prefix $kind $j $observer $all $outputs)
   (token (gslt:format "(transform {} (take (restart {} $rp $s)) (make (run (scan {} (z. z) $rp $s) (under {} (@ (found-values (e. (values{}))))))))"
     (gslt:written (gslt:format "{}{}.{}" $prefix $kind $j)) $observer $observer $all $outputs)))
(= (watch:readings $prefix $j $roots $inputs $all $outputs $tail)
   (let $bags (if (gslt:member (Every $j) $roots)
                  (LCons (watch:reading $prefix "every" $j (gslt:format "(every {} $read $type $bag $c $k)" $inputs) $all $outputs) $tail) $tail)
     (if (gslt:member (One $j) $roots)
         (LCons (watch:reading $prefix "first" $j (gslt:format "(one {} $read $c $k)" $inputs) $all $outputs) $bags) $bags)))

; A computed input such as C[l] tests the substitution found by
; the other fields. Matching it as part of the head would ask the
; pattern solver to invert an arbitrary application. Bind that field
; under the same scope, then compare before the first premise.
(= (gslt:input-patterns $stem LNil) (Inputs LNil LNil LNil))
(= (gslt:input-patterns $stem (LCons $field $more))
   (let (Inputs $patterns $got $want) (gslt:input-patterns $stem $more)
     (case $field
       (((form (LCons (token "@apply") (LCons (token $f) (LCons $_ $_1))))
         (let $slot (token (gslt:format "${}input_{}" $stem (gslt:length $more)))
           (Inputs (LCons $slot $patterns) (LCons $slot $got) (LCons $field $want))))
        ($_2 (Inputs (LCons $field $patterns) $got $want))))))

(= (gslt:goal-inputs $arities $stem (form (LCons (token $j) $args)))
   (let* (((LCons $n LNil) (gslt:str-map-get $arities $j))
          (($inputs $outputs) (gslt:cut $n $args))
          ((Inputs $patterns $got $want) (gslt:input-patterns $stem $inputs))
          ($head (form (LCons (token $j) (gslt:append $patterns $outputs)))))
     (MatchInputs $head $got $want)))

(= (gslt:compare-inputs $e LNil LNil $next) $next)
(= (gslt:compare-inputs $e (LCons $g $got) (LCons $w $want) $next)
   (let* (($left (form (LCons (token "values") (gslt:focus-fields $e (LCons $g $got)))))
          ($right (form (LCons (token "values") (gslt:focus-fields $e (LCons $w $want))))))
     (LCons (Return (gslt:binder-form $e $left) (gslt:binder-form $e $right)) $next)))

; A computed field such as f[x] may depend on a witness x. Resolve
; that domain before comparing the field with the supplied input.
(= (gslt:needs-choice LNil) False)
(= (gslt:needs-choice (LCons $call $calls))
   (case $call (((form (LCons (token "inhabited") $_)) True)
                ($other (gslt:needs-choice $calls)))))
(= (gslt:close-goal $first $normalize $arities $layer $formals $head $calls)
   (let* (($tokens (gslt:step-tokens $head (gslt:step-tokens (form $calls) LNil)))
          ($e (gslt:local-prefix "scope" $tokens))
          ($stem (gslt:local-prefix "value_" $formals))
          ($names (LCons $e LNil))
          ((MatchInputs $match $got $want) (gslt:goal-inputs $arities $stem $head))
          ((Body $pattern $reply) (gslt:scope-site $arities $e $names (str:concat $stem "result_") LNil False $match LNil))
          ($pending (if (or (gslt:opens-here $calls) (and (== $layer none) (not (== $calls LNil))))
                      (let (Under $input) $pattern
                        (gslt:filter-out (hyp:variables $formals) (gslt:step-tokens $input (gslt:step-tokens (form $want) LNil)))) LNil))
          ($later (if (== $want LNil) False (gslt:needs-choice $calls)))
          ($end (if $later (gslt:compare-inputs $e $got $want $reply) $reply))
          ($next (gslt:scope-premises $first $normalize $arities $layer $e $names $stem $pending $calls $end)))
     (Body $pattern (if $later $next (gslt:compare-inputs $e $got $want $next)))))

(= (gslt:emit-goals $first $normalize $layer $scope $entries)
   (case ($first $layer $scope)
     (((none (Search $prefix $roots $live $flow $indices) (some $arities))
       (let* (((Alternatives $ids $ways $recur $tests) (branch:prepare $normalize $arities $layer $live $entries))
              ($arms (branch:emit $layer (gslt:str-map-build $ids) $ways))
              ($steps (if $tests (branch:tests $prefix $arms) $arms)))
         (if $recur (branch:progress $prefix $tests $steps) $steps)))
      (($_first (Search $_id LNil $_live plain none) (some $_ports))
       (gslt:direct-goals $first $normalize $layer plain $entries))
      ($_ (gslt:direct-goals $first $normalize $layer $scope $entries)))))
(= (gslt:direct-goals $first $normalize $layer $scope LNil) LNil)
(= (gslt:direct-goals $first $normalize $layer $scope (LCons (GoalClause $name $formals $head $calls) $rest))
   (let (Body $pattern $ps) (case $scope
           ((none (Body $head $calls))
            (plain (Body (Under (branch:plain-request $head)) (branch:plain-body $calls)))
            ((some $arities) (gslt:close-goal $first $normalize $arities $layer $formals $head $calls))))
     (let (form (LCons (token $key) $_)) $head
       (gslt:goal-transform $layer $key $name $formals $pattern $ps False (gslt:direct-goals $first $normalize $layer $scope $rest)))))

; A negative call observes a whole search. Give each clause a distinct
; address, and carry the observer along the very same step as a caller.
; The unbound address of an ordinary call admits all applicable clauses.
; An observer fixes one address. Its complementary step has to establish
; that this particular request cannot match that clause.
; Only a direct observation needs an entry. Only its transitive callees
; can be visited with a fixed address. Positive callers still share the
; same clause, with a free address.
(= (gslt:negative-roots LNil) LNil)
(= (gslt:negative-roots (LCons (dinference $_ $_1 $ps $_2) $rest))
   (gslt:append (gslt:asked-by (condition:absences $ps)) (gslt:negative-roots $rest)))
(= (gslt:observed-keys LNil) LNil)
(= (gslt:observed-keys (LCons $j $rest))
   (let (form (LCons (token $key) LNil)) (gslt:premise-call (form (LCons (token $j) LNil)))
     (LCons ($key True) (gslt:observed-keys $rest))))
(= (gslt:first-names LNil) LNil)
(= (gslt:first-names (LCons (JudgmentPorts $j $_ $_1 $_2 $mode) $rest))
   (let $tail (gslt:first-names $rest)
     (case $mode (((First $limits) (LCons $j $tail)) ($other $tail)))))
(= (gslt:first-at none $j) False)
(= (gslt:first-at (some $map) $j) (not (== (gslt:str-map-get $map $j) LNil)))

(= (gslt:search-layer $items $ordinary $chosen $first $ports $rules $equations $carrier $goals)
   (let $asked (gslt:append (gslt:negative-roots $ordinary) (gslt:dedup (watch:roots $ordinary)))
     (case (gslt:append $chosen (watch:names $asked))
       ((LNil none)
        ($roots (let* (($edges (gslt:str-map-build (gslt:asked-edges (gslt:append $ordinary (gslt:append $rules $equations)) (gslt:computed-edges $ports))))
                       ($seen (gslt:leads-to $edges $roots LNil))
                       ($live (gslt:str-map-build (gslt:observed-keys $seen)))
                       ; A collection can change arity and expose a
                       ; member as the entire term at a singleton.
                       ($flow (if (or $carrier (not (== ($rules $equations (gslt:computed-edges $ports)) (LNil LNil LNil))))
                                  open (branch:mode $first $ports $ordinary $items $goals))))
                  (Search (gslt:local-prefix "search." (gslt:transform-rule-names $items))
                          $asked $live $flow (branch:indices $flow $ports $live $goals))))))))
(= (gslt:goal-labels LNil) LNil)
(= (gslt:goal-labels (LCons (GoalClause $name $formals (form (LCons (token $j) $args)) $ps) $rest))
   (LCons ($j $name) (gslt:goal-labels $rest)))
(= (gslt:alternatives LNil) "stop")
(= (gslt:alternatives (LCons $name $more))
   (gslt:format "(alt {} {})" (repr $name) (gslt:alternatives $more)))
(= (gslt:generic-arguments $i LNil) "")
(= (gslt:generic-arguments $i (LCons $_ $rest))
   (gslt:format " (@apply $arg{} e){}" $i (gslt:generic-arguments (+ $i 1) $rest)))
(= (gslt:plain-arguments $i LNil) "")
(= (gslt:plain-arguments $i (LCons $_ $rest))
   (gslt:format " $arg{}{}" $i (gslt:plain-arguments (+ $i 1) $rest)))
(= (gslt:offer $timed $name $all $ways $guard)
   (if $timed (allowance:offer $name $all $ways $guard)
       (gslt:format "(transform {} (take (run (scan $r $p end $s) (under {} $k))){} (make (pick {} $r $p $s (under {} $k))))"
          $name $all $guard $ways $all)))
(= (gslt:choose-ways $timed $mode $labels)
   (if $timed (allowance:ways $mode $labels) (gslt:alternatives $labels)))

; A typed session's registry is frozen throughout one observation.
; Select the correct frontier when entering the call. A family without
; any entries has no extra alternative to replay on a failed premise.
(= (gslt:offers $timed $name $all $mode $ways LNil $tail)
   (LCons (token (gslt:offer $timed $name $all $ways "")) $tail))
(= (gslt:offers $timed $name $all $mode $ways (OneRegistry $extra $entries $labels) $tail)
   (case $entries
     ((LNil (gslt:offers $timed $name $all $mode $ways LNil $tail))
      ((LCons (Registration $j $label) LNil)
       (let* (($record (gslt:format "(registry {} $lines)" (repr $j)))
              ($without (gslt:offer $timed $name $all $ways (gslt:format " (absent {})" $record)))
              ($rows (gslt:append $labels (LCons (if $timed ($label $label) $label) LNil)))
              ($more (gslt:choose-ways $timed $mode $rows))
              ($with (gslt:offer $timed $extra $all $more (gslt:format " (read {})" $record))))
         (LCons (token $without) (LCons (token $with) $tail)))))))

(= (gslt:branch-sites $checked $search $first $labels LNil) LNil)
(= (gslt:branch-sites $checked (Search $prefix $roots $live $flow $indices) $first $labels (LCons (JudgmentPorts $j $_ $in $out $mode) $rest))
   (let* (((form (LCons (token $key) LNil)) (gslt:premise-call (form (LCons (token $j) LNil))))
          ((form (LCons (token $op) LNil)) (gslt:step-call (form (LCons (token $key) LNil))))
          ($fields (if (== $flow plain) gslt:plain-arguments gslt:generic-arguments))
          ($args ($fields 0 $in))
          ($outputs ($fields (gslt:length $in) $out))
          ($inputs (gslt:format "(e. ({}{}))" $op $args))
          ($all (gslt:format "(e. ({}{}{}))" $op $args $outputs))
          ($timed (case $labels (((Timed $_map) True) ((Registered $bit $_idx $_reg) $bit) ($_base False))))
          ((Options $ways $lookup) (case $labels
            (((Timed $map) (Options (allowance:ways $mode (gslt:str-map-get $map $key)) LNil))
             ((Registered $paid $index $_registry)
              (Options (gslt:choose-ways $paid $mode (gslt:str-map-get $index $key)) LNil))
             ((Choices $base)
              (if (== (gslt:str-map-get $live $key) LNil) (Options "stop" LNil)
                  (branch:options (gslt:format "{}index.{}" $prefix $j) (branch:index $indices $key)
                                  (gslt:str-map-get $base $key)))))))
          ($ask-name (gslt:written (gslt:format "{}ask.{}" $prefix $j)))
          ($offer-name (gslt:written (gslt:format "{}offer.{}" $prefix $j)))
          ($ask (if $timed (allowance:ask $ask-name $inputs $all)
                   (gslt:format "(transform {} (take (restart (root {} $c $k) $rp $s)) (make (run (scan (root {} $c $k) (z. z) $rp $s) (under {} (@ (found))))))"
                       $ask-name $inputs $inputs $all)))
          ($extra (case $labels
            (((Registered $_time $options $registered)
              (OneRegistry (gslt:written (gslt:format "{}registered.{}" $prefix $j))
                            (gslt:str-map-get $registered $key) (gslt:str-map-get $options $key)))
             ($other LNil)))))
     (let* (($tail (gslt:branch-sites $checked (Search $prefix $roots $live $flow $indices) $first $labels $rest))
            ($branches (if (== (gslt:str-map-get $live $key) LNil) $tail
                         (let $offer (watch:readings $prefix $j $roots $inputs $all $outputs
                                       (gslt:offers $timed $offer-name $all $mode $ways $extra (gslt:append $lookup $tail)))
                           (if (gslt:member $j $roots) (LCons (token $ask) $offer) $offer)))))
       (if (== $first none)
           (if (and (not $checked) (== $flow supplied)) (branch:project $prefix $j $op $in $out $branches) $branches)
           (gslt:entry-site $checked $prefix $j $op (+ (gslt:length $in) (gslt:length $out)) $all $inputs $outputs
             (gslt:first-at $first $key) $timed $branches)))))

; A first-answer call has its own search stack. Keep the requested
; outputs outside that search. After a successful return their failure
; belongs to the caller, which cannot ask for another child answer.
(= (gslt:entry-fields $n)
   (if (== $n 0) "" (gslt:format "{} $arg{}" (gslt:entry-fields (- $n 1)) (- $n 1))))
(= (gslt:entry-site $checked $prefix $j $op $n $all $inputs $outputs $once $timed $tail)
   (let* (($original (gslt:format "({}{})" $op (gslt:entry-fields $n)))
          ($enter (if $once "first-call" "under"))
          ($start (gslt:format "(transform {} (take (goal {} $k)) (make (run normal ({} {} (@ (done $k))))))"
                    (gslt:written (gslt:format "{}start.{}" $prefix $j)) $original $enter (gslt:format "(e. {})" $original)))
          ($more (if $checked $tail (LCons (token $start) $tail))))
     (if $once
       (let* (($values (gslt:format "(e. (values{}))" $outputs))
              ($select (gslt:written (gslt:format "{}select.{}" $prefix $j)))
              ($read (gslt:written (gslt:format "{}read.{}" $prefix $j)))
              ($init (if $timed (allowance:select $select $all $inputs $values)
                     (gslt:format "(transform {} (take (select-first $c {} $k)) (make (restart (choose {} {} $c $k) end nil)))"
                       $select $all $inputs $values)))
              ($open (if $timed (allowance:read $read $all $inputs $values)
                     (gslt:format "(transform {} (take (restart (choose {} $want $c $k) $rp $s)) (make (run (scan (choose {} $want $c $k) (z. z) $rp $s) (under {} (@ (found-values {}))))))"
                       $read $inputs $inputs $all $values))))
         (LCons (token $init) (LCons (token $open) $more)))
       $more)))

; A path is a list of clause choices. A prefix is a function that prepends
; those choices to its argument. Only the original closed inputs and paths
; survive a failed attempt. Reopening its root creates new answer variables.
; A mismatch at the head has bound nothing. Jump directly to the next
; candidate with the same request and no replay.
; The receiver waits for those inputs to close, independently of the caller's
; open continuation. A successful child defeats the negative premise.
(= (gslt:entry-steps True none) LNil)
(= (gslt:entry-steps False none)
   (LCons ("start" "(take (goal $p $k)) (make (run normal (under (e. $p) (@ (done $k)))))") LNil))
(= (gslt:entry-steps $checked (some $_))
   (gslt:tuple-list (
     ("exhausted" "(take (failed (scan (choose $g $want $c $k) $p end nil))) (make (failed $c))")
     ("choose" "(take (run normal (first-call $a $k))) (make (select-first normal $a $k))")
     ("nested" "(take (run (scan (choose $g $want $c $k) $p $rp $s) (first-call $a $next))) (make (select-first (scan (choose $g $want $c $k) $p $rp $s) $a $next))")
     ("all-for-absence" "(take (run (scan (root $g $c $k) $p $rp $s) (first-call $a $next))) (make (run (scan (root $g $c $k) $p $rp $s) (under $a $next)))")
     ("selected" "(take (run (scan (choose $g $want $c $k) $p end $s) (found-values $got))) (make (run $c (return-values $want $got $k)))")
   )))
; A failed alternative restarts from closed inputs. A subquery that
; already exhausted its alternatives at exactly this prefix is still
; empty when replayed. Keep that evidence only along this branch, and
; only in a page without effects or external rows.
(= (branch:negative LNil) False)
(= (branch:negative (LCons (form (LCons (token $op) $args)) $rest))
   (case $op
     (("absent" True)
      ("fresh" (let (LCons $_binding $body) $args
                 (or (branch:negative $body) (branch:negative $rest))))
      ($_ (branch:negative $rest)))))
(= (branch:nested $live LNil) False)
(= (branch:nested $live (LCons (GoalClause $_ $_1 (form (LCons (token $j) $_2)) $calls) $rest))
   (if (and (not (== (gslt:str-map-get $live $j) LNil)) (branch:negative $calls))
       True (branch:nested $live $rest)))
; Capture only the question in the receiver. Its closedness starts
; the search. Check equality after taking the waiting cell: putting
; the question in the take pattern would bind a different open caller.
; Two equal questions may exchange receivers since the context and
; continuation both come from the single cell that was taken.
(= (branch:waiting $source $target)
   (gslt:format "(take (run {} (no-answer $p $k))) (make (waiting $p {} $k) (await (w. (context. (next. (clauses (take (waiting w context next)) (check (= w $p)) (make (restart (root $p context next) end nil))))))))"
     $source $target))
; Closed mode proves the receiver's readiness. Go directly to the
; same restart with the same continuation. An ordinary goal can still
; contain unknowns, even in a program which also accepts supplied calls.
(= (branch:start $source $target)
   (gslt:format "(take (run {} (no-answer $p $k))) (make (restart (root $p {} $k) end nil))"
           $source $target))
(= (branch:beginnings $flow False)
   (if (== $flow supplied)
       (gslt:tuple-list (
         ("begin" (branch:waiting "normal" "normal"))
         ("guard" (branch:start "(scan $r $path end $s)" "(scan $r $path end $s)"))))
       (LCons ("begin" (branch:waiting "$c" "$c")) LNil)))
(= (branch:beginnings $flow True)
   (gslt:tuple-list (
     ("begin" (branch:waiting "normal" "normal"))
     ("guard" (let ($source $target) ("(scan $r $path end $s)" "(scan $r (decision (x. (excluded $p x)) $path) end $s)")
                (if (== $flow open) (branch:waiting $source $target) (branch:start $source $target))))
     ("cached" "(take (run (scan $r $path (excluded $q $tail) $s) (no-answer $q $k))) (make (run (scan $r (decision (x. (excluded $q x)) $path) $tail $s) (* $k)))")
   )))
; Each decision prepends a one-argument closure to a persistent trail.
; Extending a trail shares the old prefix instead of substituting into it.
; On a failed alternative only, fold the frames back into their execution
; order with the untried siblings at the end. The same fold is used by a
; saved allowance. Successful calls never construct the replay sequence.
(= (gslt:shared-search) (gslt:shared-search open False))
(= (gslt:shared-search $flow $remember)
   (gslt:append (gslt:tuple-list (
     ("done" "(take (run normal (done $k))) (make (* $k))")
     ("forward" "(take (run normal (under $p $k))) (make (try $which normal direct (under $p $k)))")
     ("bind" "(take (run $c (return-values $a $b $k))) (tell (= $a $b)) (make (run $c (* $k)))")
     ("clash" "(take (run (scan $r $p end $s) (return-values $a $b $k))) (check (/= $a $b)) (make (failed (scan $r $p end $s)))")
     ("separate" "(take (run $c (require-apart $a $b $k))) (check (/= $a $b)) (make (run $c (* $k)))")
     ("together" "(take (run $c (require-apart $a $b $k))) (check (= $a $b)) (make (failed $c))")
     ("next" "(take (run (scan $r $p (chosen $t $more) $s) (under $a $k))) (make (try $t (scan $r (decision (x. (chosen $t x)) $p) $more $s) direct (under $a $k)))")
     ("retry" "(take (run (scan $r $p (others $ts) $s) (under $a $k))) (make (pick $ts $r $p $s (under $a $k)))")
     ("none" "(take (pick stop $r $p $s $q)) (make (failed (scan $r $p end $s)))")
     ("resume" "(take (failed (scan $r $p end (push (frame $trail $ts) $s)))) (make (rewind $r $trail (others $ts) $s))")
     ("rewind" "(take (rewind $r (z. z) $rp $s)) (make (restart $r $rp $s))")
     ("rewind.cons" "(take (rewind $r (decision $event $past) $rp $s)) (make (rewind $r $past (@apply $event $rp) $s))")
   )) (branch:beginnings $flow $remember)))
(= (gslt:ordinary-choices $prefix $root)
   (gslt:tuple-list (
     ; The last mismatch has no subject left to retry. Its jump
     ; returns the exhausted observer directly, as an empty pick does.
     ((str:concat $prefix "last")
       (gslt:format "(take (pick (alt $t stop) {} $p $s $q)) (make (try $t (scan {} (decision (x. (chosen $t x)) $p) end $s) (jump (q. (failed (scan {} $p end $s)))) $q))" $root $root $root))
     ((str:concat $prefix "more")
       (gslt:format "(take (pick (alt $t (alt $u $ts)) {} $p $s $q)) (make (try $t (scan {} (decision (x. (chosen $t x)) $p) end (push (frame $p (alt $u $ts)) $s)) (jump (q. (pick (alt $u $ts) {} $p $s q))) $q))" $root $root $root))
   )))
; A typed confirmation forks the actual observation. Keep prefix replay
; for ordered choices and for nested tests of absence in that observation.
(= (gslt:ordered-choices False) (gslt:ordinary-choices "" "$r"))
(= (gslt:ordered-choices True)
   (gslt:append (gslt:ordinary-choices "" "(root $g $c $k)")
                (gslt:ordinary-choices "choice." "(choose $g $want $c $k)")))
(= (gslt:search-steps $checked $prefix $first $flow $remember $confirm $tail)
   (gslt:step-lines $prefix (gslt:append (gslt:entry-steps $checked $first)
     (gslt:append (gslt:shared-search $flow $remember)
       (gslt:append (gslt:ordered-choices $confirm) (gslt:tuple-list (
         ("empty" "(take (failed (scan (root $g $c $k) $p end nil))) (make (run $c (* $k)))")
         ("found" "(take (run (scan (root $g $c $k) $p end $s) (found))) (make (failed $c))")
   ))))) $tail))
(= (observed:labels $prefix $timed LNil $labels) $labels)
(= (observed:labels $prefix $timed (LCons (JudgmentPorts $j $_ $_1 $_2 $mode) $ports) $labels)
   (let $tail (observed:labels $prefix $timed $ports $labels)
     (if (gslt:plain-observation $mode) $tail
         (let* (((form (LCons (token $key) LNil)) (gslt:premise-call (form (LCons (token $j) LNil))))
                ($label (gslt:format "{}step.{}" $prefix $j)))
           (LCons ($key (if $timed ($label $label) $label)) $tail)))))
; An open collection of checked session lines can call any declared
; family. Its labels follow the authored alternatives, and the same
; search frame governs both.
(= (gslt:port-roots LNil) LNil)
(= (gslt:port-roots (LCons (JudgmentPorts $j $_ $_1 $_2 $_3) $more))
   (LCons $j (gslt:port-roots $more)))
(= (gslt:search-driver $checked $prefix $layer $first $goals $raw $ports $items)
   (let* (($timed (allowance:used $ports))
          ($base (gslt:local-prefix "reading." (gslt:transform-rule-names $items)))
          ($clauses (if $timed (allowance:labels $goals $raw) (gslt:goal-labels $goals)))
          ($index (gslt:str-map-build (observed:labels $base $timed $ports $clauses)))
          ((Search $id $roots $live $flow $indices) $layer)
          ($options (case (gslt:items-of-kind registry $items)
             ((LNil (if $timed (Timed $index)
                       (Choices $index)))
              ((LCons $labels LNil) (Registered $timed $index (gslt:str-map-build $labels))))))
          ($sites (gslt:step-lines $prefix (watch:steps $roots False False)
                    (gslt:branch-sites $checked $layer $first $options $ports))))
     (if $timed (allowance:steps $prefix $sites
         (case $options (((Registered $_time $_index $_rows) True) ($_ordinary False))))
       (let* (($simple (and (== $first none)
                         (and (== (gslt:items-of-kind rewrite $items) LNil)
                              (== (gslt:items-of-kind equation $items) LNil))))
              ($remember (if $simple (branch:nested $live $goals) False))
              ($confirm (case $options
                          (((Registered $_ $_1 $_2) (not (== (gslt:first-names $ports) LNil)))
                           ($other False)))))
         (gslt:search-steps $checked $prefix $first $flow $remember $confirm
           (if (== $flow supplied) (gslt:step-lines $prefix (branch:supplied) $sites) $sites))))))
(= (gslt:step-lines $prefix LNil $tail) $tail)
(= (gslt:step-lines $prefix (LCons ($name $body) $more) $tail)
   (LCons (token (gslt:format "(transform {} {})" (gslt:written (str:concat $prefix $name)) $body))
          (gslt:step-lines $prefix $more $tail)))

; A request carries its continuation as a quotation. A clause takes
; one request. The variables in the remaining premises and the reply
; are the same variables, including those introduced by this clause.
(= (gslt:step-call (form (LCons (token $name) $arguments)))
   (let $safe (if (gslt:member $name (gslt:tuple-list ("lam" "await" "whenever" "@" "*" "@apply" "@text" "@rest")))
                  (repr $name) $name)
     (form (LCons (token $safe) $arguments))))

(= (gslt:request (Under $term) $k) (gslt:binary-form "under" $term $k))
(= (gslt:request (form $fields) $k) (gslt:binary-form "goal" (gslt:step-call (form $fields)) $k))
(= (gslt:goal-transform $layer $key $name $formals $head $calls $recur $rest)
   (case (gslt:bad-in ($head $calls))
     (((some $bad) $bad)
      (none
       (let* (($next (gslt:unused-binder-name "resume" $formals))
              ($k (gslt:transform-variable inference right LNil LNil $next))
              ($input (gslt:request $head $k))
              ($label (token (repr $name))))
         (case $layer
           ((none (LCons (gslt:goal-rule $label $input (gslt:goal-body $calls $k)) $rest))
            ((Search $prefix $_roots $live $flow $indices)
             (let* (($local (gslt:local-prefix "observer" $formals))
                    ($frame (gslt:transform-variable inference right LNil LNil $local))
                    ($skip (gslt:transform-variable inference right LNil LNil (str:concat $local "skip")))
                    ($take (form (LCons (token "try") (LCons $label (LCons $frame (LCons $skip (LCons $input LNil)))))))
                    ($make (gslt:unary-form "make" (branch:next $recur $label $frame $skip $input $calls $k)))
                    ($tail (if (or (== (gslt:str-map-get $live $key) LNil)
                                   (branch:unrestricted $flow (branch:index $indices $key) $name $head)) $rest
                               (LCons (gslt:miss-clause $prefix $name $head $local) $rest))))
               (LCons (gslt:goal-rule $label $take (LCons $make LNil)) $tail))))))))))
(= (gslt:goal-rule $label $input $body)
   (form (LCons (token "transform") (LCons $label (LCons (gslt:unary-form "take" $input) $body)))))
(= (gslt:miss-clause $prefix $name (Under $pattern) $local)
   (let* (($trial (gslt:format "(try {} ${} (jump ${}skip)" (repr $name) $local $local))
          ($reply (gslt:format "${}k" $local))
          ($subject (gslt:format "(under ${}a {})" $local $reply)))
     (token (gslt:format "(transform {} (take {} {})) (absent {} (under {} {}))) (make (@apply ${}skip {})))"
       (gslt:written (gslt:format "{}miss.{}" $prefix $name)) $trial $subject $trial (gslt:transform-text $pattern) $reply $local $subject))))

(= (gslt:goal-body $calls $k)
   (case $calls
     (((LCons (form (LCons (token "check") (LCons (form (LCons (token "apart") $args)) LNil))) LNil)
       (LCons (gslt:unary-form "check" (form (LCons (token "/=") $args)))
              (LCons (gslt:unary-form "make" (gslt:unary-form "*" $k)) LNil)))
      ($other (LCons (gslt:unary-form "make" (gslt:unary-form "*" (gslt:goal-chain $calls $k))) LNil)))))

; A disequation is an obligation on the completed substitution. The
; continuation can still contain unknowns belonging to the caller, so pass
; it as data to a fixed transform instead of installing an open receiver.
(= (gslt:goal-chain LNil $k) $k)
(= (gslt:goal-chain (LCons (ReadyApart $a $b $exit) $rest) $k)
   (let $body (gslt:binder-form $exit (gslt:goal-chain $rest (token $exit)))
     (gslt:unary-form "@" (form (LCons (token "test-inputs") (LCons $a (LCons $b (LCons $body (LCons $k LNil)))))))))
(= (gslt:goal-chain (LCons (Receive $e $stem $names $value $incoming) $rest) $k)
   (reply:match $e $stem $names $value $incoming (gslt:goal-chain $rest $k)))
(= (gslt:goal-chain (LCons (StepTest $env $slot $names $test) $rest) $k)
   (obligation:premise $env $slot $names $test (gslt:goal-chain $rest $k)))
(= (gslt:goal-chain (LCons (ChooseValue $e $slot $names $sort $result) $rest) $k)
   (obligation:inhabit $e $slot $names $sort $result (gslt:goal-chain $rest $k)))
(= (gslt:goal-chain (LCons (FocusCall $op $facts $e $slot $names $sort $a $b) $rest) $k)
   (obligation:transition $op $facts $e $slot $names $sort $a $b (gslt:goal-chain $rest $k)))
(= (gslt:goal-chain (LCons (FirstCall $term) $rest) $k)
   (gslt:unary-form "@" (gslt:binary-form "first-call" $term (gslt:goal-chain $rest $k))))
(= (gslt:goal-chain (LCons (Under $term) $rest) $k)
   (gslt:unary-form "@" (gslt:request (Under $term) (gslt:goal-chain $rest $k))))
(= (gslt:goal-chain (LCons (JoinAt $sort $a $b) $rest) $k)
   (let $k2 (gslt:goal-chain $rest $k)
     (gslt:unary-form "@" (form (LCons (token "join-at") (LCons $sort (LCons $a (LCons $b (LCons $k2 LNil)))))))))
(= (gslt:goal-chain (LCons (Return $a $b) $rest) $k)
   (gslt:unary-form "@" (gslt:ternary-form "return-values" $a $b
                          (gslt:goal-chain $rest $k))))
(= (gslt:goal-chain (LCons (NoAnswer $p) $rest) $k)
   (gslt:unary-form "@" (gslt:binary-form "no-answer" $p (gslt:goal-chain $rest $k))))
(= (gslt:goal-chain (LCons (OneAnswer $question $reader) $rest) $k)
   (gslt:unary-form "@" (gslt:ternary-form "one-answer" $question $reader (gslt:goal-chain $rest $k))))
(= (gslt:goal-chain (LCons (EveryAnswer $question $reader $type $e $bag) $rest) $k)
   (let* (($next (gslt:goal-chain $rest $k))
          ($all (gslt:unused-binder-name "all" (gslt:step-tokens $next (LCons $e LNil))))
          ($found (gslt:binder-form $e (gslt:unary-form "values" (gslt:binary-form "@apply" (token $all) (token $e)))))
          ($formal (gslt:binder-form $e (gslt:unary-form "values" (gslt:focus-term $e (token $bag))))))
     (gslt:unary-form "@" (form (gslt:tuple-list ((token "every-answer") $question $reader $type
       (gslt:binder-form $all (gslt:ternary-form "return-values" $formal $found $next))))))))
(= (gslt:goal-chain (LCons (form (LCons (token $name) $arguments)) $rest) $k)
   (case $name
     (("check" (case $arguments
                 (((LCons (form (LCons (token "apart") (LCons $a (LCons $b LNil)))) LNil)
                   (gslt:goal-chain $rest (gslt:unary-form "@"
                     (gslt:ternary-form "require-apart" $a $b $k))))
                  ($other (gslt:bad "a goal needs a comparison" $arguments)))))
      ($other
        (if (gslt:member $name (gslt:tuple-list ("with" "fresh" "absent" "prove" "each" "reset" "read")))
            (gslt:bad "a goal needs a scoped premise" $name)
            (gslt:unary-form "@" (gslt:request
              (form (LCons (token $name) $arguments))
              (gslt:goal-chain $rest $k))))))))

(= (gslt:has-apart LNil) False)
(= (gslt:has-apart (LCons $p $ps))
   (case $p (((proving "/=" $a $b $l $r) True)
             ((opening $x $type $inside) (or (gslt:has-apart $inside) (gslt:has-apart $ps)))
             ($other (gslt:has-apart $ps)))))

(= (gslt:needs-step-guard LNil $scope) False)
(= (gslt:needs-step-guard (LCons (dinference $name $ctx $ps $head) $rest) $scope)
   (if (or (not (== (condition:absences $ps) LNil))
           (and (or (not (== $scope none)) (> (gslt:length $ps) 1)) (gslt:has-apart $ps)))
       True (gslt:needs-step-guard $rest $scope)))

(= (gslt:step-guard False $items) "")
(= (gslt:step-guard True $items)
   (gslt:format "(transform {} (take (require-apart $a $b $k)) (check (/= $a $b)) (make (* $k)))\n"
     (gslt:written (gslt:unused-binder-name "Apart" (gslt:transform-rule-names $items)))))

; A computed judgment is a public view of the same scoped transition
; used by premises. A telescope can put sort parameters before the
; source. At a bare sort port, a nullary object such as ("Nat") names
; the carrier "Nat". A non-nullary application keeps its indices.
(= (observed:parameters $i LNil) LNil)
(= (observed:parameters $i (LCons $name $more))
   (LCons ($name $i) (observed:parameters (+ $i 1) $more)))
(= (observed:renamings LNil) LNil)
(= (observed:renamings (LCons ($name $i) $more))
   (LCons (OpeningName (gslt:transform-metavariable $name) (gslt:format "$arg{}" $i))
          (observed:renamings $more)))
(= (observed:type $params $type)
   (case $type
     (((tbase (fvar $name))
       (let (some $i) (gslt:lookup-type $params $name) (gslt:format "domain{}" $i)))
      ($other (gslt:transform-text (gslt:focus-term "unit"
              (inhabitant:instantiate (observed:renamings $params) (gslt:type-tree LNil $type))))))))
(= (observed:domains LNil $text) $text)
(= (observed:domains (LCons ($name $i) $more) $text)
   (gslt:format "(domain (@apply $arg{} unit) (@apply $arg{} unit) (domain{}. (@ {})))"
      $i $i $i (observed:domains $more $text)))
; Use the same tag on both sides of every step and at the path's
; final comparison. Only nullary carriers with an object code keep
; the singleton wrapper. A variable must never choose a carrier.
(= (observed:aliases LNil $fallback $tail)
   (LCons ("domain.atom" (gslt:format "(take (domain $source ($head) $k)){} (make (* (@apply $k $head)))" $fallback)) $tail))
(= (observed:aliases (LCons $tag $rest) $fallback $tail)
   (LCons ((gslt:format "domain.code.{}" (gslt:length $rest))
           (gslt:format "(take (domain $source ($head) $k)) (check (= $head {})) (make (* (@apply $k $source)))" $tag))
     (observed:aliases $rest (gslt:format "{} (check (/= $head {}))" $fallback $tag) $tail)))
(= (observed:domain-rules $prefix $codes $tail)
   (gslt:step-lines $prefix (observed:aliases $codes ""
      (LCons ("domain.indexed" "(take (domain $source $source $k)) (absent (domain $source ($head) $k)) (make (* (@apply $k $source)))") LNil))
     $tail))
(= (observed:observe $tags $name $op (PortTelescope $names $codes) $in $out $mode $layer $exchange)
   (let* (($n (- (gslt:length $in) 1))
          ($params (observed:parameters 0 (gslt:take $n $names)))
          (($extra (LCons $source (LCons $result LNil))) (gslt:cut $n (gslt:port-types (PortTelescope $names $codes))))
          ($s (focus:tag $tags (observed:type $params $source)))
          ($t (focus:tag $tags (observed:type $params $result)))
          ($at (if (== $s $t) $s (gslt:format "(sorts {} {})" $s $t)))
          ($call (gslt:format "(under (e. ({}{} (@apply $t e) (@apply $out e))) $k)" $op (gslt:generic-arguments 0 $extra)))
          ($ask (if (== $layer none) $call (gslt:format "(try {} $observer $skip {})" (repr $name) $call)))
          ($k "(return-values $out r $k)")
          ($request (case $mode
                      (("~>" (gslt:format "(focus {} $t (r. (@ {})))" $at $k))
                       ("~>*" (gslt:format "(walk {} {} $t (r. (@ {})))" $s $t $k))
                       ("=" (if $exchange (gslt:format "(convert {} $t (r. (@ {})))" $s $k)
                               "(return-values $out $t $k)"))))))
     (let $body (observed:domains $params $request)
       (gslt:format "(take {}) (make {})" $ask
         (if (== $layer none) $body (gslt:format "(run $observer {})" $body))))))

(= (observed:needs LNil $uses) $uses)
(= (observed:needs (LCons (JudgmentPorts $j $_ $in $_1 $mode) $rest) $uses)
   (let $more (observed:needs $rest $uses)
     (if (gslt:plain-observation $mode) $more
         (let $base (if (> (gslt:length $in) 1) (obligation:add indexed-port $more) $more)
           (case $mode (("~>*" (obligation:add path $base))
                        ("~>" (obligation:add step $base))
                        ("=" $base)))))))
(= (gslt:step-ports $tags $prefix $layer $exchange LNil) LNil)
(= (gslt:step-ports $tags $prefix $layer $exchange
       (LCons (JudgmentPorts $name $types $inputs $outputs $observation) $rest))
   (case $observation
     ((ordinary (gslt:step-ports $tags $prefix $layer $exchange $rest))
      ((First $limits) (gslt:step-ports $tags $prefix $layer $exchange $rest))
      ($mode
       (let* (((form (LCons (token $op) LNil)) (gslt:step-call
                 (gslt:premise-call (form (LCons (token $name) LNil)))))
              ($body (observed:observe $tags (gslt:format "{}step.{}" $prefix $name) $op $types $inputs $outputs $mode $layer $exchange))
              ($tail (gslt:step-ports $tags $prefix $layer $exchange $rest)))
         (gslt:step-lines $prefix (LCons ((str:concat "step." $name) $body) LNil) $tail))))))

; Closed claims use the same typed requests as premises. Compatibility
; changes only the outer observation. All obligations of a selected
; rewrite still run at its declared positions.
(= (claim:focus ordinary) "focus")
(= (claim:focus compatible) "compatible-focus")
(= (claim:walk ordinary) "walk")
(= (claim:walk compatible) "compatible-walk")
(= (gslt:check-endpoint $mode $lang $declared $op $from $to $a $b)
   (let $request (case $op
         (("=" (gslt:format "convert {}" (gslt:transform-type $from)))
          ("~>" (gslt:format "{} {}" (claim:focus $mode) (gslt:transform-endpoint-sorts LNil $from $to)))
          ("~>*" (let $codes (inhabitant:codes (gslt:language-terms $lang) $declared)
                   (gslt:format "{} {} {}" (claim:walk $mode)
                     (focus:tag $codes (gslt:transform-type $from))
                     (focus:tag $codes (gslt:transform-type $to)))))))
     (gslt:format "({} (e. {}) (r. (@ (await (check (= (@apply r unit) {})) (make (answer {}))))))"
       $request $a $b $b)))

(= (claim:needs $items $more)
   (case (gslt:items-of-kind observation $items)
     (((LCons (Observation $requests) LNil)
       (gslt:dedup-append $requests (gslt:append (gslt:items-of-kind readback $items) $more)))
      ($_ $more))))

; A compatible step can select the root or a deeper position. Supply a
; separate request head to the shared traversal for constructor fields,
; collection positions and the bodies of functions.
(= (claim:contexts $terms $uses)
   (let* (($visit (Traversal "compatible-under"))
          ($binders (conversion:binders (Ambient $visit $visit LNil)))
          ($members (conversion:collections $visit (gslt:tuple-list (bag set vec)) $binders))
          ($positions (conversion:contexts $visit LNil $terms $members))
          ($entry (gslt:tuple-list (
            ("enter" "(take (compatible-focus $s $p $k)) (make (compatible-under (e. $s) $p $k))")
            ("root" "(take (compatible-under (e. $s) $p $k)) (make (focus $s $p $k))")
            ("same" "(take (compatible-focus (sorts $a $b) $p $k)) (tell (= $a $b)) (make (compatible-under (e. $a) $p $k))")
          )))
          ($scoped (if (== (gslt:collect-fields focus:open-families $terms) LNil) LNil
                    (LCons ("scoped" "(take (compatible-under $s $p $k)) (make (focus $s $p $k))") LNil)))
          ($paths (if (gslt:member compatible-path $uses)
                    (gslt:tuple-list (
                      ("stay" "(take (compatible-walk $a $a $p $k)) (make (* (@apply $k $p)))")
                      ("advance" "(take (compatible-walk $a $b $p $k)) (make (compatible-focus (sorts $a $c) $p (r. (@ (compatible-walk $c $b r $k)))))")
                    )) LNil)))
     (gslt:append $entry (gslt:append $scoped (gslt:append $paths $positions)))))

(= (claim:lines $prefix $terms $entry $uses)
   (let* (($head (case $entry ((TypedFocus "focus") ((WithFacts $op $_ $_1) $op) ($plain $plain))))
          ($more (if (gslt:member compatible $uses) (claim:contexts $terms $uses) LNil))
          ($lines (if (and (== $head "focus") (gslt:member equality $uses))
                    (LCons ("structural" "(take (convert $s $p $k)) (make (* (@apply $k $p)))") $more)
                    $more)))
     (gslt:step-lines (str:concat $prefix "observation.") (proved:lines $uses $lines) LNil)))

; A focus carries a term abstracted over its surroundings and a return
; address. Every metavariable in a redex can depend on that parameter.
; Keep applications as one spine so the pattern arguments stay distinct.
(= (gslt:step-tokens (token $name) $tail)
   (LCons (if (str:ends-with $name ".") (str:char-slice $name 0 (- (str:char-length $name) 1)) $name) $tail))
(= (gslt:step-tokens (form LNil) $tail) $tail)
(= (gslt:step-tokens (form (LCons $x $xs)) $tail)
   (gslt:step-tokens $x (gslt:step-tokens (form $xs) $tail)))
(= (gslt:focus-term $e (token $name))
   (if (str:starts-with $name "$")
       (gslt:binary-form "@apply" (token $name) (token $e))
       (token $name)))
(= (gslt:focus-term $e (form $fields))
   (form (case $fields
     (((LCons (token "@apply") (LCons (token $f) $args))
       (if (str:starts-with $f "$")
           (LCons (token "@apply") (LCons (token $f) (LCons (token $e) (gslt:focus-fields $e $args))))
           (gslt:focus-fields $e $fields)))
      ($other (gslt:focus-fields $e $fields))))))
(= (gslt:focus-fields $e LNil) LNil)
(= (gslt:focus-fields $e (LCons $x $xs))
   (LCons (gslt:focus-term $e $x) (gslt:focus-fields $e $xs)))

; A question block can identify an external relation that supplies a
; rigid name. Its declared ports are checked before any rule uses it.
; Issuance belongs to this presentation, never to the spelling of a
; relation, a sort or a constructor in the guest language.
(= (gslt:issue-sites $given LNil) LNil)
(= (gslt:issue-sites $given (LCons $j $more))
   (if (gslt:member (given $j (LCons 0 LNil) 2) $given)
       (LCons (item supply (lbl issue $j) $j) (gslt:issue-sites $given $more))
       (gslt:bad "an issuer has one given world and one output" $j)))
(= (gslt:service-items $theory LNil) LNil)
(= (gslt:service-items $theory (LCons $block $rest))
   (let $more (gslt:service-items $theory $rest)
     (if (strategy:question-block (gslt:label $block))
         (if (== (strategy:path (gslt:child $block 1)) $theory)
             (let* (($given (gslt:child $block 2)) ($words (gslt:child $block 3))
                    ($added (gslt:issue-sites $given (gslt:named-words "issue" $words))))
               (case (gslt:bad-in ($added $more))
                 (((some $bad) $bad) (none (gslt:append $added $more)))))
             $more)
         $more)))
(= (gslt:program-presentation $name $value $notation $blocks)
   (case (gslt:transform-presentation $name $value $notation)
     (((Presentation $lang (gvalue $items $exports $origins $collections $bare))
       (case (gslt:service-items $name $blocks)
         (((gslt:bad $reason $detail) (gslt:invalid $reason $detail))
          ($extra (Presentation $lang (gvalue (gslt:append $extra $items) $exports $origins $collections $bare))))))
      ($bad $bad))))

; A contraction returns a quoted continuation. Each premise either
; supplies an input to the next one or asks another focus for its
; reduct. The equations on return stay under the surrounding binders.
(= (gslt:focus-premises (Focused $scope $layer $issuers $e $stem $ambient) $calls $k)
   (obligation:premises (Focused $scope $layer $issuers $e $stem $ambient) $stem (LCons $e LNil) $calls $k))

(= (gslt:focus-judgment none $layer $ambient $e $names $slot $j $sorts $args $next)
   (reading:row $layer $ambient $e $names $slot $j $sorts $args $next))
(= (gslt:focus-judgment (some $arities) $layer $ambient $e $names $slot $j $sorts $args $next)
   (let* (($call (case $ambient
                   ((none (gslt:premise-call (form (LCons (token $j) $args))))
                    ((Facts $prefix $live $stack) (hyp:focus-call $prefix $live $stack $j $args)))))
          ((form (LCons (token $key) $_operands)) $call))
     (case (gslt:str-map-get $arities $key)
       ((LNil (reading:row $layer $ambient $e $names $slot $j $sorts $args $next))
        ((LCons $n LNil)
         (let* (((Body (Under $q) $bind) (gslt:scope-site $arities $e $names $slot LNil True $call LNil))
                ($once (case $layer (((Requests $_reading (Calls $first)) (gslt:first-at $first $key)) ($_ False))))
                ($request (if $once (FirstCall $q) (Under $q))))
           (gslt:goal-chain (LCons $request $bind) $next)))))))

(= (gslt:strip-variables LNil) LNil)
(= (gslt:strip-variables (LCons $x $xs))
   (LCons (if (str:starts-with $x "$") (str:char-slice $x 1 (str:char-length $x)) $x)
     (gslt:strip-variables $xs)))

; Issue at the firing, with no free occurrence in the redex. The world
; and the opened body are ordinary source terms. The output is rigid,
; so it is constant over the surrounding scope.
(= (gslt:focus-issues (Focused $scope $layer $issuers $e $stem $ambient) $tokens LNil $right $all $k $claimed)
   (let* (($result (gslt:binder-form $e (gslt:focus-term $e $right)))
          ($return (gslt:binary-form "@apply" (token $k) $result)))
     (Issued LNil (gslt:focus-premises (Focused $scope $layer $issuers $e $stem $ambient) $all $return))))
(= (gslt:focus-issues (Focused $scope $layer $issuers $e $stem $ambient) $tokens (LCons $p $ps) $right $all $k $claimed)
   (let $env (Focused $scope $layer $issuers $e $stem $ambient)
   (case $p
     (((form (LCons (token "relation") (LCons (token $label) (LCons $sorts $args))))
       (if (gslt:member (parse $label) $issuers)
           (case $args
             (((LCons (token $w) (LCons (token $n) LNil))
               (if (and (and (str:starts-with $n "$") (gslt:member $w $tokens))
                        (not (or (gslt:member $n $tokens) (gslt:member $n $claimed))))
                   (let* (($used (gslt:step-tokens (form $all) (gslt:step-tokens $right $tokens)))
                          ($binder (gslt:unused-binder-name "issued" $used))
                          ($opening (OpeningName $n $binder))
                          ($body (gslt:localize $opening $right))
                          ($calls (gslt:local-fields $opening $all))
                          ($later (gslt:focus-issues $env $tokens $ps $body $calls $k (LCons $n $claimed))))
                     (case $later
                       (((Issued $checks $result)
                         (Issued (LCons (gslt:unary-form "fresh" (token $n)) $checks)
                           (gslt:binary-form "@apply" (gslt:binder-form $binder $result) (token $n))))
                        ($bad $bad))))
                   (gslt:bad "an issuance reads a world and binds a new local" $p)))
              ($_ (gslt:bad "an issuance needs a world and an output variable" $p))))
           (gslt:focus-issues $env $tokens $ps $right $all $k $claimed)))
      ($_ (gslt:focus-issues $env $tokens $ps $right $all $k $claimed))))))

(= (gslt:focus-root $lang (Services $scope $layer $issuers $prefix $entry) $name (Instance $sort $from $to $goals $schema))
   (let* (($leftNames (gslt:step-tokens $from LNil))
          ($tokens (gslt:step-tokens (form $goals) (gslt:step-tokens $to $leftNames)))
          ($k (gslt:unused-binder-name "$resume" $tokens))
          ($e (gslt:unused-binder-name "scope" $tokens))
          ($stem (gslt:local-prefix "reply" (gslt:strip-variables $tokens)))
          ((Site $operator $ambient) (obligation:address $entry $tokens))
          ($left (gslt:binder-form $e (gslt:focus-term $e $from)))
          ($env (Focused $scope $layer $issuers $e $stem $ambient))
          ($issued (gslt:focus-issues $env $leftNames $goals $to $goals $k LNil)))
     (case $issued
       (((Issued $checks $next)
           (case (gslt:bad-in $next)
             (((some $bad) $bad)
              (none
               (let* (((TypedSite $type $extra) (case $sort
                         (((ScopeSort $tree) (TypedSite (gslt:binder-form $e (gslt:focus-term $e $tree)) LNil))
                          ((SortParameter $parameter $codes) (conversion:typed-site $e $parameter $codes))
                          ($plain (focus:typed-site $plain $e $tokens)))))
                      ($take (gslt:ternary-form $operator $type $left (token $k)))
                      ($out (gslt:unary-form "make" (gslt:unary-form "*" $next)))
                      ($body (gslt:proper-descent $lang $from $to $goals (LCons $out LNil)))
                      ($rule (gslt:goal-rule (token (repr $name)) $take
                              (gslt:append $extra (gslt:append $checks $body)))))
                 (gslt:format "{}\n" (gslt:transform-text $rule)))))))
        ($bad $bad)))))

; The instance stores the printed sort. Protect formal names while
; reading its tree, since the host parser renames logical variables.
(= (focus:mark $mark $text)
   (let $parts (str:split $mark $text)
     (if (== (size-atom $parts) 1) $mark (focus:mark (str:concat $mark "_") $text))))
(= (focus:tree $mark $term)
   (if (== (get-metatype $term) Expression)
       (form (focus:trees $mark (gslt:tuple-list $term)))
       (token (str:join "$" (str:split $mark (repr $term))))))
(= (focus:trees $mark LNil) LNil)
(= (focus:trees $mark (LCons $x $xs))
   (LCons (focus:tree $mark $x) (focus:trees $mark $xs)))
(= (focus:sort-form $text)
   (let $parts (str:split "$" $text)
     (if (== (size-atom $parts) 1) (token $text)
         (let $mark (focus:mark "index_" $text)
           (focus:tree $mark (parse (str:join $mark $parts)))))))

; Use constructor codes at every polymorphic boundary. Only the
; top-level sort of each endpoint is a declaration alias.
(= (focus:tag $codes $sort)
   (if (or (== $codes LNil) (not (== (get-type $sort) String))) $sort
       (if (str:starts-with $sort "(sorts ")
           (let (LCons $from (LCons $to LNil)) (obligation:sorts (focus:sort-form $sort))
             (gslt:format "(sorts {} {})" (conversion:result $codes (gslt:transform-text $from))
                                       (conversion:result $codes (gslt:transform-text $to))))
           (conversion:result $codes $sort))))

; An index in a public sort tag is outside the environment binder.
; Relate it to the whole scoped parameter at the rule's entry.
(= (focus:index-site $e $prefix $tree LNil) (TypedSite $tree LNil))
(= (focus:index-site $e $prefix $tree (LCons $x $xs))
   (if (str:starts-with $x "$")
       (let* (($index (gslt:format "{}{}" $prefix (gslt:length $xs)))
              ((TypedSite $sort $rest) (focus:index-site $e $prefix (gslt:localize (OpeningName $x $index) $tree) $xs))
              ($equation (gslt:binary-form "=" (token $x) (gslt:binder-form $e (token $index)))))
         (TypedSite $sort (LCons (gslt:unary-form "tell" $equation) $rest)))
       (focus:index-site $e $prefix $tree $xs)))
(= (focus:typed-site $sort $e $tokens)
   (let* (($tree (focus:sort-form $sort))
          ($fields (gslt:dedup (gslt:step-tokens $tree LNil))))
     (focus:index-site $e (gslt:local-prefix "$tag_" (gslt:append $fields $tokens)) $tree $fields)))

; Entering a binder extends the environment by one name. A pair is
; the function that feeds its two components to a chosen projection.
; Rebuilding the constructor closes the same name around the result.
(= (gslt:focus-port none $type)
   (Port $type none "(@apply $part e)" "$part" "(@apply result e)"))
(= (gslt:focus-port (some $domain) (tarrow $input $type))
   (Port $type (some $input) "(v. (@apply $part e v))"
     (gslt:format "(pair. (@apply $part {} {}))" (frame:parent "pair") (frame:variable "pair"))
     (gslt:format "(v. (@apply result {}))" (frame:pair "e" "v"))))
(= (gslt:focus-port (some $domain) (tpi $name $input $body))
   (gslt:focus-port (some $domain) (tarrow $input $body)))
(= (focus:field-sort $opening $sort)
   (let $form (gslt:type-tree (if (== $opening none) LNil (LCons "v" LNil)) $sort)
     (gslt:transform-text
       (if (gslt:member "v" (gslt:step-tokens $form LNil))
           (gslt:under (LCons "v" (LCons "e" LNil)) (gslt:focus-term "e" $form))
           (gslt:focus-term "unit" $form)))))

; A method can have result Vector n at its bound index n. In that
; case the child's sort, like its term, is a function of its frame.
; Keep a public reading and add a scoped reading for that family.
(= (focus:open-fields LNil) LNil)
(= (focus:open-fields (LCons $param $params))
   (let $tail (focus:open-fields $params)
     (case (gslt:parameter-type $param)
       (((some (tpi $name $domain (tbase (apply $head $args)))) (LCons (repr $head) $tail))
        ($_ $tail)))))
(= (focus:open-families (grule $_ $_1 $params $_2 $_3)) (focus:open-fields $params))
(= (focus:open-cases $lang LNil) LNil)
(= (focus:open-cases $lang (LCons (Instance $sort $a $b $conditions $rule) $cases))
   (let $tail (focus:open-cases $lang $cases)
     (if (str:starts-with $sort "(\"")
         (case (focus:sort-form $sort)
           (((form (LCons (token $head) $fields))
             (if (gslt:member $head (gslt:collect-fields focus:open-families (gslt:language-terms $lang)))
                 (LCons (Instance (ScopeSort (form (LCons (token $head) $fields))) $a $b $conditions $rule) $tail)
                 $tail))
            ($_ $tail)))
         $tail)))
(= (focus:scoped-readings $lang (Readings $frames $cases))
   (if (== (gslt:bad-in $cases) none)
       (Readings $frames (gslt:append $cases (focus:open-cases $lang $cases)))
       (Readings $frames $cases)))
(= (gslt:focus-fields-at LNil $i $port $hole) "")
(= (gslt:focus-fields-at (LCons $_ $rest) $i $port $hole)
   (gslt:format " {}{}" (if (== $i $port) $hole (gslt:format "(@apply $field{} e)" $i))
     (gslt:focus-fields-at $rest (+ 1 $i) $port $hole)))
(= (gslt:focus-shell $head $params $i $hole)
   (gslt:format "(e. ({}{}))" $head (gslt:focus-fields-at $params 0 $i $hole)))

; Instantiate both the result and the selected field from the same
; telescope. The fields other than the hole survive the child step.
(= (focus:arguments LNil $n $port) LNil)
(= (focus:arguments (LCons $_ $params) $n $port)
   (LCons (fvar (if (== $n $port) "part" (gslt:format "field{}" $n)))
          (focus:arguments $params (+ 1 $n) $port)))
(= (gslt:focus-context $codes $entry $lang $name (ContextPort $head $i $opening) $mode)
   (case (gslt:find-rule (parse $head) (gslt:language-term-index $lang))
     (((some (grule $label $result $params $algebra $notation))
       (let* (($rule (grule $label $result $params $algebra $notation))
              ($args (focus:arguments $params 0 $i))
              ((LCons $target LNil) (gslt:categories-at $label $args (LCons $rule LNil)))
              ((TypedSite $typeForm $extra) (focus:typed-site (focus:tag $codes (gslt:transform-type $target)) "e" LNil))
              ((some $param) (gslt:nth (gslt:occurrence-params $rule $args) $i))
              ((some $type) (gslt:parameter-type $param)))
         (case (gslt:focus-port $opening $type)
           (((Port $sort $domain $pattern $child $returned)
             (gslt:format "(transform {} (take ({} {} {} $resume)) {}(make ({} {} {} (result. (@ (* (@apply $resume {})))))))\n"
               (repr $name) (let (Site $op $_) (obligation:address $entry LNil) $op)
               (gslt:transform-text $typeForm) (gslt:focus-shell $head $params $i $pattern)
               (gslt:inference-text $extra) (obligation:child $entry $domain $mode)
               (focus:field-sort $opening $sort)
               $child (gslt:focus-shell $head $params $i $returned)))
            ($other (gslt:bad "the focused field needs its dependent sort" $name))))))
      ($other (gslt:bad "the focus needs a constructor field" $name)))))

; A layer can put the same fields around a parent and its child.
; Peel those fields in parallel on both sides. Only a genuine congruence
; gets the strict-member guards. In particular a smaller purse on entry
; to the child permits a step even when the process itself is unchanged.
(= (gslt:proper-descent $lang $from $to $goals $body)
   (case $goals
     (((LCons (form (LCons (token "step") (LCons $_ (LCons $s (LCons $t LNil))))) LNil)
       (gslt:proper-part $lang $from $to $s $t $body))
      ($_ $body))))
(= (gslt:proper-part $lang $from $to $s $t $body)
   (case ($from $to $s $t)
     ((((form (LCons (token $head) (LCons (token $x) (LCons (form (LCons (token "@rest") (LCons (token $r) LNil))) LNil))))
        $after (token $x) (token $y))
       (let $whole (gslt:binary-form $head (token $y) (gslt:unary-form "@rest" (token $r)))
         (if (== $whole $after)
             (case (gslt:member-carrier $lang $head $x $r)
               (((Carrier $_ $_1 $guards) (if (== $guards "") $body (LCons (token $guards) $body)))
                ($_ $body)))
             $body)))
      (((form $a) (form $b) (form $c) (form $d))
       (gslt:proper-field $lang $a $b $c $d $body))
      ($_ $body))))
(= (gslt:proper-field $lang $a $b $c $d $body)
   (case ($a $b $c $d)
     ((((LCons $x $xs) (LCons $y $ys) (LCons $u $us) (LCons $v $vs))
       (if (== ($x $y) ($u $v)) (gslt:proper-field $lang $xs $ys $us $vs $body)
           (if (== ($xs $ys) ($us $vs)) (gslt:proper-part $lang $x $y $u $v $body) $body)))
      ($_ $body))))

; A typed carrier observes a member through the same continuation
; interface as a constructor field. A flattened carrier must lose a
; proper part in the descent, or it would re-enter its own focus.
(= (gslt:member-carrier $lang $head $part $tail)
   (if (or (str:starts-with $head "(HashBag ")
           (or (str:starts-with $head "(HashSet ") (str:starts-with $head "(Vec ")))
       (let ($kind $element) (parse $head)
         (Carrier $head (repr $element) ""))
       (case (gslt:find-rule (parse $head) (gslt:language-term-index $lang))
         (((some (grule $label $result (LCons (psimple $field (tcoll $kind $element)) LNil) $algebra $_))
           (Carrier (repr $result) (gslt:transform-type $element)
             (gslt:proper-cut True (gslt:transform-type (tcoll $kind $element)) $part $tail $algebra)))
          ($_ (gslt:bad "a collection context needs its element sort" $head))))))
(= (focus:vector $lang $head)
   (if (str:starts-with $head "(Vec ") True
       (case (gslt:find-rule (parse $head) (gslt:language-term-index $lang))
         (((some $rule) (case (gslt:bare-carrier $rule) (((some (vec $_)) True) ($other False))))
          (none False)))))
; A vector rewrites a fixed position after a prefix of independent
; parameters. Restore the complete prefix and tail around the reply.
(= (focus:prefix $n)
   (if (== $n 0) "" (gslt:format " (@apply $prior{} e){}" $n (focus:prefix (- $n 1)))))
(= (gslt:focus-member $codes $entry $lang $name $head $n $mode)
   (case (gslt:member-carrier $lang $head "$part" "$tail")
     (((Carrier $outside $inside $guards)
       (let $before (str:concat $head (focus:prefix $n))
         (gslt:format "(transform {} (take ({} {} (e. ({} (@apply $part e) (@rest (@apply $tail e)))) $resume)){} (make ({} {} $part (result. (@ (* (@apply $resume (e. ({} (@apply result e) (@rest (@apply $tail e)))))))))))\n"
         (repr $name) (let (Site $op $_) (obligation:address $entry LNil) $op)
         (focus:tag $codes $outside) $before $guards (obligation:child $entry none $mode) $inside $before)))
      ($bad $bad))))

(= (gslt:focus-case $codes $entry $services $lang $name $reading $mode)
   (case $reading
     (((ContextPort $head "each" none) (gslt:focus-member $codes $entry $lang $name $head 0 $mode))
      ((ContextPort $head $n $binding)
       (if (focus:vector $lang $head)
           (gslt:focus-member $codes $entry $lang $name $head $n $mode)
           (gslt:focus-context $codes $entry $lang $name $reading $mode)))
      ((Instance $sort $a $b $conditions $rule)
       (gslt:focus-root $lang $services $name (Instance (focus:tag $codes $sort) $a $b $conditions $rule)))
      ($bad $bad))))

(= (gslt:focus-cases $codes $services $lang $name $n LNil) "")
(= (gslt:focus-cases $codes (Services $scope $layer $issuers $prefix $entry) $lang $name $n (LCons $one $rest))
   (let* (($services (Services $scope $layer $issuers $prefix $entry))
          ($label (if (== $n 0) $name (gslt:format "{}{}.{}" $prefix $n $name)))
          ($line (gslt:focus-case $codes $entry $services $lang $label $one (obligation:reading $layer))))
     (case $line
       (((gslt:bad $why $where) (gslt:bad $why $where))
        ($text (case (gslt:focus-cases $codes $services $lang $name (+ $n 1) $rest)
                 (((gslt:bad $why $where) (gslt:bad $why $where))
                  ($tail (str:concat $text $tail)))))))))
(= (gslt:focus-rules (Services $scope $layer $issuers $prefix $entry) $lang LNil
        (Code $start $driver $count $body $codes) $roots $frames $uses)
   (let* (($support (if (gslt:member support $uses) (support:rules $prefix (gslt:language-terms $lang)) LNil))
          ($helpers (obligation:helpers $scope $issuers $entry $uses (not (== $driver none)) (obligation:reading $layer)))
          ($domains (obligation:domains $uses))
          ($values (obligation:forms $prefix $lang $uses (inhabitant:lines $prefix $lang $domains)))
          ($sorts (inhabitant:sort-lines $prefix (gslt:language-terms $lang) $codes $entry (gslt:member path $uses)))
          ($claims (claim:lines $prefix (gslt:language-terms $lang) $entry $uses))
          ($extra (gslt:step-lines $prefix $helpers
                    (gslt:append $claims (gslt:append $sorts (gslt:append $values $support)))))
          ($rows (and (or (gslt:member row-match $uses)
                          (not (== (reading:conversion (obligation:reading $layer)) none)))
                      (obligation:outside $scope $issuers $uses)))
          ($returns (or $rows (or (not (== $domains LNil)) (or (gslt:member step $uses) (gslt:member path $uses)))))
          ($ports (if (gslt:member indexed-port $uses) (observed:domain-rules $prefix $codes $extra) $extra))
          ($lines (if (and $returns (== $scope none))
                    (gslt:step-lines $prefix (LCons ("Return" "(take (return-values $a $b $k)) (tell (= $a $b)) (make (* $k))") LNil) $ports)
                    $ports))
          ($commands (str:concat $body (gslt:inference-text $lines))))
     (case $driver
       ((none (Compiled (+ $count (+ (gslt:length $lines) $roots)) $frames (str:concat $start $commands)))
        ((some $timed)
         (if (== $commands "") (Compiled $count $frames $start)
             (let (Commands $n $text) (service:compile $prefix $timed $commands)
               (Compiled (+ $count (- $n $frames)) $frames (str:concat $start $text)))))))))
; A premise can infer an operand from a step, then check it at its
; declared type. Under a binder this check needs the same variable as
; the term being reduced. Only carry its context when both operations
; occur. Inspect the checked readings once before emitting the calls.
(= (focus:opens LNil) False)
(= (focus:opens (LCons (ContextPort $_ $_1 $opening) $ports))
   (or (not (== $opening none)) (focus:opens $ports)))
(= (focus:prepare (Services $scope $layer $issuers $prefix $entry) $lang LNil $code $roots $frames $uses $opens $rows)
   (let $site (if (and (== $entry "focus") (and $opens (gslt:member form-input $uses))) TypedFocus $entry)
     (gslt:focus-rules (Services $scope $layer $issuers $prefix $site) $lang (gslt:reverse $rows)
       $code $roots $frames $uses)))
(= (focus:prepare $services $lang (LCons $rule $rest) $code $roots $frames $uses $opens $rows)
   (let* (((rewrite $name $_1 $_2 $_3 $_4 $_5) $rule)
          ((Readings $ports $cases) (focus:scoped-readings $lang (gslt:rewrite-readings $lang $rule))))
     (if (== ($ports $cases) (LNil LNil))
         (gslt:diagnostic (gslt:missing-formation $rule))
         (case (gslt:bad-in ($ports $cases))
           (((some (gslt:bad $why $where)) (gslt:invalid $why ($name $where)))
            (none (focus:prepare $services $lang $rest $code
                    (+ $roots (gslt:length $cases)) (+ $frames (gslt:length $ports))
                    (obligation:needs $cases $uses) (or $opens (focus:opens $ports))
                    (LCons ($name (gslt:append $ports $cases)) $rows))))))))
(= (gslt:focus-rules $services $lang (LCons ($name $cases) $rest)
        (Code $start $driver $count $body $codes) $roots $frames $uses)
   (case (gslt:focus-cases $codes $services $lang $name 0 $cases)
     (((gslt:bad $why $where) (gslt:invalid $why $where))
      ($text (gslt:focus-rules $services $lang $rest (Code $start $driver $count (str:concat $body $text) $codes)
               $roots $frames $uses)))))

; A cancellation C(D(x)) = x is a directed construction law. Use
; the same disjoint-sort retraction check as the space presentation.
(= (gslt:emit-retractions LNil) "")
(= (gslt:emit-retractions (LCons (SpaceTwin $name $outerSort $innerSort $outer $inner) $rest))
   (gslt:format "(normal-cancel ({} ({} $x)) $x)\n{}"
     (repr $outer) (repr $inner) (gslt:emit-retractions $rest)))
; A builder consumes closed values, before they enter the open terms
; of a query. Its input cannot introduce a logical variable. The laws
; must be disjoint retractions, so construction decreases size, has no
; critical pair, and commutes with the surrounding constructor syntax.
; Arbitrary equations continue to use exchange and convert.
(= (construction:distinct $index LNil $heads) True)
(= (construction:distinct $index (LCons (SpaceTwin $_ $_1 $_2 $q $d) $more) $heads)
   (if (or (gslt:member $q $heads) (gslt:member $d $heads)) False
       (if (and (== (gslt:length (gslt:rules-of-label $q $index)) 1)
                (== (gslt:length (gslt:rules-of-label $d $index)) 1))
           (construction:distinct $index $more (LCons $q (LCons $d $heads))) False)))
(= (construction:laws $index $world $element $equations)
   (let $pairs (space-program:collect-twins $index $world $element $equations)
     (if (and (== (gslt:length $pairs) (gslt:length $equations))
              (construction:distinct $index $pairs LNil))
         (some $pairs) none)))
(= (construction:program (language $_ $_1 $terms $equations $_2))
   (let $index (gslt:index-terms $terms)
     (case (construction:laws $index structural structural $equations)
       (((some $pairs)
         (case (gslt:transform-algebras $index $terms (gslt:emit-retractions $pairs))
           (((Algebras $code)
             (Compiled 1 0 (gslt:format "(step one)\n(native-binder lam)\n{}(transform \"construct\" (take (assemble $value)) (make (answer $value)))\n" $code)))
            ($bad $bad))))
        (none (gslt:no-reading construction))))))
(= (construction:checked $path $entry $library)
   (let (Selected $theory $notation) (gslt:selection $entry)
     (case (gslt:compiler-page $path $theory $library)
       (((gslt:theory-document $name $page $blocks)
         (case (gslt:program-presentation $name $page $notation $blocks)
           (((Presentation $lang (gvalue $items $_ $_1 $_2 $_3))
             (case (gslt:check-declarations $lang $items LNil)
               (((CheckedJudgments $reading $_4 $_5 $_6 $_7 $_8 $_9 $_10 $_11)
                 (construction:program $reading))
                ($bad $bad))))
            ($bad $bad))))
        ($bad $bad)))))
(= (gslt:compile-values $path $theory $library)
   (gslt:reply-or-hold (construction:checked $path $theory $library) gslt:compile-values ($path $theory $library)))
; Normal-cancel is a construction optimization for closed requests. A
; guard can introduce an open value through its response, and a call
; may have to unify that value. Such a page uses ordinary conversions.
(= (gslt:closed-construction $issuers LNil) True)
(= (gslt:closed-construction $issuers (LCons (rewrite $label $ctx $ps $l $r $binding) $rest))
   (let $closed
      (case $ps
        ((LNil (== (gslt:missing-domains rewrite $ctx $ps $l $r) LNil))
         ((LCons (step (fvar $x) (fvar $y)) LNil)
          (and (gslt:member $x (gslt:names $l)) (gslt:member $y (gslt:names $r))))
         ((LCons (query $provider $_args) LNil) (gslt:member $provider $issuers))
         ($_ False)))
     (and $closed (gslt:closed-construction $issuers $rest))))

(= (gslt:construction $lang $terms $equations $rules $issuers $ports)
   (if (or (not (== $ports LNil)) (or (== $rules LNil) (== $equations LNil))) none
       (case (space-program:select-bag $terms)
         (((Ok (SpaceBag $kind $world $element $head $unit))
           (case (construction:laws (gslt:language-term-index $lang) $world $element $equations)
             (((some $twins)
               (if (and (== (space-program:check-unique-twin-sorts LNil $twins) (Ok unit))
                        (gslt:closed-construction $issuers $rules))
                   (some (gslt:emit-retractions $twins)) none))
              (none none))))
          ($_ none)))))

(= (gslt:present-equations $prefix $lang $terms $codes $equations $rules $scope $layer $issuers $locals $ports $items)
   (let $build (if (not (== (obligation:reading $layer) equational)) none
                   (gslt:construction $lang $terms $equations $rules $issuers $ports))
     (case (gslt:transform-algebras (gslt:language-term-index $lang) $terms (gslt:get-or $build ""))
       (((Algebras $text)
         (if (or (== $equations LNil) (not (== $build none))) (ProgramEntry $text "focus" LNil LNil)
             (conversion:program $prefix $lang $terms $codes $equations (conversion:partition $items) $scope $layer $issuers $locals $text)))
        ($error $error)))))

; A declaration can have multiple carrier readings. Keep the public
; label on the first and give each further reading a distinct address
; before building the search tables. All callers use these same labels.
(= (gslt:address-goals $prefix $last $i LNil) LNil)
(= (gslt:address-goals $prefix $last $i (LCons (GoalClause $name $vars $goal $calls) $rest))
   (let* (($n (if (== (some $name) $last) (+ 1 $i) 0))
          ($label (if (== $n 0) $name (gslt:format "{}{}.{}" $prefix $n $name))))
     (LCons (GoalClause $label $vars $goal $calls)
       (gslt:address-goals $prefix (some $name) $n $rest))))

; A declared proof sort admits proof functions under binders, including
; hypotheses supplied with a checked sequent. The receiver has to carry
; their lexical environment even if the current clauses open none.
(= (gslt:evidence-context LNil) False)
(= (gslt:evidence-context (LCons (item $origin $label $body) $more))
   (case $origin
     (((origin proofs sort $_) True)
      ($other (gslt:evidence-context $more)))))

(= (gslt:step-program $lang $ports $raw $items $ordinary)
   (let* (($known (if (== $ordinary LNil) LNil (inhabitant:known (gslt:language-terms $lang) $items)))
          ($public (gslt:items-of-kind entry-contract $items))
          ($checked (not (== $public LNil)))
          ($source (gslt:declaration-bodies $ordinary))
          ($replies (inhabitant:goals $known $ports $source (watch:goals $source $raw)))
          ($carrier (gslt:has-collection-operation (gslt:language-terms $lang)))
          ($goals (if $carrier
                     (gslt:address-goals (gslt:local-prefix "reading.goal." (gslt:transform-rule-names $items))
                                        none 0 $replies) $replies))
          ($chosen (gslt:first-names $ports))
          ($roots (if (== (gslt:items-of-kind registry $items) LNil) $chosen (gslt:port-roots $ports)))
          ($first (if (== $roots LNil) none (some (gslt:str-map-build (gslt:observed-keys $chosen)))))
          ((language $_ $_1 $terms $equations $rules) $lang)
          ($layer (gslt:search-layer $items $source $roots $first $ports $rules $equations $carrier $goals))
          ($normalize (and (not (== $equations LNil)) (not (== $ports LNil))))
          ($scope (if (or (or (or $checked $normalize) (and (not (== $ports LNil))
                          (or (not (== $rules LNil)) (not (== (gslt:computed-edges $ports) LNil)))))
                          (or (not (== $layer none)) (or (gslt:opens-in $goals) (gslt:evidence-context $items))))
                      (some (gslt:str-map-build (gslt:input-arities $ports))) none))
          ($mode (obligation:policy $items $equations))
          ($joiners (if $normalize (join:plan $lang $terms $items $equations $layer $carrier $source) LNil))
          ($joining (not (== $joiners LNil)))
          ($primary (gslt:emit-goals $first (Resolution $normalize $mode $joining (gslt:items-of-kind guard-context $items)) $layer $scope $goals))
          ($ordinary-clauses (if $joining (gslt:append $primary $joiners) $primary))
          ($clauses (if $checked
                       (let (LCons (Public $names) LNil) $public
                         (gslt:append (admit:entries (gslt:local-prefix "admit." (gslt:transform-rule-names $items))
                                                     $layer $first (admit:public $names $ports))
                                      $ordinary-clauses))
                       $ordinary-clauses)))
     (case (gslt:bad-in $clauses)
       (((some (gslt:bad $reason $detail)) (gslt:invalid $reason $detail))
        (none (let $body (case $layer
                ((none $clauses)
                 ((Search $prefix $_a $_b $_flow $_indices) (gslt:append (gslt:search-driver $checked $prefix $layer $first $goals $replies $ports $items) $clauses))))
                (gslt:assemble-program $checked $lang $ports $body $items $ordinary $scope $layer $first
                  (claim:needs $items (observed:needs $ports (obligation:needs $goals LNil))))))))))

(= (gslt:assemble-program $checked (language $name $types $terms $equations $rules) $ports $clauses $items $ordinary $scope $layer $first $uses)
   (let* (($prefix (gslt:local-prefix "reading." (gslt:transform-rule-names $items)))
          ($convert (not (== $equations LNil)))
          ($policy (Requests (obligation:policy $items $equations) (if (== $layer none) none (Calls $first))))
          ($codes (inhabitant:constant-sorts $terms $items))
          ($computed (gslt:step-ports $codes $prefix $layer $convert $ports)))
     (case (gslt:bad-in $computed)
       (((some (gslt:bad $reason $detail)) (gslt:invalid $reason $detail))
        (none
           (let $guard (gslt:needs-step-guard (gslt:declaration-bodies $ordinary) $scope)
               (let* (($separate (and (not (or (== $layer none) (== $rules LNil)))
                                (and (== ($checked $convert $first $computed $uses) (False False none LNil LNil))
                                     (service:judgments-only $ordinary))))
                      ($helpers (if (== $layer none) (str:concat (gslt:scope-steps $scope $items $checked) (gslt:step-guard $guard $items))
                                    (if $separate (gslt:scope-steps $scope $items True) "")))
                      ($entries (if $separate (service:enter $prefix $clauses) $clauses))
                      ($code (str:concat $helpers (gslt:inference-text (gslt:append $computed $entries))))
                      ($body (if $checked (str:concat (admit:header (language $name $types $terms $equations $rules) $items) $code) $code))
                      ($issuers (gslt:items-of-kind issue $items))
                      ($locals (gslt:items-of-kind local-context $items))
                      ($lang (gslt:open-prepared-language (language $name $types $terms $equations $rules))))
                 (gslt:finish-prepared-language $lang
                   (collapse
                     (case (gslt:present-equations $prefix $lang $terms $codes $equations $rules $scope $policy $issuers $locals $ports $items)
                       (((ProgramEntry $carriers $entry $lines $calls)
                         (focus:prepare (Services $scope $policy $issuers $prefix
                           (obligation:entry $entry $locals)) $lang $rules
                           (Code (gslt:format "(step one)\n(native-binder lam)\n{}{}" $carriers $body)
                                 (if (or (== $layer none) $separate) none (some (allowance:used $ports)))
                                 (+ (gslt:length $computed) (+ (gslt:length $entries) (if $separate 1 0)))
                                 (gslt:inference-text $lines) $codes)
                           (+ (gslt:length $lines) (if (== $layer none) (+ (if $guard 1 0) (if (== $scope none) 0 (if $checked 1 2))) 0)) 0 (gslt:dedup (gslt:append $uses $calls)) False LNil))
                        ($bad $bad))))))))))))
