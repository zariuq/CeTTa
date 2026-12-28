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
(= (gslt:framed-reactions $terms $bag LNil) True)
(= (gslt:framed-reactions $terms $bag (LCons $rule $rules))
   (case (space-program:classify-rewrite $terms $bag $rule)
     ((RWOther False)
      ($_ (gslt:framed-reactions $terms $bag $rules)))))

(= (gslt:compile-steps $lang (gvalue $items $exports $origins $collections $bare) $observations)
   (let* (((language $name $types $terms $equations $rules) $lang)
          ($bag (if (or (== $rules LNil) (not (== $observations LNil))) none
                    (space-program:select-bag $terms))))
     (case $bag
       (((Ok (SpaceBag $kind $world $element $head $unit))
         (let $names (gslt:judgment-names (gslt:declaration-bodies (gslt:declarations-of-kind judgment $items)))
           (if (and (gslt:membership-only $items $world $element $head $names)
                    (gslt:framed-reactions $terms (SpaceBag $kind $world $element $head $unit) $rules))
               (case (gslt:document-language by-kind $lang)
                 (((gslt:language $checked)
                   (case (space-program:compile-declared reflective $checked $items)
                     (((SpaceCompiled $shape $lines $text) (Compiled (gslt:length $lines) 0 $text))
                      ((SpaceRefused $code $part $why) (gslt:refused $why ($code $part))))))
                  ($bad $bad)))
               (gslt:compile-declarations $lang (gvalue $items $exports $origins $collections $bare) $observations))))
        ($other (gslt:compile-declarations $lang (gvalue $items $exports $origins $collections $bare) $observations))))))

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
   (case $p (((form (LCons (token "fresh") $_)) True) ($_ (gslt:opens-here $ps)))))
(= (gslt:input-arities LNil) LNil)
(= (gslt:input-arities (LCons (JudgmentPorts $j $_ $inputs $_2 $_3) $rest))
   (let (form (LCons (token $name) LNil)) (gslt:premise-call (form (LCons (token $j) LNil)))
     (LCons ($name (gslt:length $inputs)) (gslt:input-arities $rest))))

(= (gslt:scope-steps none $items) "")
(= (gslt:scope-steps (some $_) $items)
   (let $used (gslt:transform-rule-names $items)
     (gslt:format "(transform {} (take (goal $p $k)) (make (under (e. $p) $k)))\n(transform {} (take (return-values $a $b $k)) (tell (= $a $b)) (make (* $k)))\n"
       (gslt:written (gslt:unused-binder-name "Enter" $used)) (gslt:written (gslt:unused-binder-name "Return" $used)))))

; Pack e,x,... as k. k e x ... . Each component is obtained by applying
; the package to its projection. Keep the environment parameter alone
; when no name was added.
(= (gslt:projections $t $names LNil) LNil)
(= (gslt:projections $t $names (LCons $x $xs))
   (LCons (gslt:binary-form "@apply" (token $t) (gslt:close-names $names (token $x)))
          (gslt:projections $t $names $xs)))
(= (gslt:under (LCons $e LNil) $term) (gslt:binder-form $e $term))
(= (gslt:under (LCons $x (LCons $y $ys)) $term)
   (let $names (LCons $x (LCons $y $ys))
     (gslt:binder-form "env"
       (form (LCons (token "@apply") (LCons (gslt:close-names $names $term)
          (gslt:projections "env" $names (gslt:reverse $names))))))))
(= (gslt:package (LCons $e LNil)) (token $e))
(= (gslt:package (LCons $x (LCons $y $ys)))
   (gslt:binder-form "pick"
     (form (LCons (token "@apply") (LCons (token "pick")
       (gslt:tokens (gslt:reverse (LCons $x (LCons $y $ys)))))))))

; Constrain outputs on return. Unifying a requested answer before its
; premises run would ask the matcher to invert an arbitrary application.
(= (gslt:reply-fields $stem $env LNil) LNil)
(= (gslt:reply-fields $stem $env (LCons $_ $xs))
   (LCons (gslt:binary-form "@apply" (token (gslt:format "${}{}" $stem (gslt:length $xs))) $env)
          (gslt:reply-fields $stem $env $xs)))
(= (gslt:scope-site $arities $e $names $stem (form (LCons (token $j) $args)) $tail)
   (let* (((LCons $n LNil) (gslt:str-map-get $arities $j))
          (($inputs $outputs) (gslt:cut $n $args))
          ($given (gslt:focus-fields $e $inputs))
          ($slots (gslt:reply-fields $stem (token (if (== $names (LCons $e LNil)) $e "env")) $outputs))
          ($call (gslt:step-call (form (LCons (token $j) (gslt:append $given $slots)))))
          ($body (if (== $outputs LNil) $tail
                   (let* (($got (gslt:reply-fields $stem (gslt:package $names) $outputs))
                          ($want (gslt:focus-fields $e $outputs)))
                     (LCons (Return (gslt:close-names $names (form (LCons (token "values") $want)))
                                    (gslt:close-names $names (form (LCons (token "values") $got)))) $tail)))))
     (Body (Under (gslt:under $names $call)) $body)))

(= (gslt:scope-premises $arities $e $names $stem LNil $k) $k)
(= (gslt:scope-premises $arities $e $names $stem (LCons $p $ps) $k)
   (let* (($suffix (gslt:format "{}{}_" $stem (gslt:length $ps)))
          ($tail (gslt:scope-premises $arities $e $names $stem $ps $k)))
     (case $p
       (((form (LCons (token "fresh") (LCons (form (LCons (token $x) $_)) $inside)))
         (let $v (gslt:format "{}{}" $e (gslt:length $names))
           (gslt:scope-premises $arities $e (LCons $v $names) $suffix
             (gslt:local-fields (OpeningName $x $v) $inside) $tail)))
        ((form (LCons (token "check") (LCons (form (LCons (token "apart") (LCons $a (LCons $b LNil)))) LNil)))
         (let* (($lhs (gslt:close-names $names (gslt:focus-term $e $a)))
                ($rhs (gslt:close-names $names (gslt:focus-term $e $b))))
           (LCons (gslt:unary-form "check" (gslt:binary-form "apart" $lhs $rhs)) $tail)))
        ((form (LCons (token "prove") (LCons $sort (LCons $a (LCons (token $op) (LCons $b LNil))))))
         (case $op
           (("~>" (LCons (FocusCall $e $suffix $names $sort $a $b) $tail))
            ("=" (LCons (Return (gslt:close-names $names (gslt:focus-term $e $a))
                                 (gslt:close-names $names (gslt:focus-term $e $b))) $tail))
            ($_ (gslt:bad "a proof premise needs its path observation" $op)))))
        ((form (LCons (token "absent") (LCons (form (LCons (token $j) $args)) LNil)))
         (let (LCons $n LNil) (gslt:str-map-get $arities $j)
           (if (== (gslt:length $args) $n)
               (LCons (NoAnswer (gslt:under $names (gslt:step-call
                 (form (LCons (token $j) (gslt:focus-fields $e $args)))))) $tail)
               (gslt:bad "a negative call needs the declared input positions" $j))))
        ((form (LCons (token $j) $args))
         (if (gslt:member $j (gslt:tuple-list ("absent" "prove" "with" "each" "reset" "read")))
             (gslt:bad "a goal needs a scoped premise" $j)
             (let (Body $call $next) (gslt:scope-site $arities $e $names $suffix $p $tail)
               (LCons $call $next))))))))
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

(= (gslt:close-goal $arities $formals $head $calls)
   (let* (($tokens (gslt:step-tokens $head (gslt:step-tokens (form $calls) LNil)))
          ($e (gslt:local-prefix "scope" $tokens))
          ($stem (gslt:local-prefix "value_" $formals))
          ($names (LCons $e LNil))
          ((MatchInputs $match $got $want) (gslt:goal-inputs $arities $stem $head))
          ((Body $pattern $reply) (gslt:scope-site $arities $e $names (str:concat $stem "result_") $match LNil))
          ($next (gslt:scope-premises $arities $e $names $stem $calls $reply)))
     (Body $pattern (gslt:compare-inputs $e $got $want $next))))

(= (gslt:emit-goals $layer $scope LNil) LNil)
(= (gslt:emit-goals $layer $scope (LCons (GoalClause $name $formals $head $calls) $rest))
   (let (Body $pattern $ps) (case $scope
           ((none (Body $head $calls))
            ((some $arities) (gslt:close-goal $arities $formals $head $calls))))
     (let (form (LCons (token $key) $_)) $head
       (gslt:goal-transform $layer $key $name $formals $pattern $ps (gslt:emit-goals $layer $scope $rest)))))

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
(= (gslt:search-layer $items $ordinary)
   (case (gslt:negative-roots $ordinary)
     ((LNil none)
      ($roots (let* (($edges (gslt:str-map-build (gslt:asked-edges $ordinary LNil)))
                     ($live (gslt:leads-to $edges $roots LNil)))
                (Search (gslt:local-prefix "search." (gslt:transform-rule-names $items))
                        $roots (gslt:str-map-build (gslt:observed-keys $live))))))))
(= (gslt:goal-labels LNil) LNil)
(= (gslt:goal-labels (LCons (GoalClause $name $formals (form (LCons (token $j) $args)) $ps) $rest))
   (LCons ($j $name) (gslt:goal-labels $rest)))
(= (gslt:alternatives LNil) "stop")
(= (gslt:alternatives (LCons $name $more))
   (gslt:format "(alt {} {})" (repr $name) (gslt:alternatives $more)))
(= (gslt:generic-arguments $i LNil) "")
(= (gslt:generic-arguments $i (LCons $_ $rest))
   (gslt:format " (@apply $arg{} e){}" $i (gslt:generic-arguments (+ $i 1) $rest)))
(= (gslt:branch-sites $search $labels LNil) LNil)
(= (gslt:branch-sites (Search $prefix $roots $live) $labels (LCons (JudgmentPorts $j $_ $in $out $_2) $rest))
   (let* (((form (LCons (token $key) LNil)) (gslt:premise-call (form (LCons (token $j) LNil))))
          ((form (LCons (token $op) LNil)) (gslt:step-call (form (LCons (token $key) LNil))))
          ($args (gslt:generic-arguments 0 $in))
          ($outputs (gslt:generic-arguments (gslt:length $in) $out))
          ($inputs (gslt:format "(e. ({}{}))" $op $args))
          ($all (gslt:format "(e. ({}{}{}))" $op $args $outputs))
          ($ways (gslt:alternatives (gslt:str-map-get $labels $key)))
          ($ask (gslt:format "(transform {} (take (restart (root {} $c $k) $rp $s)) (make (run (scan (root {} $c $k) (z. z) $rp $s) (under {} (@ (found))))))"
                  (gslt:written (gslt:format "{}ask.{}" $prefix $j)) $inputs $inputs $all))
          ($choose (gslt:format "(transform {} (take (run (scan $r $p end $s) (under {} $k))) (make (pick {} $r $p $s (under {} $k))))"
                     (gslt:written (gslt:format "{}offer.{}" $prefix $j)) $all $ways $all)))
     (let $tail (gslt:branch-sites (Search $prefix $roots $live) $labels $rest)
       (if (== (gslt:str-map-get $live $key) LNil) $tail
           (let $offer (LCons (token $choose) $tail)
             (if (gslt:member $j $roots) (LCons (token $ask) $offer) $offer))))))

; A path is a list of clause choices. A prefix is a function that prepends
; those choices to its argument. Only the original closed inputs and paths
; survive a failed attempt. Reopening its root creates new answer variables.
; A mismatch at the head has bound nothing. Jump directly to the next
; candidate with the same request and no replay.
; The receiver waits for those inputs to close, independently of the caller's
; open continuation. A successful child defeats the negative premise.
(= (gslt:search-steps $prefix $tail)
   (gslt:step-lines $prefix (gslt:tuple-list (
     ("start" "(take (goal $p $k)) (make (run normal (under (e. $p) (@ (done $k)))))")
     ("done" "(take (run normal (done $k))) (make (* $k))")
     ("forward" "(take (run normal (under $p $k))) (make (try $which normal direct (under $p $k)))")
     ("bind" "(take (run $c (return-values $a $b $k))) (tell (= $a $b)) (make (run $c (* $k)))")
     ("clash" "(take (run (scan $r $p end $s) (return-values $a $b $k))) (check (/= $a $b)) (make (failed (scan $r $p end $s)))")
     ("separate" "(take (run $c (require-apart $a $b $k))) (check (/= $a $b)) (make (run $c (* $k)))")
     ("together" "(take (run $c (require-apart $a $b $k))) (tell (= $a $b)) (make (failed $c))")
     ("begin" "(take (run $c (no-answer $p $k))) (fresh $tag) (make (waiting $tag $c $k) (await (context. (next. (clauses (take (waiting $tag context next)) (make (restart (root $p context next) end nil)))))))")
     ("next" "(take (run (scan $r $p (chosen $t $more) $s) (under $a $k))) (make (try $t (scan $r (x. (@apply $p (chosen $t x))) $more $s) direct (under $a $k)))")
     ("retry" "(take (run (scan $r $p (others $ts) $s) (under $a $k))) (make (pick $ts $r $p $s (under $a $k)))")
     ("last" "(take (pick (alt $t stop) $r $p $s $q)) (make (try $t (scan $r (x. (@apply $p (chosen $t x))) end $s) (jump (q. (pick stop $r $p $s q))) $q))")
     ("more" "(take (pick (alt $t (alt $u $ts)) $r $p $s $q)) (make (try $t (scan $r (x. (@apply $p (chosen $t x))) end (push (@apply $p (others (alt $u $ts))) $s)) (jump (q. (pick (alt $u $ts) $r $p $s q))) $q))")
     ("none" "(take (pick stop $r $p $s $q)) (make (failed (scan $r $p end $s)))")
     ("resume" "(take (failed (scan $r $p end (push $rp $s)))) (make (restart $r $rp $s))")
     ("empty" "(take (failed (scan (root $g $c $k) $p end nil))) (make (run $c (* $k)))")
     ("found" "(take (run (scan (root $g $c $k) $p end $s) (found))) (make (failed $c))")
   )) $tail))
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
(= (gslt:goal-transform $layer $key $name $formals $head $calls $rest)
   (case (gslt:bad-in ($head $calls))
     (((some $bad) $bad)
      (none
       (let* (($next (gslt:unused-binder-name "resume" $formals))
              ($k (gslt:transform-variable inference right LNil LNil $next))
              ($input (gslt:request $head $k))
              ($label (token (repr $name))))
         (case $layer
           ((none (LCons (gslt:goal-rule $label $input (gslt:goal-body $calls $k)) $rest))
            ((Search $prefix $_roots $live)
             (let* (($local (gslt:local-prefix "observer" $formals))
                    ($frame (gslt:transform-variable inference right LNil LNil $local))
                    ($skip (gslt:transform-variable inference right LNil LNil (str:concat $local "skip")))
                    ($take (form (LCons (token "try") (LCons $label (LCons $frame (LCons $skip (LCons $input LNil)))))))
                    ($result (gslt:unary-form "*" (gslt:goal-chain $calls $k)))
                    ($make (gslt:unary-form "make" (gslt:binary-form "run" $frame $result)))
                    ($tail (if (== (gslt:str-map-get $live $key) LNil) $rest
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
(= (gslt:goal-chain (LCons (FocusCall $e $slot $names $sort $a $b) $rest) $k)
   (gslt:contraction $e $slot $names $sort $a $b (gslt:goal-chain $rest $k)))
(= (gslt:goal-chain (LCons (Under $term) $rest) $k)
   (gslt:unary-form "@" (gslt:request (Under $term) (gslt:goal-chain $rest $k))))
(= (gslt:goal-chain (LCons (Return $a $b) $rest) $k)
   (gslt:unary-form "@" (gslt:ternary-form "return-values" $a $b
                          (gslt:goal-chain $rest $k))))
(= (gslt:goal-chain (LCons (NoAnswer $p) $rest) $k)
   (gslt:unary-form "@" (gslt:binary-form "no-answer" $p (gslt:goal-chain $rest $k))))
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

(= (gslt:step-typing $known LNil $scope $guard) (Ok $guard))
(= (gslt:step-typing $known (LCons (dinference $name $ctx $ps $head) $rest) $scope $guard)
   (case (space-program:check-ctx-sorts $known $name $ctx)
     (((Err (SpaceRefused $code $detail $message))
       (gslt:refused "the inference requires evidence of an inhabited sort" $detail))
      ((Ok $_) (gslt:step-typing $known $rest $scope
                 (or $guard (or (not (== (condition:absences $ps) LNil))
                   (and (or (not (== $scope none)) (> (gslt:length $ps) 1)) (gslt:has-apart $ps)))))))))

(= (gslt:step-guard False $items) "")
(= (gslt:step-guard True $items)
   (gslt:format "(transform {} (take (require-apart $a $b $k)) (check (/= $a $b)) (make (* $k)))\n"
     (gslt:written (gslt:unused-binder-name "Apart" (gslt:transform-rule-names $items)))))

; A computed single-step judgment is a caller of the same focus as a
; constructor context. The caller regains its continuation and checks
; its requested result only when the child returns.
(= (gslt:step-ports $prefix $layer LNil) LNil)
(= (gslt:step-ports $prefix $layer (LCons (JudgmentPorts $name $types $inputs $outputs $observation) $rest))
   (let $tail (gslt:step-ports $prefix $layer $rest)
     (case ($observation $inputs $outputs (gslt:port-types $types))
       (((ordinary $_ $_1 $_2) $tail)
        (("~>" (LCons 0 LNil) (LCons 1 LNil) (LCons $sort (LCons $result LNil)))
         (if (== $sort $result)
             (let* (((form (LCons (token $op) LNil)) (gslt:step-call
                       (gslt:premise-call (form (LCons (token $name) LNil)))))
                    ($call (gslt:format "(under (e. ({} (@apply $t e) (@apply $out e))) $k)" $op))
                    ($ask (if (== $layer none) $call (gslt:format "(try $which normal direct {})" $call)))
                    ($bind "(return-values $out r $k)")
                    ($reply (if (== $layer none) $bind (gslt:format "(run normal {})" $bind))))
               (LCons (token (gslt:format "(transform {} (take {}) (make (focus {} $t (r. (@ {})))))"
                 (repr (gslt:format "{}step.{}" $prefix $name)) $ask (gslt:transform-type $sort) $reply)) $tail))
             (gslt:bad "a single focus must preserve the observation sort" $name)))
        ($_ (gslt:bad "a goal needs its declared observation" $name))))))

; The observer supplies a continuation to the same focus as an enclosing
; context. Each visit either reaches the requested value or asks for one
; more contraction. The ordinary space budget bounds cyclic searches.
(= (gslt:outgoing $sort $term)
   (gslt:format "(focus {} (e. {}) (r. (@ (answer (@apply r unit)))))" $sort $term))
(= (gslt:check-endpoint "=" $sort $a $b)
   (gslt:format "(await (check (= {} {})) (make (answer {})))" $a $b $b))
(= (gslt:check-endpoint "~>" $sort $a $b)
   (gslt:format "(focus {} (e. {}) (r. (@ (await (check (= (@apply r unit) {})) (make (answer {}))))))"
     $sort $a $b $b))
(= (gslt:check-endpoint "~>*" $sort $a $b)
   (gslt:format "(visit {})\n(whenever (take (visit $here)) (check (/= $here {})) (make (focus {} (e. $here) (r. (@ (visit (@apply r unit)))))))\n(await (take (visit {})) (make (answer {})))"
     $a $b $sort $b $b))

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
         (((gslt:bad $reason $detail) (gslt:refused $reason $detail))
          ($extra (Presentation $lang (gvalue (gslt:append $extra $items) $exports $origins $collections $bare))))))
      ($bad $bad))))

; A contraction returns a quoted continuation. Each premise either
; supplies an input to the next one or asks another focus for its
; reduct. The equations on return stay under the surrounding binders.
(= (gslt:focus-premises $env LNil $k) $k)
(= (gslt:focus-premises (Focused $scope $layer $issuers $e $stem) (LCons $p $ps) $k)
   (let* (($env (Focused $scope $layer $issuers $e $stem))
          ($next (gslt:focus-premises $env $ps $k))
          ($slot (gslt:format "{}{}_" $stem (gslt:length $ps))))
     (case $p
       (((form (LCons (token "relation") (LCons (token $label) (LCons $_ $args))))
         (let $j (parse $label)
           (if (gslt:member $j $issuers) $next
               (gslt:focus-judgment $scope $layer $e $slot $j $args $next))))
        ((form (LCons (token "fresh") (LCons $_ (LCons $name (LCons $term LNil)))))
         (support:test $e $name $term $next))
        ((form (LCons (token "each") (LCons $_ (LCons $value (LCons $body LNil)))))
         (support:each $e $value $body $next))
        ((form (LCons (token "scope") (LCons (form (LCons (token "sorts") $sorts)) (LCons $body LNil))))
         (gslt:focus-step $e $slot $sorts (LCons $e LNil) $body $next))
        ($_ (gslt:focus-step $e $slot LNil (LCons $e LNil) $p $next))))))

; A step below binders passes one environment to its child. Unpack
; the reply before unifying so an outer variable cannot capture a local.
(= (gslt:focus-step $e $slot (LCons $s $ss) $names (form (LCons (token $label) (LCons $body LNil))) $next)
   (let $x (str:char-slice $label 0 (- (str:char-length $label) 1))
     (gslt:focus-step $e $slot $ss (LCons $x $names) $body $next)))
(= (gslt:focus-step $e $slot LNil $names $p $next)
   (case $p
     (((form (LCons (token "step") (LCons $sort (LCons $from (LCons $to LNil)))))
       (gslt:contraction $e $slot $names $sort $from $to $next))
      ($_ (gslt:bad "a focus needs a scoped premise" $p)))))
(= (gslt:contraction $e $slot $names $sort $from $to $next)
       (let* (($subject (gslt:under $names (gslt:focus-term $e $from)))
              ($wanted (gslt:close-names $names (gslt:focus-term $e $to)))
              ($got (if (== $names (LCons $e LNil)) (token $slot)
                      (gslt:close-names $names
                         (gslt:binary-form "@apply" (token $slot) (gslt:package $names)))))
              ($reply (gslt:ternary-form "return-values" $wanted $got $next)))
         (gslt:unary-form "@" (gslt:ternary-form "focus" $sort $subject
           (gslt:binder-form $slot (gslt:unary-form "@" $reply))))))

(= (gslt:focus-judgment none $layer $e $slot $j $args $next)
   (gslt:bad "a relation requires a declared judgment or provider" $j))
(= (gslt:focus-judgment (some $arities) $layer $e $slot $j $args $next)
   (let* (($call (gslt:premise-call (form (LCons (token $j) $args))))
          ((form (LCons (token $key) $_)) $call))
     (case (gslt:str-map-get $arities $key)
       ((LNil (gslt:bad "a relation requires a declared judgment or provider" $j))
        ((LCons $n LNil)
         (let* (((Body $question $bind) (gslt:scope-site $arities $e (LCons $e LNil) $slot $call LNil))
                ($continuation (if (== $layer none) $next
                    (gslt:unary-form "@" (gslt:unary-form "done" $next))))
                ($action (gslt:goal-chain (LCons $question $bind) $continuation)))
           (case $layer
             ((none $action)
              ((Search $_ $_1 $_2) (gslt:unary-form "@" (gslt:binary-form "run" (token "normal")
                 (gslt:unary-form "*" $action))))))))))))

(= (gslt:strip-variables LNil) LNil)
(= (gslt:strip-variables (LCons $x $xs))
   (LCons (if (str:starts-with $x "$") (str:char-slice $x 1 (str:char-length $x)) $x)
     (gslt:strip-variables $xs)))

; Issue at the firing, with no free occurrence in the redex. The world
; and the opened body are ordinary source terms. The output is rigid,
; so it is constant over the surrounding scope.
(= (gslt:focus-issues (Focused $scope $layer $issuers $e $stem) $tokens LNil $right $all $k $claimed)
   (let* (($result (gslt:binder-form $e (gslt:focus-term $e $right)))
          ($return (gslt:binary-form "@apply" (token $k) $result)))
     (Issued LNil (gslt:focus-premises (Focused $scope $layer $issuers $e $stem) $all $return))))
(= (gslt:focus-issues (Focused $scope $layer $issuers $e $stem) $tokens (LCons $p $ps) $right $all $k $claimed)
   (let $env (Focused $scope $layer $issuers $e $stem)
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
          ($left (gslt:binder-form $e (gslt:focus-term $e $from)))
          ($env (Focused $scope $layer $issuers $e $stem))
          ($issued (gslt:focus-issues $env $leftNames $goals $to $goals $k LNil)))
     (case $issued
       (((Issued $checks $next)
           (case (gslt:bad-in $next)
             (((some $bad) $bad)
              (none
               (let* (($take (gslt:ternary-form $entry (token $sort) $left (token $k)))
                      ($out (gslt:unary-form "make" (gslt:unary-form "*" $next)))
                      ($body (gslt:proper-descent $lang $from $to $goals (LCons $out LNil)))
                      ($rule (gslt:goal-rule (token (repr $name)) $take (gslt:append $checks $body))))
                 (gslt:format "{}\n" (gslt:transform-text $rule)))))))
        ($bad $bad)))))

; Entering a binder extends the environment by one name. A pair is
; the function that feeds its two components to a chosen projection.
; Rebuilding the constructor closes the same name around the result.
(= (gslt:focus-port none (tbase $sort))
   (Port (repr $sort) "(@apply $part e)" "$part" "(@apply result e)"))
(= (gslt:focus-port (some $domain) (tarrow $domain (tbase $sort)))
   (Port (repr $sort) "(v. (@apply $part e v))"
     "(pair. (@apply $part (@apply pair (p. (q. p))) (@apply pair (p. (q. q)))))"
     "(v. (@apply result (k. (@apply k e v))))"))
(= (gslt:focus-fields-at LNil $i $port $hole) "")
(= (gslt:focus-fields-at (LCons $_ $rest) $i $port $hole)
   (gslt:format " {}{}" (if (== $i $port) $hole (gslt:format "(@apply $field{} e)" $i))
     (gslt:focus-fields-at $rest (+ 1 $i) $port $hole)))
(= (gslt:focus-shell $head $params $i $hole)
   (gslt:format "(e. ({}{}))" $head (gslt:focus-fields-at $params 0 $i $hole)))
(= (gslt:focus-context $entry $lang $name (ContextPort $head $i $opening))
   (case (gslt:find-rule (parse $head) (gslt:language-term-index $lang))
     (((some (grule $label $result $params none $notation))
       (let* (((some $param) (gslt:nth $params $i))
              ((some $type) (gslt:parameter-type $param)))
         (case (gslt:focus-port $opening $type)
           (((Port $sort $pattern $child $returned)
             (gslt:format "(transform {} (take ({} {} {} $resume)) (make (focus {} {} (result. (@ (* (@apply $resume {})))))))\n"
               (repr $name) $entry (repr $result) (gslt:focus-shell $head $params $i $pattern)
               $sort $child (gslt:focus-shell $head $params $i $returned)))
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
   (if (str:starts-with $head "(HashBag ")
       (let ($kind $element) (parse $head)
         (Carrier $head (repr $element) ""))
       (case (gslt:find-rule (parse $head) (gslt:language-term-index $lang))
         (((some (grule $label $result (LCons (psimple $field (tcoll bag (tbase $element))) LNil) $algebra $_))
           (Carrier (repr $result) (repr $element)
             (gslt:proper-cut True (gslt:transform-type (tcoll bag (tbase $element))) $part $tail $algebra)))
          ($_ (gslt:bad "a collection context needs its element sort" $head))))))
(= (gslt:focus-member $entry $lang $name $head)
   (case (gslt:member-carrier $lang $head "$part" "$tail")
     (((Carrier $outside $inside $guards)
       (gslt:format "(transform {} (take ({} {} (e. ({} (@apply $part e) (@rest (@apply $tail e)))) $resume)){} (make (focus {} $part (result. (@ (* (@apply $resume (e. ({} (@apply result e) (@rest (@apply $tail e)))))))))))\n"
         (repr $name) $entry $outside $head $guards $inside $head))
      ($bad $bad))))

(= (gslt:focus-case $entry $services $lang $name $reading)
   (case $reading
     (((ContextPort $head "each" none) (gslt:focus-member $entry $lang $name $head))
      ((ContextPort $head $n $binding) (gslt:focus-context $entry $lang $name $reading))
      ((Instance $_ $_1 $_2 $_3 $_4) (gslt:focus-root $lang $services $name $reading))
      ($bad $bad))))

(= (gslt:focus-cases $services $lang $name $n LNil) "")
(= (gslt:focus-cases (Services $scope $layer $issuers $prefix $entry) $lang $name $n (LCons $one $rest))
   (let* (($services (Services $scope $layer $issuers $prefix $entry))
          ($label (if (== $n 0) $name (gslt:format "{}{}.{}" $prefix $n $name)))
          ($line (gslt:focus-case $entry $services $lang $label $one)))
     (case $line
       (((gslt:bad $why $where) (gslt:bad $why $where))
        ($text (case (gslt:focus-cases $services $lang $name (+ $n 1) $rest)
                 (((gslt:bad $why $where) (gslt:bad $why $where))
                  ($tail (str:concat $text $tail)))))))))
(= (gslt:focus-declaration $services $lang (rewrite $name $types $ps $l $r $binding) (Readings $frames $cases))
   (if (== ($frames $cases) (LNil LNil))
       (gslt:missing-formation (rewrite $name $types $ps $l $r $binding))
       (case (gslt:bad-in ($frames $cases))
         (((some $bad) $bad)
          (none (gslt:focus-cases $services $lang $name 0 (gslt:append $frames $cases)))))))

(= (gslt:asks-step LNil) False)
(= (gslt:asks-step (LCons $p $ps))
   (case $p
     (((form (LCons (token "step") $_)) True)
      ((form (LCons (token "scope") $_)) True)
      ($_ (gslt:asks-step $ps)))))
(= (gslt:needs-support LNil) False)
(= (gslt:needs-support (LCons (Instance $_ $_1 $_2 $calls $_3) $rest))
   (or (gslt:member "fresh" (gslt:step-tokens (form $calls) LNil)) (gslt:needs-support $rest)))
(= (gslt:needs-return LNil) False)
(= (gslt:needs-return (LCons (Instance $_ $_1 $_2 $calls $_3) $rest))
   (or (gslt:asks-step $calls) (gslt:needs-return $rest)))

(= (gslt:focus-rules (Services $scope $layer $issuers $prefix $entry) $lang LNil $body $roots $frames $returns $tests)
   (let* (($extra (if $tests (support:rules $prefix (gslt:language-terms $lang)) LNil))
          ($lines (if (and $returns (or (== $scope none) (not (== $layer none))))
                    (gslt:step-lines $prefix (LCons ("Return" "(take (return-values $a $b $k)) (tell (= $a $b)) (make (* $k))") LNil) $extra)
                    $extra)))
     (Compiled (+ (gslt:length $lines) $roots) $frames (str:concat $body (gslt:inference-text $lines)))))
(= (gslt:focus-rules $services $lang (LCons (rewrite $name $types $ps $l $r $binding) $rest) $body $roots $frames $returns $tests)
   (let* (($rule (rewrite $name $types $ps $l $r $binding))
          ($reading (gslt:rewrite-readings $lang $rule))
          ($line (gslt:focus-declaration $services $lang $rule $reading)))
     (case $line
       (((gslt:bad $why $where) (gslt:refused $why $where))
        ($text (let (Readings $ports $cases) $reading
                 (gslt:focus-rules $services $lang $rest (str:concat $body $text)
                   (+ $roots (gslt:length $cases)) (+ $frames (gslt:length $ports))
                   (or $returns (gslt:needs-return $cases)) (or $tests (gslt:needs-support $cases)))))))))

; A cancellation C(D(x)) = x is a directed construction law. Use
; the same disjoint-sort retraction check as the space presentation.
(= (gslt:emit-retractions LNil) "")
(= (gslt:emit-retractions (LCons (SpaceTwin $name $outerSort $innerSort $outer $inner) $rest))
   (gslt:format "(normal-cancel ({} ({} $x)) $x)\n{}"
     (repr $outer) (repr $inner) (gslt:emit-retractions $rest)))
(= (gslt:step-algebras $lang $terms LNil)
   (gslt:transform-algebras (gslt:language-term-index $lang) $terms ""))
(= (gslt:step-algebras $lang $terms (LCons $first $rest))
   (case (space-program:select-bag $terms)
     (((Ok (SpaceBag $kind $world $element $head $unit))
       (let* (($eqs (LCons $first $rest))
              ($index (gslt:language-term-index $lang))
              ($twins (space-program:collect-twins $index $world $element $eqs)))
         (if (== (gslt:length $twins) (gslt:length $eqs))
             (case (space-program:check-unique-twin-sorts LNil $twins)
               (((Ok unit) (gslt:transform-algebras $index $terms (gslt:emit-retractions $twins)))
                ((Err (SpaceRefused $code $part $why)) (gslt:refused $why ($code $part)))))
             (gslt:refused "the equations need a compatible presentation" $eqs))))
      ($_ (gslt:refused "the equations need a carrier or a conversion judgment" $first)))))

(= (gslt:present-equations $prefix $lang $terms $equations $ordinary)
   (case (gslt:step-algebras $lang $terms $equations)
     (((Algebras $text) (ProgramEntry $text "focus" LNil))
      ($diagnostic
       (let $laws (normalize:read $lang (gslt:declaration-bodies $ordinary) $equations)
         (case (gslt:bad-in $laws)
           (((some (gslt:bad $why $where)) (gslt:refused $why $where))
            (none
             (let $heads (normalize:heads $laws)
               (if (or (== $laws LNil) (not (== $heads (gslt:dedup $heads)))) $diagnostic
                   (case (gslt:step-algebras $lang $terms LNil)
                     (((Algebras $text) (ProgramEntry $text "redex" (normalize:lines $prefix $terms $laws)))
                      ($bad $bad)))))))))))))

(= (gslt:step-program $lang $formations $ports $goals $laws $items $ordinary)
   (let* (($layer (gslt:search-layer $items (gslt:declaration-bodies $ordinary)))
          ((language $_ $_1 $_2 $_3 $rules) $lang)
          ($scope (if (or (and (not (== $rules LNil)) (not (== $ports LNil)))
                          (or (not (== $layer none)) (gslt:opens-in $goals)))
                      (some (gslt:str-map-build (gslt:input-arities $ports))) none))
          ($clauses (gslt:emit-goals $layer $scope $goals)))
     (case (gslt:bad-in $clauses)
       (((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
        (none (let $body (case $layer
                ((none $clauses)
                 ((Search $prefix $_a $_b) (gslt:append (gslt:search-steps $prefix
                   (gslt:branch-sites $layer (gslt:str-map-build (gslt:goal-labels $goals)) $ports)) $clauses))))
                (gslt:assemble-program $lang $formations $ports $body $laws $items $ordinary $scope $layer)))))))

(= (gslt:assemble-program (language $name $types $terms $equations $rules) $formations $ports $clauses $laws $items $ordinary $scope $layer)
   (let* (($prefix (gslt:local-prefix "reading." (gslt:transform-rule-names $items)))
          ($computed (gslt:step-ports $prefix $layer $ports)))
     (case (gslt:bad-in $computed)
       (((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
        (none
       (if (== ($formations $laws) (LNil LNil))
           (case (gslt:step-typing (if (== $ordinary LNil) LNil (space-program:inhabited-sorts $terms))
                                  (gslt:declaration-bodies $ordinary) $scope False)
             (((Ok $guard)
               (let* (($helpers (if (== $layer none) (str:concat (gslt:scope-steps $scope $items) (gslt:step-guard $guard $items)) ""))
                      ($body (str:concat $helpers (gslt:inference-text (gslt:append $computed $clauses))))
                      ($issuers (gslt:items-of-kind issue $items))
                      ($lang (gslt:open-prepared-language (language $name $types $terms $equations $rules))))
                 (gslt:finish-prepared-language $lang
                   (collapse
                     (case (gslt:present-equations $prefix $lang $terms $equations $ordinary)
                       (((ProgramEntry $carriers $entry $lines)
                         (gslt:focus-rules (Services $scope $layer $issuers $prefix $entry) $lang $rules
                           (gslt:format "(step one)\n(native-binder lam)\n{}{}{}" $carriers $body (gslt:inference-text $lines))
                           (+ (+ (gslt:length $lines) (+ (gslt:length $computed) (gslt:length $clauses))) (if (== $layer none) (+ (if $guard 1 0) (if (== $scope none) 0 2)) 0)) 0 False False))
                        ($bad $bad)))))))
              ($bad $bad)))
           (gslt:refused "a step program needs the other declarations of this theory" $name)))))))
