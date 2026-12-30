; A free-name query reads explicit (Free SORT) leaves. Closing a
; schematic binder with a new nullary term does not add a free name.
(= (support:arguments-for $except LNil) LNil)
(= (support:arguments-for $except (LCons $x $xs))
   (LCons (if (== $except (some $x)) (token $x) (token "(bound)"))
          (support:arguments-for $except $xs)))
(= (support:close $e $names $except $value)
   (let* (($body (gslt:close-names $names (gslt:focus-term $e $value)))
          ((LCons $e $locals) (gslt:reverse $names))
          ($args (LCons (frame:closed) (support:arguments-for $except $locals))))
     (form (LCons (token "@apply") (LCons $body $args)))))

; A local name is tested by abstracting over just that name and
; matching a constant function. Its spelling is never inspected.
(= (support:scoped $e $names $name $term $k)
   (let* (($body (support:close $e $names none $term))
          ($query (case $name
             (((form (LCons (token "literal-name") (LCons $letter LNil)))
               (gslt:ternary-form "without" $letter $body $k))
              ((token $letter)
               (if (gslt:member $letter $names)
                   (gslt:binary-form "independent" (gslt:binder-form $letter
                     (support:close $e $names (some $letter) $term)) $k)
                   (gslt:ternary-form "apart-from" (support:close $e $names none $name) $body $k)))
              ($_ (gslt:ternary-form "apart-from" (support:close $e $names none $name) $body $k))))))
     (gslt:unary-form "@" $query)))

(= (support:arguments $n)
   (if (== $n 0) "" (gslt:format " $a{}{}" $n (support:arguments (- $n 1)))))
(= (support:visits $n)
   (if (== $n 0) "$k" (gslt:format "(@ (without $n $a{} {}))" $n (support:visits (- $n 1)))))
(= (support:fixed $label $arity)
   (gslt:format "(take (without $n ($h{}) $k)) (check (= $h {})) (make (* {}))"
     (support:arguments $arity) $label (support:visits $arity)))

; A locally bound function can be applied to as many arguments as
; its telescope permits. Closing the function leaves a neutral head,
; whose operands still have to pass the support test.
(= (support:arity $type)
   (case $type
     (((tarrow $a $b) (gslt:max (gslt:telescope-depth $a) (gslt:max (support:arity $a) (support:arity $b))))
      ((tpi $_ $a $b) (support:arity (tarrow $a $b)))
      ((tcoll $_1 $t) (support:arity $t))
      ((tmulti $t) (support:arity $t))
      ($other 0))))
(= (support:field-arity LNil) 0)
(= (support:field-arity (LCons $field $more))
   (let (some $type) (gslt:parameter-type $field)
     (gslt:max (support:arity $type) (support:field-arity $more))))
(= (support:bound-arity LNil) 0)
(= (support:bound-arity (LCons (grule $_ $_1 $ps $_2 $_3) $more))
   (gslt:max (support:field-arity $ps) (support:bound-arity $more)))
(= (support:applications $arity $tail)
   (if (== $arity 0) $tail
       (let $body (gslt:format "(take (without $n (@apply (bound){}) $k)) (make (* {}))"
                    (support:arguments $arity) (support:visits $arity))
         (LCons ((gslt:format "arguments.{}" $arity) $body)
           (support:applications (- $arity 1) $tail)))))

; Collection tails always have the structural sort, including when a
; named homogeneous carrier collapses to a singleton or its unit.
(= (support:collection $head $label $guard $empty)
   (let $one (gslt:format "(take (without $n ({} $part (@rest $tail)) $k)){} (make (without $n $part (@ (without $n $tail $k))))"
                          $head $guard)
     (LCons ((str:concat "member." $label) $one)
       (if $empty
           (LCons ((str:concat "empty." $label) (gslt:format "(take (without $n ({}) $k)) (make (* $k))" $head)) LNil)
           LNil))))
(= (support:rules $prefix $terms)
   (gslt:step-lines (str:concat $prefix "support.")
     (gslt:append (gslt:tuple-list (
       ("independent" "(take (independent (x. $v) $k)) (make (* $k))")
       ("start" "(take (apart-from ((Free $type) $n) $t $k)) (make (without $n $t $k))")
       ("different" "(take (without $n ((Free $sort) $x) $k)) (absent (support-parameter $n)) (absent (support-parameter $x)) (check (/= $n $x)) (make (* $k))")
       ("open" "(take (without $n (x. (@apply $p x)) $k)) (make (without $n (@apply $p (bound)) $k))")
       ("local" "(take (without $n (bound) $k)) (make (* $k))")
     )) (support:applications (support:bound-arity $terms)
           (gslt:dedup (gslt:fold-rules support:fixed support:collection False $terms)))) LNil))
