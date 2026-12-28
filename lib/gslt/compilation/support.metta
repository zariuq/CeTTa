; A free-name test reads explicit (Free SORT) leaves.
; No corresponding rule is needed for weakening at a lexical binder.
; A scope is inspected by applying its body to a closed nullary term
; outside the guest constructor alphabet. That term has empty support.
(= (support:closed $e $value)
   (gslt:binary-form "@apply" (gslt:binder-form $e (gslt:focus-term $e $value))
     (token "(bound)")))
(= (support:test $e $name $term $k)
   (let* (($body (support:closed $e $term))
          ($query (case $name
             (((form (LCons (token "literal-name") (LCons $letter LNil)))
               (gslt:ternary-form "without" $letter $body $k))
              ($_ (gslt:ternary-form "apart-from" (support:closed $e $name) $body $k))))))
     (gslt:unary-form "@" $query)))

; In a universal premise x # member, x is fixed across all members.
; The support of their collection is exactly the union of their supports.
(= (support:each $e $value $body $next)
   (case $body
     (((form (LCons (token $label) (LCons
         (form (LCons (token "fresh") (LCons $type (LCons $name (LCons (token $x) LNil))))) LNil)))
       (if (and (== $label (str:concat $x ".")) (not (gslt:member $x (gslt:step-tokens $name LNil))))
           (support:test $e $name $value $next)
           (gslt:bad "a pointwise name test needs an independent name" $body)))
      ($_ (gslt:bad "the universal premise needs a member continuation" $body)))))

(= (support:arguments $n)
   (if (== $n 0) "" (gslt:format " $a{}{}" $n (support:arguments (- $n 1)))))
(= (support:visits $n)
   (if (== $n 0) "$k" (gslt:format "(@ (without $n $a{} {}))" $n (support:visits (- $n 1)))))
(= (support:fixed $label $arity)
   (gslt:format "(take (without $n ($h{}) $k)) (check (= $h {})) (make (* {}))"
     (support:arguments $arity) $label (support:visits $arity)))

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
       ("start" "(take (apart-from ((Free $type) $n) $t $k)) (make (without $n $t $k))")
       ("different" "(take (without $n ((Free $sort) $x) $k)) (check (/= $n $x)) (make (* $k))")
       ("open" "(take (without $n (x. (@apply $p x)) $k)) (make (without $n (@apply $p (bound)) $k))")
       ("local" "(take (without $n (bound) $k)) (make (* $k))")
     )) (gslt:dedup (gslt:fold-rules support:fixed support:collection False $terms))) LNil))
