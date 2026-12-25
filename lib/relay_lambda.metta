!(import-as! &self inference il)

; Root beta contraction is the only permitted step. A Path records
; one or more contractions. The operational program proposes all
; three arguments; the explicit substitution side condition checks
; even a proposed target supplied in the claim.
(= (beta-theory)
   (quote (Theory (("Lam" 1) (App 2) (a 0) (b 0) (y 0))
            ((Step 2) (Path 2))
            ((Rule beta ((body 1) (arg 0) (out 0)) ()
                 (Step (App (fn x (Meta body)) (Meta arg)) (Meta out))
                 ((GExplicitSubstitution 0 0 1 2)))
             (Rule single ((x 0) (y 0)) ((Step (Meta x) (Meta y)))
                 (Path (Meta x) (Meta y)) ())
             (Rule more ((x 0) (y 0) (z 0)) ((Step (Meta x) (Meta y)) (Path (Meta y) (Meta z)))
                 (Path (Meta x) (Meta z)) ())))))
(= (walk-first $before $after) finish)
(= (walk-again $before $after) continue)

; Connection between a body selected by the native matcher and a
; proposed step. The checker recomputes substitution independently.
(= (beta:offer $term)
   (case $term
     (((App (fn x (ctx $body x)) $arg)
        (let $next (ctx $body $arg)
           (Offer $next (quote (By beta ($body $arg $next) ())))))
      ($other no-step))))

(= (beta:walk $policy $limit $term)
   (if (<= $limit 0) (Stop budget $term)
     (case (beta:offer $term)
       ((no-step (Stop no-root-redex $term))
        ((Offer $next $p)
          (case ($policy $term $next)
            ((finish (Trace selected $next (quote (By single ($term $next) ($p)))))
             (continue
               (case (beta:walk $policy (- $limit 1) $next)
                 (((Stop $why $v) (Trace $why $next (quote (By single ($term $next) ($p)))))
                  ((Trace $why $v $rest)
                    (Trace $why $v (quote (By more ($term $next $v) ($p $rest))))))))
             ($other (Stop unknown-policy $term)))))))))

(= (beta:run $language $policy $limit $term)
   (case (beta:walk $policy $limit $term)
     (((Trace $why $v $p)
        (Result $why $v (il:check $language (quote (Path $term $v)) $p)))
      ($stopped $stopped))))

(= (beta:derive $language $policy $limit $term)
   (case (beta:walk $policy $limit $term)
     (((Trace $why $v $p)
        (il:prove $language (quote (Path $term $v)) $p))
      ($stopped $stopped))))
