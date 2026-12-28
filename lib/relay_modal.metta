; Future and past modalities over a presented one-step judgment.
; Each edge has one output. Discovery and replay have separate budgets.
!(import! &self theory)
!(import! &self relay (append))

(= (modal:member $x $xs)
   (foldl-atom $xs False $found $y (or $found (== $x $y))))
(= (modal:all $pred $xs)
   (foldl-atom $xs True $ok $x (and $ok ($pred $x))))

; --- Presented step frontier with independent article replay ---
(= (modal:inputs $prefix $term)
   (append $prefix (cons-atom $term ())))
(= (modal:last $xs) (index-atom $xs (- (size-atom $xs) 1)))

; Every possible target needs its own successful replay. Empty
; discovery and incomplete discovery have different meanings.
(= (modal:review $theory $claim $proof $budget)
   (case $theory
     (((Guest $id $grammar $ask) (App $ask (quote (Query (Replay $proof) $claim $budget))))
      ($name (theory:replay $name $claim $proof $budget)))))

(= (modal:replay-all $theory $id $inputs $src $rows $budget)
   (foldl-atom $rows (Steps ()) $acc $reply
     (case $acc
       (((Steps $edges)
         (case $reply
           (((Inferred $owner $claim $proof)
             (if (or (not (== $id $owner)) (not (== (size-atom $claim) (+ (size-atom $inputs) 1))))
                (Outside conclusion)
                (let $dst (modal:last $claim)
                  (if (== (modal:inputs $inputs $dst) $claim)
                     (case (modal:review $theory $claim $proof $budget)
                       (((Checked $key)
                         (if (== $key $id)
                           (Steps (append $edges (quote ((Step $src $dst $proof)))))
                           (Outside theory)))
                        ($bad $bad)))
                     (Outside conclusion)))))
            ($bad $bad))))
        ($bad $bad)))))

; Inspect the output count even if no rule would apply. A Boolean
; judgment or a relation returning a pair of outputs is not a step.
(= (modal:installed $name $inputs $term $sbudget $rbudget)
   (if (not (theory:installed $name)) (Outside theory)
     (let $row (theory:question-mode (theory:records (theory:modes $name)) $inputs True)
       (if (== $row False) (Outside judgment)
         (if (not (== (size-atom (index-atom $row 3)) 2)) (Outside arity)
           (case (theory:candidates $name $inputs $sbudget)
             (((Candidates $proofs)
               (let $rows (map-atom $proofs $proof
                            (let $full (theory:conclusion $inputs $proof)
                              (quote (Inferred $name $full $proof))))
                 (modal:replay-all $name $name $inputs $term $rows $rbudget)))
              ((NotDerived $th) (Steps ()))
              ($other $other))))))))

(= (modal:guest $g $inputs $term $sbudget $rbudget)
   (let* (((Guest $id $grammar $ask) $g)
          (($head $args) (decons-atom $inputs))
          ($ports (filter-atom (App $ask Ports) (Ports $op $n $m $sorts)
                   (and (== $head $op) (== $n (size-atom $args))))))
     (case $ports
       ((((Ports $op $n 1 $sorts))
         (let $rows (answers:values (reify (App $ask (quote (Query Infer $inputs $sbudget)))))
           (case $rows
             ((((NotDerived $key)) (if (== $key $id) (Steps ()) (Outside theory)))
              (() (Outside response))
              ($many (modal:replay-all $g $id $inputs $term $many $rbudget))))))
        (((Ports $op $n $m $sorts)) (Outside arity))
        ($bad (Outside judgment))))))

(= (modal:frontier $theory $prefix $term $sbudget $rbudget)
   (let $inputs (modal:inputs $prefix $term)
     (case (theory:preflight $inputs $sbudget)
       ((Ok
         (case $theory
           (((Guest $id $grammar $ask) (modal:guest $theory $inputs $term $sbudget $rbudget))
            ($name (modal:installed $name $inputs $term $sbudget $rbudget)))))
        ($bad $bad)))))

(= (modal:targets $steps) (map-atom $steps (Step $src $dst $p) $dst))
(= (modal:articles $steps) (map-atom $steps (Step $src $dst $p) $p))
(= (modal:for-target $steps $target)
   (filter-atom $steps (Step $s $d $p) (== $d $target)))

; A predicate may itself be a modal question. An unfinished test
; remains open. Conflicting or absent answers supply no Boolean.
(= (modal:test $pred $term)
   (case (answers:values (reify ($pred $term)))
     (((True) (Decided True)) ((False) (Decided False))
      (((Decided True)) (Decided True)) (((Decided False)) (Decided False))
      (((Pending $why)) (Pending $why)) (((Outside $why)) (Outside $why))
      ($other (Outside predicate)))))

; A witness or counterexample suffices, even if a different state
; is still pending. Otherwise preserve the unfinished question.
(= (modal:scan $decisive $pred $terms $waiting)
   (let $initial (case $waiting (((Some $why) (Pending $why)) (None (Decided (not $decisive)))))
     (foldl-atom $terms $initial $status $x
       (if (== $status (Decided $decisive)) $status
         (case (modal:test $pred $x)
           (((Decided $b) (if (== $b $decisive) (Decided $b) $status))
            ($other $other)))))))

(= (modal:some $pred $result)
   (case $result
     (((Steps $es) (modal:scan True $pred (modal:targets $es) None))
      ($other $other))))

(= (modal:every $pred $result)
   (case $result
     (((Steps $es) (modal:scan False $pred (modal:targets $es) None))
      ($other $other))))

(= (modal:diamond $theory $prefix $pred $term $sb $rb)
   (modal:some $pred (modal:frontier $theory $prefix $term $sb $rb)))

(= (modal:forward-box $theory $prefix $pred $term $sb $rb)
   (modal:every $pred (modal:frontier $theory $prefix $term $sb $rb)))

; --- Reduction span over a finite state universe and all 4 OSLF modalities ---
; A built span tracks its exact state domain $built alongside verified $edges
; and any $pending states. Duplicate state entries are rejected.
(= (modal:build $theory $prefix $entries)
   (foldl-atom $entries (Span () () ()) $acc $entry
     (case $acc
       (((Span $built $edges $pending)
         (let (At $term $sb $rb) $entry
           (if (modal:member $term $built)
               (SpanError $term (Outside duplicate-entry))
               (let $next-built (append $built (cons-atom $term ()))
                 (case (modal:frontier $theory $prefix $term $sb $rb)
                   (((Steps $es)
                     (let $new (map-atom $es (Step $s $d $p) (quote (Edge $s $d)))
                       (Span $next-built (append $edges $new) $pending)))
                    ((Pending $why)
                     (Span $next-built $edges
                       (append $pending (quote ((PendingAt $term $why))))))
                    ($bad (SpanError $term $bad))))))))
        ($err $err)))))

(= (modal:uniform $univ $sb $rb)
   (map-atom $univ $t (quote (At $t $sb $rb))))

; A span is closed on $univ iff it has no pending states, its scanned state
; domain equals $univ as a set, and every edge stays inside $univ.
(= (modal:closed? $univ $span)
   (case $span
     (((Span $built $edges ())
       (and (modal:all (fn u (modal:member u $built)) $univ)
         (and (modal:all (fn b (modal:member b $univ)) $built)
              (modal:all (fn e (let (Edge $s $d) e
                                (and (modal:member $s $univ) (modal:member $d $univ))))
                        $edges))))
      ($other False))))

(= (modal:pending-for $pending $term)
   (foldl-atom $pending None $hit $row
     (case $hit
       ((None (case $row
                (((PendingAt $t $why) (if (== $t $term) (Some $why) None))
                 ($other None))))
        ($found $found)))))

(= (modal:first-pending $pending)
   (if (== $pending ()) None
     (case (car-atom $pending)
       (((PendingAt $t $why) (Some $why))
        ($other None)))))

(= (modal:outgoing $edges $p)
   (map-atom (filter-atom $edges (Edge $s $d) (== $s $p)) (Edge $s $d) $d))

(= (modal:incoming $edges $q)
   (map-atom (filter-atom $edges (Edge $s $d) (== $d $q)) (Edge $s $d) $s))

; The right adjoint of diamond inspects predecessors. The right
; adjoint of image inspects successors. An unscanned source can
; still contribute a predecessor to any state in the domain.
(= (modal:over $span $pred $term $direction $decisive)
   (case $span
     (((Span $built $edges $pending)
       (if (not (modal:member $term $built)) (Outside universe)
         (if (== $direction Future)
           (modal:scan $decisive $pred (modal:outgoing $edges $term) (modal:pending-for $pending $term))
           (modal:scan $decisive $pred (modal:incoming $edges $term) (modal:first-pending $pending)))))
      ($err $err))))
(= (modal:diamond $span $phi $p) (modal:over $span $phi $p Future True))
(= (modal:box $span $psi $q) (modal:over $span $psi $q Past False))
(= (modal:forward-box $span $phi $p) (modal:over $span $phi $p Future False))
(= (modal:image $span $psi $q) (modal:over $span $psi $q Past True))

(= (modal:implies $a $b)
   (case ($a $b)
     ((((Decided False) $other) True)
      (($other (Decided True)) True)
      (((Decided True) (Decided False)) False)
      (((Decided True) $other) $other)
      (($other $any) $other))))

(= (modal:included $univ $f $g)
   (modal:scan False (fn x (modal:implies (modal:test $f x) (modal:test $g x))) $univ None))

(= (modal:check $univ $left $right $span $phi $psi)
   (case $span
     (((SpanError $t $bad) (SpanError $t $bad))
      ((Span $built $edges $pending)
       (case (modal:first-pending $pending)
         (((Some $why) (Pending $why))
          (None
            (if (not (modal:closed? $univ $span)) (Outside unclosed-span)
              (case (modal:included $univ (fn x ($left $span $phi x)) $psi)
                (((Decided $lhs)
                  (case (modal:included $univ $phi (fn y ($right $span $psi y)))
                    (((Decided $rhs) (AdjCheck $lhs $rhs (== $lhs $rhs)))
                     ($other $other))))
                 ($other $other))))))))
      ($other (Outside span)))))
