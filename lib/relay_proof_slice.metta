; Build a proposal from a local proof, then subject it to ordinary
; replay at the recipient's exact question. There is no search here.
!(import! &self theory)
!(import-as! &self evidence ev)
!(import! &self relay (reverse))

(= (interface:project-cover $m $key $claims $blocks $budget)
   (let $parts (foldl-atom $blocks (Parts 0 ()) $acc $block
                 (case $acc
                   (((Parts $n $ps)
                     (slice:part $m $key $claims $block $budget $n $ps))
                    ($bad $bad))))
     (case $parts
       (((Parts $n $rev)
         (let $out (reverse $rev)
            (Projected $n (quote (Cover $key (Courses $claims) $out)))))
        ($bad $bad)))))

(= (slice:part $m $key $claims (Block $rows $article $problem $source) $budget $n $ps)
   (let* (($flags (map-atom $rows $x (ev:has $claims $x)))
          ($kept (filter-atom $rows $x (ev:has $claims $x))))
     (if (== $rows $kept)
       (Parts $n (cons-atom (quote (Reviewed $key (Courses $rows) $article)) $ps))
       (if (== $source Local)
         (case (slice:replay $m $kept $flags $article $budget)
           (((Proved $new)
             (Parts (+ $n 1) (cons-atom (quote (Reviewed $key (Courses $kept) $new)) $ps)))
            ($bad $bad)))
         (Outside local-proof)))))

(= (slice:replay $m $kept $flags (Using $names $order $proof) $budget)
   (case (interface:stage-courses $m (interface:requests $kept)
           (quote (Pin (Courses $kept) $names $order)))
     (((ForReview $key $claims $now Inspect $goal)
       (case (theory:open-proof $proof)
         (((ByProof ScopedEquationsProofs (observe $term) $values)
           (case (slice:focus $term $flags)
             (((Focus $body) (slice:check $goal $body $budget))
              ($bad $bad))))
          ($bad (Rejected article)))))
      ($bad $bad))))

; Only the independent question supplies the new fields. Close the
; proposed proof at those fields and check it with the receiving rules.
(= (slice:check (Goal $used $slots $claim) $body $budget)
   (let* (($modes (theory:records (theory:modes ScopedEquations)))
          ($port (theory:question-mode $modes $claim False))
          ($q (theory:question-for ScopedEquations $claim $port))
          ($types (cdr-atom (index-atom $port 4))))
     (case (theory:fields ScopedEquations () $types (cdr-atom $q))
       (((Fields $values)
         (case (theory:store-proof Shared
                 (quote (ByProof ScopedEquationsProofs (observe $body) $values)))
           (((QDag $wire)
             (interface:prove-course (quote (Goal $used $slots $claim))
                                     (quote (Replay (QDag $wire))) $budget))
            ($bad $bad))))
        ($bad (Rejected article))))))

; The right-associated tree records one observation per client. Stop
; at a selected leaf even if the client's term itself contains pairs.
; The three enclosing rules all use their last premise for observation.
; Preserve its complete binder telescope and the other premises.
(= (slice:focus $term $flags)
   (if (== (filter-atom $flags $b (not $b)) ()) (quote (Focus $term))
     (let ($op $args) (decons-atom $term)
       (if (theory:binder-key $op)
         (slice:under $op $args $flags)
         (case (theory:proof-site ScopedEquationsProofs $op)
           (((Site BothClients 0 2)
             (let* ((($first $tail) (decons-atom $flags))
                    (($left $right) $args))
               (if (== (filter-atom $tail $b $b) ())
                  (if $first (quote (Focus $left)) (Outside observation))
                  (if $first (slice:under $op $args $tail)
                     (slice:focus $right $tail)))))
            ((Site $rule $data $children)
             (if (ev:has (quote (ObserveParameter ObserveBody ObserveOperation)) $rule)
                 (slice:under $op $args $flags)
                 (Outside observation)))
            ($bad (Outside observation))))))))

(= (slice:under $op $args $flags)
   (case (slice:focus (theory:last $args) $flags)
     (((Focus $body)
       (let* (($prefix (theory:take-prefix $args (- (size-atom $args) 1)))
              ($term (cons-atom $op (union-atom $prefix (cons-atom $body ())))))
         (quote (Focus $term))))
      ($bad $bad))))
