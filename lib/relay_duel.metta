!(import-as! &self saturation gc)
!(import-as! &self finite-model fm)
!(import-as! &self clauses cl)
!(import-as! &self clause-check check)

; The two searches share immutable inputs, not a belief about the answer.
; A finite exclusion is available only in the relational fragment. With
; functions, continue looking for a witness at larger domain sizes.
(= (duel:start $mode $sig $clauses)
   (case (gc:seed $mode $sig $clauses)
     ((Malformed Malformed)
      ((FoundProof $proof) (Proposed 0 0 (Derivation $proof)))
      ($proof
          (let $form (fm:frontier $sig $clauses)
            (Duo 0 0 $proof (if (== $form OutsideFragment)
               (Explore $sig (cl:pack $clauses) 1 0) $form)))))))

(= (duel:next $models)
   (case $models
     (((Explore $s $cs $n $id)
        (let $m (fm:table $s $n $id)
          (case (fm:challenge $m $n $cs 0)
            ((None (Candidate $m))
             ((Fails $i $a)
               (if (== (+ 1 $id) (fm:capacity $s $n))
                  (Explore $s $cs (+ 1 $n) 0)
                  (Explore $s $cs $n (+ 1 $id))))))))
      ($finite (fm:advance 1 $finite)))))

(= (duel:progress $proof)
   (case $proof
     (((Frontier $order $sig $active (Pool $history $jobs $lines $drops))
        (if (== $jobs ()) Exhausted (Pending (size-atom $jobs) (size-atom $history))))
      ((Drained $mode $k $d) Exhausted)
      ($other Invalid))))

; A controller can itself be constructed or replaced by a program.
; Halt leaves both residuals available. No gives-up branch can certify.
; Retain the adviser until serving it again would exceed the allowed
; number of clause selections before the next table. An exhausted
; adviser gives its remaining turn to the table search.
(= (duel:protect $burst $guide)
   (if (cl:arity $burst)
      (fn status (let (Turn $p $m $q) status
         (if (or (== $q Exhausted) (>= $p (* $burst (+ 1 $m)))) Inspect
           (let $suggestion ($guide status)
             (if (== $suggestion Halt) Inspect $suggestion)))))
      InvalidBurst))
(= (duel:fair $selector)
   (duel:protect 1 (duel:proofs $selector)))

(= (duel:proofs $selector)
   (fn status (let (Turn $p $m $q) status
       (if (== $q Exhausted) Halt (Select $selector)))))
(= (duel:models $status) Inspect)

(= (duel:step $p $m $proof $models $job)
   (case $job
     ((Inspect
        (let $next (duel:next $models)
          (case $next
            (((Candidate $t) (Proposed $p (+ 1 $m) $next))
             ((Cover $r) (Proposed $p (+ 1 $m) $next))
             ($rest (Duo $p (+ 1 $m) $proof $rest))))))
      ((Select $policy)
        (let $next (gc:round $policy $proof)
          (case $next
            (((FoundProof $steps) (Proposed (+ 1 $p) $m (Derivation $steps)))
             ((Frontier $o $s $a $pool) (Duo (+ 1 $p) $m $next $models))
             ((Drained $order $k $log) (Duo $p $m $next $models))
             ($error $error)))))
      ($other (InvalidPolicy $job)))))

(= (duel:advance $control $turns $state)
   (case $state
     (((Duo $p $m $proof $models)
        (if (<= $turns 0) $state
          (let* (($q (duel:progress $proof))
                 ($job ($control (Turn $p $m $q))))
             (if (== $job Halt) $state
               (duel:advance $control (- $turns 1)
                  (duel:step $p $m $proof $models $job))))))
      ($end $end))))

; The caller supplies its current premises, never a cache of old verdicts.
(= (duel:review $sig $clauses $state)
   (case $state
     (((Duo $p $m $proof $models)
         (Paused $p $m (duel:progress $proof)))
      ((Proposed $p $m (Derivation $steps))
         (case (check:refutation $sig $clauses $steps)
           ((Accepted (RefutedBy $p $m proof)) ($error (NotCertified $error)))))
      ((Proposed $p $m $evidence)
         (case (fm:verify $sig $clauses $evidence)
           (((Satisfies $n) (ModelFound $p $m $n))
            ((NoModel $k) (RefutedBy $p $m (Exclusion $k)))
            ($error (NotCertified $error)))))
      ($other (NotCertified $other)))))

; A service budget counts turns, not CPU time. It is not a verdict.
(= (duel:budget $burst $need $p $m)
   (if (<= $need $m) 0
      (+ (- $need $m) (if (< $p (* $burst $need)) (- (* $burst $need) $p) 0))))

(= (duel:remaining $burst $state)
   (case $state
     (((Duo $p $m $proof (Tables $s $cs $k $n $id $history))
       (let $total (foldl-atom (range-atom 1 (+ 1 $k)) 0 $sum $size
                        (+ $sum (fm:capacity $s $size)))
         (duel:budget $burst $total $p $m)))
      ((Duo $p $m $proof (Explore $s $cs $n $id)) NoFiniteBound)
      ((Proposed $p $m $evidence) 0)
      ($bad InvalidState))))
