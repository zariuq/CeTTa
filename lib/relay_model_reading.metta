!(import! &self mixed)
!(import-as! &self finite-model fm)
!(import-as! &self superposition sp)
!(import-as! &self clauses cl)
!(import-as! &self clause-check check)
!(import-as! &self saturation gc)

; A ground literal is read in a named revision. Extra clauses constrain
; a particular interpretation; they are never premises of source entailment.
; Pack each clause independently to preserve its whole variable telescope.
(= (reading:ask $revision $sig $roots $extra $kind $literal)
   (if (and (check:valid-input $sig $roots) (check:valid-input $sig $extra))
     (if (and (sp:closed ($revision $kind $literal)) (cl:literal $sig $literal))
       (let $q (Reading $revision $sig (cl:pack $roots) (cl:pack $extra) $kind $literal)
         (case $kind
           ((Entails (if (== $extra ()) $q (Rejected assumptions)))
            ((In $model) (if (fm:formed $sig $model) $q (Rejected model)))
            ($other (Rejected interpretation)))))
       (Rejected observation))
     (Rejected source)))

(= (reading:unpack $rows)
   (map-atom $rows $row (scope:fresh $row)))

; The receiver validates its question, never a sender-selected theory.
(= (reading:valid $q)
   (case $q
     (((Reading $rev $sig $base $extra $kind $lit)
       (if (and (sp:closed $q) (and (cl:sequence $base) (cl:sequence $extra)))
         (== $q (reading:ask $rev $sig (reading:unpack $base)
                         (reading:unpack $extra) $kind $lit)) False))
      ($other False))))

(= (reading:counter $base ($sign $atom))
   (let $opposite (if (== $sign Pos) Neg Pos)
      (cl:append (reading:unpack $base) (quote ((($opposite $atom)))))))

(= (reading:table (Reading $rev $sig $base $extra (In $model) $lit))
   (case (fm:check $sig (reading:unpack (cl:append $base $extra)) $model)
     (((Satisfies $n) (Table (fm:literal $model $lit) $n))
      ($bad (Rejected $bad)))))

; Search and Transform budgets are independent. If the second runs out
; keep the checked lines, so resuming need not repeat the search.
(= (reading:seal $q $sig $roots $lines $budget)
   ; A root or an earlier kept line may already close the problem.
   (case (check:trace $sig (cl:pack $roots) $lines)
     ((Invalid (Rejected prefix))
      ($history (let $end
        (foldl-atom (range-atom 0 (size-atom $history)) None $last $i
          (if (== (index-atom $history $i) (Contextual 0 ())) $i $last))
       (if (== $end None) (Rejected open) (reading:seal-at $q $sig $roots $lines $end $budget)))))))
(= (reading:seal-at $q $sig $roots $lines $end $budget)
     (case (mixed:export $sig $roots $lines $end $budget)
       (((Article $src $claim $receipt)
           (Evidence $q (Proof $lines $end (Article $src $claim $receipt))))
        ((Pending $why) (Pending $q (Seal $lines)))
        ($other $other))))

(= (reading:advance $q $sig $roots $task $limit $budget)
   (reading:advance-with $q $sig $roots $task gc:oldest $limit $budget))
(= (reading:advance-with $q $sig $roots $task $policy $limit $budget)
   (case (mixed:resume $sig $roots $policy $limit $task)
     (((Paused $next) (Pending $q (Search $next)))
      ((Proved (Contextual 0 ()) $lines) (reading:seal $q $sig $roots $lines $budget))
      ((Open $g) (Undetermined $q))
      ($other (Rejected $other)))))

; Import a finite derivation from saturation, not a status or a list of
; new axioms. Insert the opposite query after the roots and rebase every
; derived address. Invalid or incomplete support cannot become a premise.
(= (reading:from-prefix $q $lines $limit $budget)
   (if (reading:valid $q)
     (case $q
       (((Reading $rev $sig $base () Entails $lit)
         (let* (($roots (reading:counter $base $lit))
                ($map (range-atom 0 (size-atom $base))))
            (case (mixed:revise $sig (reading:unpack $base) $lines $roots $map)
              (((Revised $ls $ids ())
                 (let $all (range-atom 0 (+ (size-atom $roots) (size-atom $ls)))
                   (reading:advance $q $sig $roots
                     (mixed:ask $sig $roots $ls resolution $all (Contextual 0 ()))
                     $limit $budget)))
               ($bad (Rejected prefix))))))
        ($other (Rejected interpretation))))
     (Rejected question)))

(= (reading:start $q $limit $budget)
   (if (reading:valid $q)
     (case $q
       (((Reading $rev $sig $base () Entails $lit)
          (reading:from-prefix $q () $limit $budget))
        ($finite
          (case (reading:table $q)
            (((Table $b $n) (Evidence $q (Table $b $n)))
             ($bad $bad))))))
     (Rejected question)))

; Reopen only a checked prefix. The map is on source occurrences alone.
; Keep the negated question separate; changed conclusions require new work.
(= (reading:prefix $state)
   (case $state
     (((Pending $q (Search (Task (Contextual 0 ()) (Frontier $o $s $a (Pool $h $j $ls $d)))))
         (Prefix $q $ls))
      ((Pending $q (Seal $ls)) (Prefix $q $ls))
      ((Evidence $q (Proof $ls $end $article)) (Prefix $q $ls))
      ($other Invalid))))

(= (reading:revise $next $state $map)
   (case ((reading:prefix $state) $next)
     ((((Prefix (Reading $r $sig $xs () Entails $lit) $ls)
        (Reading $s $given $ys () Entails $now))
       (if (and (and (== $sig $given) (== $lit $now))
                (and (reading:valid $next) (and (cl:sequence $map) (sp:closed $state))))
         (let* (($old (reading:counter $xs $lit))
                ($new (reading:counter $ys $lit))
                ($links (cl:append $map ((size-atom $ys)))))
            (case (mixed:revise $sig $old $ls $new $links)
              (((Revised $kept $ids $gaps)
                (let $all (range-atom 0 (+ (size-atom $new) (size-atom $kept)))
                  (Revision $gaps (Pending $next
                    (Search (mixed:ask $sig $new $kept resolution $all (Contextual 0 ())))))))
               ($other $other))))
         (Rejected correspondence)))
      ($bad (Rejected revision)))))

(= (reading:resume $q $state $limit $budget)
   (reading:resume-with $q $state gc:oldest $limit $budget))
(= (reading:resume-with $q $state $policy $limit $budget)
   (if (and (reading:valid $q) (sp:closed $state))
     (case ($q $state)
       ((((Reading $rev $sig $base () Entails $lit) (Pending $old $work))
         (if (== $q $old)
           (let $roots (reading:counter $base $lit)
             (case $work
               (((Seal $lines) (reading:seal $q $sig $roots $lines $budget))
                ((Search (Task (Contextual 0 ()) $frontier))
                  (reading:advance-with $q $sig $roots (Task (Contextual 0 ()) $frontier)
                                        $policy $limit $budget))
                ($bad (Rejected work)))))
           (Rejected stale)))
        ($bad (Rejected state))))
     (Rejected question)))

(= (reading:replay $q $evidence $budget)
   (if (and (reading:valid $q) (sp:closed $evidence))
     (case $evidence
       (((Evidence $old $body)
         (if (== $old $q)
           (case ($q $body)
             ((((Reading $rev $sig $base () Entails $lit) (Proof $lines $end $article))
                (mixed:replay $sig (reading:counter $base $lit) $lines $end $article $budget))
              (((Reading $rev $sig $base $extra (In $model) $lit) (Table $b $n))
                (if (== $body (reading:table $q)) (Checked (InModel $b)) (Rejected table)))
              ($bad (Rejected evidence))))
           (Rejected stale)))
        ($bad (Rejected evidence))))
     (Rejected question)))
