!(import! &self relay_mixed)
!(import! &self relay_article)
!(import! &self relay_tableau)
!(import! &self relay_model)

; A request belongs to the receiver. Its ports are ordered and may repeat.
; A branch is portable data. An author tag explains a choice, grants no
; authority, and can never stand in for proof. All evidence is checked anew.
(= (refine:fork $task $author) (Draft $task $author ()))
(= (refine:propose (Draft $task $who $edits) $port $value)
   (Draft $task $who (cons-atom (Fill $port $value) $edits)))

(= (refine:lookup $edits $key)
   (foldl-atom $edits Missing $old $entry
     (let (Fill $i $v) $entry (if (== $i $key) (Found $v) $old))))

(= (refine:merge $ports $state $entry)
   (case $state
     (((Partial $done)
       (case $entry
         (((Fill $key $value)
            (if (gc:contains $ports $key)
              (case (refine:lookup $done $key)
                ((Missing (Partial (cons-atom $entry $done)))
                 ((Found $prior)
                    (if (== $prior $value) $state (Conflict $key $prior $value)))))
              (Rejected unknown-port)))
          ($bad (Rejected edit)))))
      ($stop $stop))))

(= (refine:include $task $ports $state $branch)
   (case $state
     (((Partial $done)
         (case $branch
            (((Draft $origin $author $edits)
               (if (== $origin $task)
                 (if (cl:sequence $edits)
                   (foldl-atom $edits $state $acc $e (refine:merge $ports $acc $e))
                   (Rejected edits))
                 (Stale $author)))
             ($bad (Rejected branch)))))
      ($stop $stop))))

(= (refine:collect $task $team)
   (case $task
      (((Request $world $ports $question)
         (if (and (cl:sequence $ports) (and (cl:sequence $team) (sp:closed ($task $team))))
            (foldl-atom $team (Partial ()) $s $b (refine:include $task $ports $s $b))
            (Rejected scope)))
       ($bad (Rejected request)))))

(= (refine:inspect $task $team)
   (case (refine:collect $task $team)
      (((Partial $edits)
         (let* (((Request $world $ports $question) $task)
                ($holes (filter-atom $ports $k (== (refine:lookup $edits $k) Missing))))
           (if (== $holes ())
              (Ready $question (map-atom $ports $k
                 (let (Found $v) (refine:lookup $edits $k) $v)))
              (Pending $holes))))
       ($other $other))))

; Repetition counts as multiple arguments and as one assumption.
; Compute the input positions reached from the last checked row.
(= (refine:ancestors $reverse $end $used)
   (if (== $reverse ()) (sort-atom $used)
     (let ($line $tail) (decons-atom $reverse)
       (refine:ancestors $tail (- $end 1)
         (if (ev:has $used $end)
           (let (Line $op $claim) $line
             (ev:union (filter-atom $used $i (not (== $i $end))) (check:parents $op)))
           $used)))))

; Each entry in the receiver's catalogue names the principles required by
; that premise. Its position identifies the assumption even for duplicates.
(= (refine:strength $grades $used)
   (foldl-atom $used () $all $i (ev:union $all (index-atom $grades $i))))

(= (refine:clauses $sig $roots $goal $grades $allowed $lines)
   (if (and (cl:signature $sig) (and (cl:sequence $roots)
            (and (cl:sequence $grades) (cl:sequence $allowed))))
     (if (and (== (size-atom $grades) (size-atom $roots))
          (and (foldl-atom $grades True $ok $xs (and $ok (cl:sequence $xs)))
               (foldl-atom $roots True $ok $root (and $ok (mixed:obligation $sig $root)))))
        (let $history (check:trace $sig $roots $lines)
          (if (== $history Invalid) (Rejected inference)
            (if (== $history ()) (Rejected no-conclusion)
              (let $end (- (size-atom $history) 1)
                (if (== $goal (index-atom $history $end))
                   (let* (($used (refine:ancestors (reverse $lines) $end (cons-atom $end ())))
                          ($grade (refine:strength $grades $used)))
                      (if (ev:subset $grade $allowed)
                         (Established $goal (Article $lines) (Support $used $grade))
                         (Refused grade $used $grade)))
                   (Rejected conclusion))))))
        (Rejected catalogue))
     (Rejected signature)))

; An explicit binder declares a port, including when that port does not
; occur in the body. Check its argument before opening it. Internal
; equations in the body may become true only at the actual arguments.
(= (refine:instantiate $fn $args)
   (if (== $args ()) (Body $fn)
     (let ($a $tail) (decons-atom $args)
       (case $fn
         (((fn x $domain (ctx $body x))
           (case (type:check $a $domain)
             (((Checked $seen)
                (let $next (ctx $body $a) (refine:instantiate $next $tail)))
              ($error $error))))
          ($computed (Body (refine:apply $computed $args))))))))

; Apply a checked justification to the entire spine under native binders.
; The original target is independent of every proposed filling.
(= (refine:check $question $args)
   (case $question
     (((Dependent $fn $goal)
        (case (refine:instantiate $fn $args)
          (((Body $term)
             (case (type:check $term $goal)
               (((Checked $seen) (Established $goal (Term $term) Dependent))
                ($out $out))))
           ($issue $issue))))
      ((Tableau $sig $roots) (tab:replay $sig $roots $args))
      ((Clauses $sig $roots $goal $grades $allowed)
         (refine:clauses $sig $roots $goal $grades $allowed $args))
      ((Theory $name $goal $allowed $fuel)
        (if (cl:sequence $allowed) (case $args
          ((($article)
             (case (article:usage $name $goal $article $fuel)
               (((Rules $rules)
                  (if (ev:subset $rules $allowed)
                    (Established $goal $article (Rules $rules))
                    (Refused rules $rules)))
                ($other $other))))
           ($bad (Rejected arity)))) (Rejected rule-list)))
      ($unknown (Unavailable $question)))))

; An invitation can impose additional typed equations on a candidate.
; Each side and its type are functions of the same ordered arguments.
(= (refine:apply $f $args)
   (foldl-atom $args $f $head $arg (quote (App $head $arg))))
(= (refine:equation $args $test)
   (case $test
     (((Conversion $type $left $right)
       (let* (($t (refine:apply $type $args))
              ($x (refine:apply $left $args))
              ($y (refine:apply $right $args)))
          (case (type:equal $t $x $y)
            (((Equal $seen) Solved) ($problem (Outstanding $test $problem))))))
      ($bad (Rejected equation)))))

(= (refine:recheck $question $args)
   (case $question
     (((SubjectTo $goal $constraints)
        (if (cl:sequence $constraints)
          (let $review (foldl-atom $constraints Solved $status $eq
                          (if (== $status Solved) (refine:equation $args $eq) $status))
            (if (== $review Solved) (refine:check $goal $args) $review))
          (Rejected constraints)))
      ($plain (refine:check $plain $args)))))

; Check a separately supplied finite countermodel against the same query.
(= (refine:counterexample $task $model)
   (case $task
      (((Request $world $ports (Tableau $sig $matrix))
         (case (fm:check $sig $matrix $model)
           (((Satisfies $total) (Counterexample (Inconsistent $sig $matrix) $model))
            ($bad (Rejected model)))))
       ($other (Unavailable counterexample)))))

; Project pending equations without inventing evidence for the holes.
; If the three projections ignore all remaining holes, a concrete
; contradiction can be reported now. Recheck every equation at the end.
(= (refine:open $f $arg)
   (case $f (((fn x $A (ctx $body x)) (ctx $body $arg))
             ($other (quote (App $other $arg))))))
(= (refine:display $key $entry)
   (case $entry ((Missing (Port $key)) ((Found $value) $value))))
(= (refine:partial $ports $done $expr)
   (foldl-atom $ports $expr $p $k
     (refine:open $p (refine:display $k (refine:lookup $done $k)))))
(= (refine:preview $ports $done $equation)
   (case $equation
     (((Conversion $type $left $right)
        (let* (($T (refine:partial $ports $done $type))
               ($x (refine:partial $ports $done $left))
               ($y (refine:partial $ports $done $right)))
           (case (type:equal $T $x $y)
              (((Rejected not-convertible $cause) (Outstanding $equation $cause))
               ($other Waiting)))))
      ($other (Rejected equation)))))
(= (refine:early $task $team $pending)
   (case $task
     (((Request $revision $ports (SubjectTo (Dependent $fn $goal) $eqs))
        (if (cl:sequence $eqs)
          (let (Partial $done) (refine:collect $task $team)
            (foldl-atom $eqs $pending $status $eq
              (case (refine:preview $ports $done $eq)
                ((Waiting $status) ($why $why)))))
          (Rejected constraints)))
      ($plain $pending))))

(= (refine:reconcile $task $team)
   (case (refine:inspect $task $team)
     (((Ready $question $args) (refine:recheck $question $args))
      ((Pending $holes) (refine:early $task $team (Pending $holes)))
      ($other $other))))

; Withdraw one contributor without dropping evidence supplied by another.
(= (refine:withdraw $team $author)
   (filter-atom $team $d (case $d
      (((Draft $task $who $xs) (not (== $who $author))) ($bad True)))))

; A subproof is a fresh request, possibly under a larger telescope.
; Returning an abstracted term lets the outer checker enforce its scope.
(= (refine:delegate $parent $port $task)
   (case $parent
     (((Request $world $ports $question)
        (if (gc:contains $ports $port)
          (Invitation $parent $port $task) (Rejected unknown-port)))
      ($bad (Rejected request)))))
(= (refine:resume (Invitation $parent $port $task) $who $team)
   (case (refine:reconcile $task $team)
      (((Established $type (Term $proof) Dependent)
         (refine:propose (refine:fork $parent $who) $port $proof))
       ($other (Unfilled $port $other)))))

; Keep competing refinements separate. A reader never accepts an asserted
; verdict or an editor-supplied request in place of its own.
(= (refine:compare $task $teams)
   (map-atom $teams $team (refine:reconcile $task $team)))
(= (refine:receive $expected $packet)
   (case $packet
     (((Packet $task $team)
        (if (== $expected $task) (refine:reconcile $expected $team) (Rejected request)))
      ($bad (Rejected packet)))))

; Moving to a later revision does not import yesterday's judgment.
; For an unchanged telescope resubmit the original arguments to the
; new justification, target and every current conversion constraint.
(= (refine:dependent $q)
   (case $q
     (((Dependent $fn $goal) True)
      ((SubjectTo (Dependent $fn $goal) $eqs) True)
      ($other False))))
(= (refine:retarget $ports $question $args $new $map)
   (case $new
      (((Request $world $next $target)
         (if (and (refine:dependent $question) (refine:dependent $target))
           (if (and (== $ports $next) (and (== $map (range-atom 0 (size-atom $ports)))
                                           (sp:closed ($new $map))))
              (refine:recheck $target $args)
              (Rejected correspondence))
           (Unavailable relocation)))
       ($bad (Rejected request)))))

; The map is a proposed correspondence between old and new input occurrences.
; A surviving citation must still match. Recheck the new root and its grade
; after relocation, even if all old proof steps survived.
(= (refine:rebase $old $team $new $map)
   (case (refine:inspect $old $team)
     (((Ready (Clauses $sig $roots $goal $grades $allowed) $lines)
       (case $new
         (((Request $world $ports (Clauses $next $after $target $catalogue $budget))
            (if (and (== $sig $next) (and (== $goal $target)
                 (and (cl:sequence $map) (and (cl:sequence $after)
                      (and (sp:closed ($new $map))
                           (== $ports (index-atom $old 2)))))))
              (case (refine:clauses $sig $roots $goal $grades $allowed $lines)
                (((Established $g $proof $support)
                   (if (and (foldl-atom $after True $ok $c (and $ok (mixed:obligation $sig $c)))
                            (mixed:map-inputs $roots $after $map ()))
                      (case (mixed:carry $sig $after $lines $map () ())
                        (((Revised $kept $positions ())
                           (refine:clauses $next $after $target $catalogue $budget $kept))
                         ($partial $partial)))
                      (Rejected correspondence)))
                 ($other $other)))
              (Rejected request)))
          ($bad (Rejected request)))))
      ((Ready $question $args) (refine:retarget (index-atom $old 2) $question $args $new $map))
      ($other $other))))

; Preserve repeated port occurrences. Contributors are displayed separately
; from the logical support computed by the receiver.
(= (refine:explain $task $team)
   (case (refine:collect $task $team)
     (((Partial $done)
       (let* (((Request $world $ports $question) $task)
              ($sources (map-atom $ports $k
                 (let $people (filter-atom $team $b
                      (not (== (refine:lookup (index-atom $b 3) $k) Missing)))
                   (Sources $k (map-atom $people $b (index-atom $b 2)))))))
         (Review $sources (refine:reconcile $task $team))))
      ($other $other))))
