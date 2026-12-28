; A portfolio covers an ordered list of application judgments.
; Only proof obligations are sets. Recompute the suffix at every occurrence.
!(import! &self relay (reverse))
!(import-as! &self evidence ev)

(= (interface:portfolio $m $qs $budget)
   (interface:visit $m () $m $qs (Find $budget)))

(= (interface:visit $old $blocks $m $qs $mode)
   (case (interface:collect-courses $m $qs $mode)
     (((Collected $key $claims $now $action)
       (interface:cover $old $blocks $m $key $claims $now $action))
      ($bad $bad))))

(= (interface:cover $old $blocks $m $key $claims $now $action)
   (let* (($wanted (unique-atom $claims))
          ((Cut $kept $rest)
            (foldl-atom $blocks (Cut () $wanted) $cut $block
              (interface:project $old $m $cut $block))))
     (case $rest
       ((() (interface:store $m $key $claims $now $kept 0))
        ($missing (case $action
          ((Only (quote (Missing $missing)))
           ((Find $budget)
             (case (interface:discover $m $key $missing $kept $budget)
               (((Blocks $all)
                 (interface:store $m $key $claims $now $all (size-atom $missing)))
                ($bad $bad)))))))))))

(= (interface:project $old $m (Cut $kept $rest) (Block $rows $article $problem $source))
   (let* (($left (subtraction-atom $rest $rows))
          ($skip (Cut $kept $rest)))
     (if (== (size-atom $left) (size-atom $rest)) $skip
       (if (if (== $old $m) True (interface:survives $m $rows $article $problem))
          (Cut (cons-atom (quote (Block $rows $article $problem $source)) $kept) $left)
          $skip))))

; A different module has to reconstruct every selected declaration,
; including the book of local equations. A stamp alone is insufficient.
(= (interface:requests $rows)
   (map-atom $rows $row
     (case $row
       (((Course $f $args $ds $T) (quote (Ask $f $args)))
        ($bad InvalidCourse)))))

(= (interface:survives $m $rows (Using $names $order $proof) $problem)
   (case (interface:stage-courses $m (interface:requests $rows)
                    (quote (Pin (Courses $rows) $names $order)))
     (((ForReview $key $claims $now Inspect $goal) (== $problem $goal))
      ($bad False))))

; Independent heads are a grouping heuristic, not evidence. The
; complete scope of every new group is reconstructed by joint.
(= (interface:discover $m $key $missing $kept $budget)
   (let $heads (unique-atom (map-atom $missing (Course $f $xs $ds $T) $f))
     (foldl-atom $heads (Blocks $kept) $state $head
       (case $state
         (((Blocks $before)
           (let $rows (filter-atom $missing (Course $f $xs $ds $T) (== $f $head))
             (interface:add-block $before
                (interface:joint $m $key $rows () Find) $budget)))
          ($bad $bad))))))

(= (interface:add-block $before $stage $budget)
   (case $stage
     (((ForReview $key $rows $now $action $problem)
       (case (interface:prove-course $problem $action $budget)
         (((Proved $article)
           (let $source (if (== $action SelectShared) Local Imported)
             (Blocks (cons-atom (quote (Block $rows $article $problem $source)) $before))))
          ($bad $bad))))
      ($bad $bad))))

(= (interface:store $m $key $claims $now $rev $fresh)
   (let* (($blocks (reverse $rev))
          ($count (size-atom (unique-atom $claims)))
          ($report (quote (Current $key (Courses $claims) $now))))
     (Portfolio (Proofs (- $count $fresh) $fresh) $report
       (fn change
         (case change
           (((At $next $qs) (interface:visit $m $blocks $next $qs Only))
            ((Revise $next $qs $budget) (interface:visit $m $blocks $next $qs (Find $budget)))
            (Archive (interface:archive $key $claims $blocks))
            ((Project $budget) (interface:project-cover $m $key $claims $blocks $budget))
            ((Extract $budget) (interface:extract $m $key $claims $blocks $budget))
            ($bad (Outside revision))))))))

; A proof of a larger group may mention a request that has since
; disappeared. Re-prove at the current boundary, never delete steps
; or terms out of a checked article.
(= (interface:extract $m $key $claims $blocks $budget)
   (let $safe (filter-atom $blocks (Block $rows $article $problem $source)
                  (ev:subset $rows $claims))
     (case (interface:cover $m $safe $m $key $claims () (Find $budget))
       (((Portfolio $cost $current $visit) (Extracted $cost (App $visit Archive)))
        ($bad $bad)))))

; An archive includes whole derivations, which may mention former
; siblings of a current request. Never treat a received block as local.
(= (interface:archive $key $claims $blocks)
   (let $parts (map-atom $blocks (Block $rows $article $problem $source)
                  (quote (Reviewed $key (Courses $rows) $article)))
     (quote (Cover $key (Courses $claims) $parts))))

(= (interface:open-portfolio $m $qs $archive $budget)
   (case (interface:collect-courses $m $qs $archive)
     (((Collected $key $claims $now (Cover $stamp $expected $parts))
       (if (== $stamp $key)
         (if (== $expected (quote (Courses $claims)))
           (if (== (get-metatype $parts) Expression)
             (case (foldl-atom $parts (Blocks ()) $state $piece
                     (case $state
                       (((Blocks $before) (interface:import-block $m $before $piece $budget))
                        ($bad $bad))))
               (((Blocks $blocks) (interface:cover $m (reverse $blocks) $m $key $claims $now Only))
                ($bad $bad)))
             (Outside portfolio))
           (Rejected question))
         ChangedSignature))
      ((Collected $id $rows $s $bad) (Outside portfolio))
      ($bad $bad))))

(= (interface:import-block $m $before $piece $budget)
   (case $piece
     (((Reviewed $id (Courses $rows) $article)
       (if (== (get-metatype $rows) Expression)
         (let $requests (interface:requests $rows)
           (interface:add-block $before
             (interface:stage-courses $m $requests (quote (Replay $piece))) $budget))
         (Outside packet)))
      ($bad (Outside packet)))))
