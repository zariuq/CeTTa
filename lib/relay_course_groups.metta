; Exact input observations in one declaration frame. The grouping is
; proof structure, not product formation in the user's type theory.
!(import! &self judgment)
!(import-as! &self mathematics math)
!(import! &self relay (reverse))
!(import-as! &self equations eqs)

(= (interface:courses $m $requests $budget)
   (interface:group $m $requests Find $budget))
(= (interface:courses $m $requests (Using $names) $budget)
   (interface:group $m $requests (quote (Using $names)) $budget))
(= (interface:replay-courses $m $requests $packet $budget)
   (interface:group $m $requests (quote (Replay $packet)) $budget))
(= (interface:carry-courses $origin $target $requests $packet $budget)
   (case (interface:replay-courses $origin $requests $packet $budget)
     (((Readings (Reviewed $key $claims $proof) $status)
       (interface:group $target $requests (quote (Receive $claims $proof)) $budget))
      ($bad (OriginRefused $bad)))))

(= (interface:group $m $requests $action $budget)
   (interface:issue (interface:stage-courses $m $requests $action) $budget))

(= (interface:issue $stage $budget)
   (case $stage
     (((ForReview $key $claims $how $action $goal)
       (case (interface:prove-course $goal $action $budget)
         (((Proved $article) (quote (Readings (Reviewed $key (Courses $claims) $article) $how)))
          ($bad $bad))))
      ($bad $bad))))

(= (interface:stage-courses $m $requests $action)
   (case (interface:collect-courses $m $requests $action)
     (((Collected $key $claims $how $plan)
       (interface:joint $m $key $claims $how $plan))
      ($bad $bad))))

(= (interface:collect-courses $m $requests $action)
   (case (scope:generalize (quote ($requests $action)))
     (((Contextual 0 ($qs $plan))
        (if (or (== $qs ()) (not (== (get-metatype $qs) Expression)))
           (Outside requests)
           (let* (($review (math:reviewer $m))
                  ($results (map-atom $qs $request
                    (case $request
                      (((Ask $head $args) (judgment:inspect-course $review $head $args))
                       ($bad (Outside request)))))))
             (interface:observations $results $plan))))
      ($open (Outside open)))))

(= (interface:observations $results $plan)
   (let $failed (filter-atom $results $r (not (== (car-atom $r) Observed)))
      (if (== $failed ())
         (let* (((Observed $key $q $s) (car-atom $results))
                ($claims (map-atom $results (Observed $id $ask $status) $ask))
                ($how (map-atom $results (Observed $id $ask $status) $status)))
            (quote (Collected $key $claims $how $plan)))
         (car-atom $failed))))

(= (interface:group-plan $m $fulls $key $claims $mode)
   (if (== $mode Find)
     (let* (($proposals (map-atom $fulls $t (interface:course-plan $m $t $key $claims Find)))
            ($failed (filter-atom $proposals $p (not (== (car-atom $p) Plan)))))
        (if (== $failed ())
           (let $used (unique-atom (foldl-atom $proposals () $acc (Plan $names $order $how)
                         (eqs:append $names $acc)))
             (quote (Plan $used New SelectShared)))
           (car-atom $failed)))
     (case $mode
       (((Pin $before $names $order)
          (if (== $before (quote (Courses $claims)))
            (quote (Plan $names (Pinned $order) Inspect))
            (Rejected question)))
        ($other (interface:course-plan $m () $key (quote (Courses $claims)) $mode))))))

(= (interface:pair-all $op $xs)
   (let ($last $rest) (decons-atom (reverse $xs))
     (foldl-atom $rest $last $r $l (quote ($op $l $r)))))

(= (interface:joint $m $key $claims $how $mode)
   (let $calls (map-atom $claims (Course $f $args $ds $T) (interface:spine $f $args))
     (case (interface:group-plan $m $calls $key $claims $mode)
       (((Plan $names $order $action)
          (let* (($full (interface:pair-all Pair $calls))
                 ($reports (map-atom $claims (Course $f $args $ds $T)
                           (foldl-atom (reverse $ds) $T $r $d (quote (Pi $d $r)))))
                 ($result (interface:pair-all Pair $reports))
                 ((Answers ($all)) (module:query $m (quote (type:declarations)))))
            (case (interface:chosen $m $all $full $result $names $order)
              (((Chosen $used $slots)
                (interface:joint-in $m $full $key $claims $how $result $used $slots $action))
               ($bad $bad)))))
        ($bad $bad)))))

(= (interface:joint-in $m $full $key $claims $how $result $used $slots $action)
   (let* (($heads (map-atom $claims (Course $f $xs $ds $T) $f))
          ($head (interface:pair-all Pair $heads))
          ($queries (map-atom $claims (Course $f $xs $ds $T)
            (LastInputs (foldl-atom $xs FirstRow $acc $_ (AfterRow $acc)))))
          ($shape (interface:pair-all Alongside $queries)))
     (case (interface:course-goal $m $head $full observe $shape $result $used $slots)
       (((Goal $names $order $question)
          (quote (ForReview $key $claims $how $action (Goal $names $order $question))))
        ($bad $bad)))))

; A packet brought in from outside first pays for full replay. Only a
; local reader can refer back to the scoped goal that actually passed.
(= (interface:retain-courses $m $qs $budget)
   (interface:remember $m $qs Find Built $budget))
(= (interface:retain-courses $m $qs (Using $names) $budget)
   (interface:remember $m $qs (quote (Using $names)) Built $budget))
(= (interface:open-courses $m $qs $packet $budget)
   (interface:remember $m $qs (quote (Replay $packet)) Opened $budget))

(= (interface:remember $m $qs $mode $event $budget)
   (let $stage (interface:stage-courses $m $qs $mode)
     (case $stage
       (((ForReview $key $claims $how $action $goal)
         (case (interface:issue $stage $budget)
           (((Readings (Reviewed $id $ask $article) $status)
             (interface:kept $event $id $ask $article $status $goal))
            ($bad $bad))))
        ($bad $bad)))))

(= (interface:kept $event $id $ask $article $status $goal)
   (let $view (quote (Readings (Reviewed $id $ask $article) $status))
     (Retained $event $view
        (fn change
           (case change
             (((At $m $qs)
               (interface:reuse $m $qs $ask $article $goal))
              ((Revise $m $qs $budget)
               (case (interface:reuse $m $qs $ask $article $goal)
                 (((Retained $how $report $next) (Retained $how $report $next))
                  ($bad (interface:remember $m $qs Find Rebuilt $budget)))))
              ($bad (Outside revision))))))))

; Rebuild the current native spines, dependency order and local
; equations. Only the exact closed Transform problem can be reused.
(= (interface:reuse $m $qs $ask $article $old)
   (let (Using $names $order $proof) $article
     (case (interface:stage-courses $m $qs (quote (Pin $ask $names $order)))
       (((ForReview $key $claims $now Inspect $goal)
         (if (== $old $goal)
            (interface:kept Reused $key $ask $article $now $old)
            (Rejected observation)))
        ($bad $bad)))))
