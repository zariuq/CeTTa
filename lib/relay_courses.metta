; The receiver derives a telescope of the actual questions under
; the same declaration frame as the function, including its laws.
!(import! &self judgment)
!(import! &self theory)
!(import! &self relay (reverse))

(= (interface:course $m $f $args $budget)
   (interface:request-course $m $f $args Find $budget))
(= (interface:course $m $f $args (Using $names) $budget)
   (interface:request-course $m $f $args (quote (Using $names)) $budget))
(= (interface:replay-course $m $f $args $record $budget)
   (interface:request-course $m $f $args (quote (Replay $record)) $budget))

; A stamp identifies a reading, not permission to change its origin.
; Replay at the origin first and let the recipient issue its own stamp.
(= (interface:carry-course $origin $target $f $args $record $budget)
   (case (interface:replay-course $origin $f $args $record $budget)
     (((Reviewed $id $claim $proof)
        (interface:request-course $target $f $args (quote (Receive $claim $proof)) $budget))
      ($bad (OriginRefused $bad)))))

(= (interface:request-course $m $f $args $mode $budget)
   (judgment:with-course $m $f $args $mode
      (fn key (fn claim (fn action (interface:course-at $m key claim action $budget))))))

(= (interface:course-plan $m $full $key $claim Find)
   (case (module:query $m (quote (type:uses $full Infer (Opening () (Without ())))))
     (((Answers ((Uses $names))) (quote (Plan $names New SelectShared)))
      ($bad (DemandRefused $bad)))))
(= (interface:course-plan $m $full $key $claim (Using $names))
   (quote (Plan $names New SelectShared)))
(= (interface:course-plan $m $full $key $claim (Replay $packet))
   (case $packet
     (((Reviewed $old $question $proof)
       (if (== $old $key)
         (interface:course-plan $m $full $key $claim (quote (Receive $question $proof)))
         ChangedSignature))
      ($bad (Outside packet)))))
(= (interface:course-plan $m $full $key $claim (Receive $question $proof))
   (if (== $question $claim)
     (case $proof
       (((Using $names $order $p) (quote (Plan $names (Pinned $order) (Replay $p))))
        ($bad (Outside packet))))
     (Rejected question)))

(= (interface:course-at $m $key (Course $f $xs $ds $T) $request $budget)
   (let* (($full (interface:spine $f $xs))
          ($claim (quote (Course $f $xs $ds $T)))
          ($reading (foldl-atom (reverse $ds) $T $tail $A (quote (Pi $A $tail))))
          ($count (foldl-atom $xs FirstRow $acc $_ (AfterRow $acc))))
     (case (interface:course-plan $m $full $key $claim $request)
       (((Plan $names $order $action)
          (let (Answers ($all)) (module:query $m (quote (type:declarations)))
            (case (interface:chosen $m $all $full $reading $names $order)
              (((Chosen $used $slots)
                (interface:prove-course
                  (interface:course-goal $m $f $full courseUnder $count $reading $used $slots) $action $budget))
               ($bad $bad)))))
        ($bad $bad)))))

; Reconstruct the entire scoped judgment before selecting a proof
; strategy. The written question alone does not determine the laws.
(= (interface:course-goal $m $f $full $judgment $count $reading $used $slots)
   (case (interface:prepare $slots)
     (((Frame $env $site $domains)
       (let $frame (Frame $env $site $domains)
         (case (interface:wrap $frame Lam $full)
           (((Closed $value)
              (case ((interface:wrap $frame Lam $f) (interface:wrap $frame Pi $reading))
                ((((Closed $head) (Closed $result))
                  (case (interface:book $m $frame All)
                    (((Contextual 0 $book)
                      (quote (Goal $used $slots ($judgment $book $value $count $head $result))))
                     ($bad $bad))))
                 ($bad (Outside report)))))
            ($bad $bad)))))
      ($bad $bad))))

(= (interface:prove-course $goal $action $budget)
   (case $goal
     (((Goal $used $slots ($judgment $book $value $count $head $result))
       (case (interface:ask-course $judgment $book $value $count $head $result $action $budget)
         (((Proved $p) (quote (Proved (Using $used $slots $p))))
          ($bad $bad))))
      ($bad $bad))))

(= (interface:ask-course $judgment $book $value $n $head $result SelectShared $budget)
   (case (theory:select-shared ScopedEquations (quote ($judgment $book $value $n)) $budget)
     (((Derived ScopedEquations ($rel $d $t $count $f $report) $proof)
       (if (and (== $f $head) (== $report $result)) (quote (Proved $proof))
           (quote (Different ($head $result) ($f $report)))))
      ($bad $bad))))

(= (interface:ask-course $judgment $book $value $n $head $result (Replay $proof) $budget)
   (let $claim (quote ($judgment $book $value $n $head $result))
     (case (theory:replay ScopedEquations $claim $proof $budget)
       (((Checked ScopedEquations) (quote (Proved $proof)))
        ($bad $bad)))))
