(= (tcalc:dispatch-world-load $path $theory $library)
   (gslt:reply-or-hold (execution:dispatch-world-load $path $theory $library)
     tcalc:dispatch-world-load ($path $theory $library)))
(= (execution:dispatch-world-load $path $theory $library)
   (execution:dispatch-world-load $path $theory $library
     (dispatch-interface
       (guard "Guard" "GuardOf" "Proceed" "Skip" "Suspend")
       (trial "Trial" "LiveTrial" "PrivateTrial" "Miss" "Hit"))))

(= (tcalc:dispatch-world-load $path $theory $library
     (dispatch-interface (guard $guard-sort $guard-op $yes $no $pending)
                         (trial $trial-sort $live-op $private-op $miss $hit)))
   (gslt:reply-or-hold (execution:dispatch-world-load $path $theory $library
     (dispatch-interface (guard $guard-sort $guard-op $yes $no $pending)
                         (trial $trial-sort $live-op $private-op $miss $hit)))
     tcalc:dispatch-world-load ($path $theory $library
     (dispatch-interface (guard $guard-sort $guard-op $yes $no $pending)
                         (trial $trial-sort $live-op $private-op $miss $hit)))))
(= (execution:dispatch-world-load $path $theory $library
     (dispatch-interface (guard $guard-sort $guard-op $yes $no $pending)
                         (trial $trial-sort $live-op $private-op $miss $hit)))
   (dispatch-world:install $path $theory $library
     (evaluation (values $yes $no $pending $miss $hit))
     (dispatch-interface (guard $guard-sort $guard-op $yes $no $pending)
                         (trial $trial-sort $live-op $private-op $miss $hit))))

(= (dispatch-world:install $path $theory $library $evaluation $interface)
   (case (cek:read-plan $path $theory $library $evaluation)
     (((execution $language $strategy)
       (case $language
         (((language $name $sorts $grammar LNil $rules)
           (let $compiled (cek:install (cek:compile-plan-for occurrences $language $strategy))
             (case $compiled
               (((tcalc:cek-generated $_lang $_control $_names $_count)
                 (DispatchWorldProgram $language (cek:rule-names $rules) $compiled $interface))
                ($bad $bad)))))
          ($bad (gslt:no-reading (equations $bad))))))
      ($bad $bad))))

(= (tcalc:dispatch-world-capture $space)
   (case (tc-control:capture ($space))
     (((TCalc:Sources $caps)
       (let $worlds (collapse (match $space (dispatch-world $world) $world))
         (if (tc-control:current $caps)
           (case $worlds
             ((($value) (DispatchWorldCapture $space $caps $value))
              ($many (tcalc:dispatch-world-invalid world $many))))
           TCalc:Stale)))
      ($bad $bad))))

(= (dispatch-world:service (DispatchWorldProgram $language $names $compiled $interface)
                           $capture $mode $arm $saved (service $sort $operation $reply))
   (let $term (apply $operation (LCons (apply $arm LNil) (LCons (gslt:decode $saved) LNil)))
     (if (occ:object-at $language $sort $term)
         (case (occ:prepare $compiled $names $sort $term True)
           (((Ok (plan $done $rules $count $start))
             (DispatchWorldGuest (DispatchWorldProgram $language $names $compiled $interface)
               $capture $mode $arm $saved $reply (DispatchGuestPlan $done $rules $count)
               (OccFrontier all (LCons $start LNil)) LNil))
            ($bad $bad)))
         (tcalc:dispatch-world-invalid service $term))))

(= (dispatch-world:advance-guest $guest $frontiers $work)
   (case $guest
     (((DispatchWorldGuest $program $capture $mode $arm $saved $reply
         (DispatchGuestPlan $done $rules $count) (OccFrontier $query $states) $answers)
       (let $result (occ:advance $done $rules "" $count $query $frontiers $work $states)
         (case $result
           (((OccProgress $values exhausted none $spare)
             (dispatch-world:guest-reply $program $capture $mode $arm $saved $reply
               (gslt:append $answers $values) $spare $work))
            ((OccProgress $values pending (OccFrontier $remaining $frontier) $_spare)
             (let $seen (gslt:append $answers $values)
               (DispatchWorldGuestPaused
                 (DispatchWorldGuest $program $capture $mode $arm $saved $reply
                   (DispatchGuestPlan $done $rules $count) (OccFrontier $remaining $frontier) $seen)
                 $seen)))
            ($bad $bad)))))
      ($bad $bad))))

; Use the epoch captured before running the guest. All plans here are
; read-only acknowledgements or one atomic occurrence replacement.
(= (dispatch-world:prepare (DispatchWorldPublication $space $caps $saved $port) $change $answer)
   (let* (($plan (case $change
                   ((keep ((read $space (dispatch-world $saved))))
                    ((write $next) ((take $space (dispatch-world $saved))
                                    (make $space (dispatch-world $next)))))))
          ($protected (tc-control:protect $plan $caps)))
     (case $port
       ((no-epoch
         (let $handle (work-new (tc-control:search $caps $protected $answer))
           (TCalc:Work $caps $handle)))
        (with-epoch
         (case $caps
           (((($_source $expected))
             (let* (($next (case $change ((keep $saved) ((write $v) $v))))
                    ($handle (work-new (tc-control:search $caps $protected $answer
                                         (capture-epoch $space $expected)))))
               (DispatchWorldWork $space $next (TCalc:Work $caps $handle))))
            ($bad (TCalc:Fault (dispatch-world-capability $bad))))))))))

(= (dispatch-world:trial $program (trial $sort $live $private $miss $hit)
                        $capture $mode $arm $saved $frontiers $work)
   (let $op (if (== $mode immediate) $live $private)
     (dispatch-world:advance-guest
       (dispatch-world:service $program $capture $mode $arm $saved (service $sort $op (TrialReply $miss $hit)))
       $frontiers $work)))

(= (dispatch-world:guest-reply $_program $capture $mode $arm $_saved
                               (TrialReply $miss $hit) $items $_frontiers $_work)
   (case $items
     (((LCons (ap $head (cell $next nil)) LNil)
       (if (== $head $miss)
         (dispatch-world:prepare $capture (if (== $mode immediate) (write $next) keep)
           (dispatch-declined $arm))
         (tcalc:dispatch-world-fault trial-reply (tcalc:answers $items exhausted))))
      ((LCons (ap $head (cell $answer (cell $next nil))) LNil)
       (if (== $head $hit)
         (dispatch-world:prepare $capture (if (== $mode preview) keep (write $next))
           (dispatched $arm $answer))
         (tcalc:dispatch-world-fault trial-reply (tcalc:answers $items exhausted))))
      ($other (tcalc:dispatch-world-fault trial-replies $items)))))

(= (dispatch-world:guard $program (dispatch-interface (guard $sort $op $yes $no $pending) $trial)
                        $capture $mode $arm $saved $frontiers $work)
   (dispatch-world:advance-guest
     (dispatch-world:service $program $capture $mode $arm $saved
       (service $sort $op (GuardReply $yes $no $pending $trial))) $frontiers $work))

(= (dispatch-world:guest-reply $program $capture $mode $arm $saved
                               (GuardReply $yes $no $pending $trial) $items $frontiers $work)
   (case $items
     (((LCons (ap $head nil) LNil)
       (if (== $head $yes)
         (dispatch-world:trial $program $trial $capture $mode $arm $saved $frontiers $work)
         (if (== $head $no)
           (dispatch-world:prepare $capture keep (dispatch-declined $arm))
           (if (== $head $pending)
             (dispatch-world:prepare $capture keep (dispatch-suspended $arm))
             (tcalc:dispatch-world-fault guard-reply $head)))))
      ($other (tcalc:dispatch-world-fault guard-replies $items)))))

(= (tcalc:dispatch-world-arm $program $capture $mode $arm $budget)
   (let $result (dispatch-world:arm $program $capture $mode $arm $budget no-epoch)
     (case $result
       (((DispatchWorldGuestPaused $_ $answers) (tcalc:answers $answers pending))
        ($done $done)))))

(= (dispatch-world:arm (DispatchWorldProgram $language $names $compiled $interface)
                        $capture $mode $arm $budget $port)
   (if (is-member $mode (immediate preview speculative-commit))
     (case $capture
       (((DispatchWorldCapture $space $caps $saved)
         (if (tc-control:current $caps)
           (case (occ:limits $budget)
             (((Ok (limits $frontiers $work))
               (dispatch-world:guard (DispatchWorldProgram $language $names $compiled $interface)
                 $interface (DispatchWorldPublication $space $caps $saved $port)
                 $mode $arm $saved $frontiers $work))
              ($bad $bad)))
           TCalc:Stale))
        ($bad $bad)))
     (tcalc:dispatch-world-invalid mode $mode)))

(= (dispatch-world:resume-publication (DispatchWorldWork $space $next $work) $budget)
   (let $result (tcalc:resume-work $work $budget)
     (case $result
       (((TCalc:Committed (TCalc:Publication $answer $receipt))
         (case (work:committed-epoch $receipt)
           (((Work:SourceEpoch $owner $rev $deps)
             (TCalc:Committed $answer
               (DispatchWorldCapture $space (($space (Work:SourceEpoch $owner $rev $deps))) $next)))
            ($bad (TCalc:Fault $bad)))))
        ((TCalc:Committed (TCalc:PublicationFault $fault)) (TCalc:Fault $fault))
        ((TCalc:Committed TCalc:PublicationStale) TCalc:Stale)
        ((TCalc:Paused $more) (TCalc:Paused (DispatchWorldWork $space $next $more)))
        (TCalc:Stale TCalc:Stale)
        (TCalc:Exhausted TCalc:Exhausted)
        ($bad (TCalc:Fault $bad))))))

; Start with a captured world and an expression of arm names in authored
; order. Resume with a guest frontier allowance and a publication allowance.
; Advanced carries the declined reply, the committed capture and the next
; arm's continuation. Paused carries the current phase's continuation.
(= (tcalc:dispatch-world-start $program (DispatchWorldCapture $space $caps $saved) $mode $arms)
   (if (and (is-member $mode (immediate preview speculative-commit))
            (== (get-metatype $arms) Expression))
       (DispatchWorldRun $program (DispatchWorldCapture $space $caps $saved)
         $mode (gslt:tuple-list $arms) scan)
       (TCalc:Fault (dispatch-world-declaration $mode $arms))))

(= (tcalc:dispatch-world-resume
     (DispatchWorldRun $program (DispatchWorldCapture $space $caps $saved) $mode $arms scan)
     $guest-budget $commit-budget)
   (if (tc-control:current $caps)
     (case $arms
       ((LNil (TCalc:Exhausted (DispatchWorldCapture $space $caps $saved)))
        ((LCons $arm $rest)
         (let* (($capture (DispatchWorldCapture $space $caps $saved))
                ($phase (dispatch-world:arm $program $capture $mode $arm $guest-budget with-epoch)))
           (dispatch-world:arm-result $program $capture $mode $rest $phase $commit-budget)))))
     TCalc:Stale))

(= (tcalc:dispatch-world-resume
     (DispatchWorldRun $program (DispatchWorldCapture $space $caps $saved) $mode $rest (guest $phase))
     $guest-budget $commit-budget)
   (if (tc-control:current $caps)
     (case (occ:limits $guest-budget)
       (((Ok (limits $frontiers $work))
         (let $result (dispatch-world:advance-guest $phase $frontiers $work)
           (dispatch-world:arm-result $program (DispatchWorldCapture $space $caps $saved)
             $mode $rest $result $commit-budget)))
        ($bad (TCalc:Fault $bad))))
     TCalc:Stale))

(= (tcalc:dispatch-world-resume
     (DispatchWorldRun $program $capture $mode $rest (publish $work)) $_ $commit-budget)
   (dispatch-world:publish-arm $program $capture $mode $rest $work $commit-budget))

(= (dispatch-world:arm-result $program $capture $mode $rest $result $commit-budget)
   (case $result
     (((DispatchWorldWork $source $next $work)
       (dispatch-world:publish-arm $program $capture $mode $rest $result $commit-budget))
      ((DispatchWorldGuestPaused $phase $_)
       (TCalc:Paused (DispatchWorldRun $program $capture $mode $rest (guest $phase))))
      (TCalc:Stale TCalc:Stale)
      ($bad (TCalc:Fault $bad)))))

(= (dispatch-world:publish-arm $program $capture $mode $rest $work $budget)
   (let $result (dispatch-world:resume-publication $work $budget)
     (case $result
       (((TCalc:Committed (dispatch-declined $arm) $after)
         (TCalc:Advanced (dispatch-declined $arm) $after
           (DispatchWorldRun $program $after $mode $rest scan)))
        ((TCalc:Paused $more)
         (TCalc:Paused (DispatchWorldRun $program $capture $mode $rest (publish $more))))
        ($done $done)))))
