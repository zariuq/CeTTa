; Run one authored dispatch arm against a captured live world. The CEK
; observer must finish with a single guest reply. The caller advances its
; publication with tcalc:resume-work before selecting the next arm.
; A world space holds one (dispatch-world ENCODED-STORE) occurrence.

!(import! &self "tcalc_gslt_cek_occurrences.metta")
!(import! &self (library lib_tcalc_control))

(= (tcalc:dispatch-world-load $path $theory $library)
   (tcalc:dispatch-world-load $path $theory $library
     (dispatch-interface
       (guard "Guard" "GuardOf" "Proceed" "Skip" "Suspend")
       (trial "Trial" "LiveTrial" "PrivateTrial" "Miss" "Hit"))))

(= (tcalc:dispatch-world-load $path $theory $library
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
          ($bad (tcalc:dispatch-world-refused equations $bad)))))
      ($bad $bad))))

(= (tcalc:dispatch-world-capture $space)
   (case (tc-control:capture ($space))
     (((TCalc:Sources $caps)
       (let $worlds (collapse (match $space (dispatch-world $world) $world))
         (if (tc-control:current $caps)
           (case $worlds
             ((($value) (DispatchWorldCapture $space $caps $value))
              ($many (tcalc:dispatch-world-refused world $many))))
           TCalc:Stale)))
      ($bad $bad))))

(= (dispatch-world:service (DispatchWorldProgram $language $names $compiled $_interface)
                           $sort $operation $arm $saved $frontiers $work)
   (let $term (apply $operation (LCons (apply $arm LNil) (LCons (gslt:decode $saved) LNil)))
     (if (occ:object-at $language $sort $term)
         (occ:installed $compiled $names $sort $term all $frontiers $work "" True)
         (tcalc:dispatch-world-refused service $term))))

; Use the epoch captured before running the guest. All plans here are
; read-only acknowledgements or one atomic occurrence replacement.
(= (dispatch-world:prepare (DispatchWorldCapture $space $caps $saved) $change $answer)
   (let* (($plan (case $change
                   ((keep ((read $space (dispatch-world $saved))))
                    ((write $next) ((take $space (dispatch-world $saved))
                                    (make $space (dispatch-world $next)))))))
          ($protected (tc-control:protect $plan $caps))
          ($handle (work-new (tc-control:search $caps $protected $answer))))
     (TCalc:Work $caps $handle)))

(= (dispatch-world:trial $program (trial $sort $live $private $miss $hit)
                        $capture $mode $arm $saved $frontiers $work)
   (let* (($op (if (== $mode immediate) $live $private))
          ($reply (dispatch-world:service $program $sort $op $arm $saved $frontiers $work)))
     (case $reply
       (((tcalc:answers (LCons (ap $head (cell $next nil)) LNil) exhausted)
         (if (== $head $miss)
           (dispatch-world:prepare $capture (if (== $mode immediate) (write $next) keep)
             (dispatch-declined $arm))
           (tcalc:dispatch-world-refused trial-reply $reply)))
        ((tcalc:answers (LCons (ap $head (cell $answer (cell $next nil))) LNil) exhausted)
         (if (== $head $hit)
           (dispatch-world:prepare $capture (if (== $mode preview) keep (write $next))
             (dispatched $arm $answer))
           (tcalc:dispatch-world-refused trial-reply $reply)))
        ((tcalc:answers $items exhausted) (tcalc:dispatch-world-refused trial-replies $items))
        ($other $other)))))

(= (dispatch-world:guard $program (dispatch-interface (guard $sort $op $yes $no $pending) $trial)
                        $capture $mode $arm $saved $frontiers $work)
   (case (dispatch-world:service $program $sort $op $arm $saved $frontiers $work)
     (((tcalc:answers (LCons (ap $head nil) LNil) exhausted)
       (if (== $head $yes)
         (dispatch-world:trial $program $trial $capture $mode $arm $saved $frontiers $work)
         (if (== $head $no)
           (dispatch-world:prepare $capture keep (dispatch-declined $arm))
           (if (== $head $pending)
             (dispatch-world:prepare $capture keep (dispatch-suspended $arm))
             (tcalc:dispatch-world-refused guard-reply $head)))))
      ((tcalc:answers $items exhausted) (tcalc:dispatch-world-refused guard-replies $items))
      ($other $other))))

(= (tcalc:dispatch-world-arm (DispatchWorldProgram $language $names $compiled $interface)
                             $capture $mode $arm $budget)
   (if (is-member $mode (immediate preview speculative-commit))
     (case $capture
       (((DispatchWorldCapture $space $caps $saved)
         (if (tc-control:current $caps)
           (case (occ:limits $budget)
             (((Ok (limits $frontiers $work))
               (dispatch-world:guard (DispatchWorldProgram $language $names $compiled $interface)
                 $interface $capture $mode $arm $saved $frontiers $work))
              ($bad $bad)))
           TCalc:Stale))
        ($bad $bad)))
     (tcalc:dispatch-world-refused mode $mode)))
