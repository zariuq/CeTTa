; A trusted owner holds one private task world. A worker gets a
; single pending turn, never the owner or a publication grant.
!(import! &self interface)
!(import-as! &self mathematics math)
!(import! &self numerals)

; A broken declaration must not prevent the owner from stopping a task.
(= (intent:valid $name $n)
   (and (== (get-metatype $name) Symbol) (numerals:integer? $n)))

(= (intent:start $name $n)
   (if (intent:valid $name $n)
       (world:recorded (quote ((Turn $name $n Idle))))
       (Outside task)))

; A world need not have been constructed here. In particular a
; negative balance would pass a test for nonzero credit indefinitely.
(= (intent:state $owner)
   (let $facts (world:facts $owner)
     (case $facts
       ((((Turn $name $n $prior)) (if (intent:valid $name $n) $facts InvalidTask))
        ($other $facts)))))

; A cut belongs to the task, not to the current choice of strategy.
; The old and new calls are data. In particular a retrieved operator
; cannot execute while the owner is authorizing an attempt.
; Creation and delivery of a worker are separate from asking it for
; a page. A private read proposal pins exactly this paid occurrence.
; Spending another turn (even for the same question) changes the cut.
(= (intent:launch $owner $call $request)
   (intent:begin $owner (intent:reserve $owner $call)
     (fn turn (let $m (math:freeze) (work:live (intent:review turn $m $request))))))

; A factory returns a live owner, e.g. a typed consultation. It is
; called only after charging the task. Its label is not a Call and
; cannot serve as authority to post a mathematical answer.
(= (intent:commission $owner $label $factory)
   (if (== (get-metatype $label) Symbol)
     (intent:begin $owner (intent:reserve-turn $owner (quote (Work $label))) $factory)
     (Outside label)))

(= (intent:begin $owner $draft $factory)
   (case $draft
     (((Draft $right $ticket)
       (case (commit $right $ticket)
         (((Committed ($turn))
            (let* (($watch (world:grant $owner (quote (Rule (read $turn) (,)))))
                   ($cut (propose $watch))
                   ($job (App $factory $turn)))
              (case $job
                (((NativeHandle "relay-work" $id)
                  (case (work:watch $job $watch $cut)
                    ((watching (Launched $job))
                     ($bad (Refused $bad)))))
                 ($bad (NotLaunched $bad))))))
          ($bad (Refused $bad)))))
      ($other $other))))

(= (intent:order $owner $call)
   (case (intent:reserve $owner $call)
     (((Draft $right $ticket) (Ready (fn request (intent:spend $right $ticket request))))
      ($bad $bad))))

(= (intent:reserve $owner $call)
   (case (scope:generalize $call)
     (((Contextual 0 (Call $f $early $late))
       (if (and (== (get-metatype $early) Expression) (== (get-metatype $late) Expression))
          (case (source:write atoms (quote (Source (Record $call))))
            (((Unreadable $why) (Outside data))
             ($text (intent:reserve-turn $owner $call))))
          (Outside arguments)))
      ((Contextual 0 $bad) (Outside call))
      ($open (Outside open)))))

(= (intent:reserve-turn $owner $call)
   (case (intent:state $owner)
     ((((Turn $name 0 $prior)) (HandBack $name))
      (((Turn $name $n $prior))
       (intent:dispatch $owner $name $n $prior $call))
      (((Stopped $name $n)) (Interrupted $name $n))
      (((Sent $name $value)) (Finished $name))
      ($bad (Outside task)))))

(= (intent:dispatch $owner $name $n $prior $call)
   (let* (($left (- $n 1))
          ($rule (quote (Rule (take (Turn $name $n $prior)) (Turn $name $left $call))))
          ($right (world:grant $owner $rule))
          ($ticket (propose $right)))
      (case (preview $ticket)
        ((((Turn $id $next $q)) (Draft $right $ticket))
         ($bad (Refused $ticket))))))

(= (intent:stop $owner)
   (case (intent:state $owner)
     ((((Turn $name $n $prior))
       (let $stop (world:grant $owner
                      (quote (Rule (take (Turn $name $n $prior)) (Stopped $name $n))))
          (commit $stop (propose $stop))))
      ($bad (Outside active)))))

(= (intent:ask $owner $call $request)
   (case (intent:order $owner $call)
     (((Ready $step) (App $step $request))
      ($bad $bad))))

; Spend before checking the program. A failed or paused consultation
; cannot continually replenish its own allowance by switching rules.
(= (intent:spend $right $ticket $request)
   (case (commit $right $ticket)
     (((Committed ((Turn $name $n $call)))
       (intent:review (quote (Turn $name $n $call)) (math:freeze) $request))
      ($bad (Refused $bad)))))

; A previous article is a suggestion. The current module replays it
; at the head selected by the owner, not one selected by the sender.
(= (intent:prepare $m $head $request)
   (case $request
     (((New $fuel) (interface:prepare-prefix $m $head $fuel))
      ((Again (Prefix $old $ask $result $proof) $fuel)
        (if (== $head $ask)
          (case (math:stamp $m)
            (((Signature $now)
              (interface:open-prefix $m $head (quote (Prefix $now $ask $result $proof)) $fuel))
             ($bad $bad)))
          (Rejected head)))
      ($bad (Outside request)))))

(= (intent:review $turn $m $request)
   (let* (((Turn $job $n (Call $f $early $late)) $turn)
          ($head (quote (Call $f $early ()))))
     (intent:apply $turn $late (intent:prepare $m $head $request))))

(= (intent:apply $turn $late $plan)
     (case $plan
       (((Prepared $method $use)
         (case (App $use (Supply $late))
           (((Prepared $p $done)
              (let $view (App $done View)
                (case (App $done Run)
                  (((Judged $id $ask (Normal $T $value))
                    (quote (Advice $turn $p $view $value)))
                   ($bad (Reconsider $turn $bad))))))
            ((Paused $why $left (Prepared $p $at))
             (let $view (App $at View)
               (quote (Repair $turn $p $view $why $left))))
            ($bad (Reconsider $turn $bad)))))
        ($bad (Reconsider $turn $bad)))))

; Strategies are ordinary trusted local programs, not proof objects.
; A strategy sees one report, without a task owner or publication right.
; It can change both the next question and the next strategy.
(= (intent:pursue $owner $call $policy $fuel)
   (intent:walk $owner $call $policy $fuel Empty Start))

(= (intent:walk $owner $call $policy $fuel $old $last)
   (case (intent:reserve $owner $call)
     (((Draft $right $ticket)
       (case (commit $right $ticket)
         (((Committed ((Turn $job $n (Call $f $early $late))))
           (let* (($turn (quote (Turn $job $n (Call $f $early $late))))
                  ($head (quote (Call $f $early ())))
                  ($source (math:document ()))
                  ((Via $route $plan) (intent:select $source $head $old $fuel))
                  ($result (intent:apply $turn $late $plan))
                  ($event (quote (Considered $route $result))))
              (case ($policy $event)
                (((Try $next $change)
                  (let $keep (case $plan
                           (((Prepared $proof $use) (Keep $source $head $plan))
                            ($bad Empty)))
                    (intent:walk $owner $next $change $fuel $keep $event)))
                 ((TryNew $next $change)
                   (intent:walk $owner $next $change $fuel Empty $event))
                 ((Return $why) (Back $why $event))
                 ($unknown (Back (Unresolved $unknown) $event))))))
          ($bad (Back (Refused $bad) $last)))))
      ($reason (Back $reason $last)))))

; Only a prepared method retained by this run can take the local path.
; A different mathematical document demands replay, even if the answer
; might turn out to be the same. A failed replay is observable.
(= (intent:select $source $head $old $fuel)
   (case $old
     (((Keep $before $ask (Prepared $proof $use))
       (if (== $head $ask)
         (if (== $source $before)
           (Via Local (Prepared $proof $use))
           (Via Replay (intent:prepare (module:install $source) $head (Again $proof $fuel))))
         (Via Switch (intent:prepare (module:install $source) $head (New $fuel)))))
      (Empty (Via Fresh (intent:prepare (module:install $source) $head (New $fuel)))))))

; Authorization is a new decision by the owner. Never apply a function
; sent back by a worker. Replay the exact application in today's module
; and recompute its public value before constructing a live premise.
(= (intent:authorize $owner $call $advice $budget)
   (case (scope:generalize (quote ($call $advice)))
     (((Contextual 0 ($q (Advice $turn $proof $view $value)))
       (case (intent:state $owner)
         ((((Turn $job $n $actual))
           (if (and (== $q $actual) (== $turn (quote (Turn $job $n $q))))
             (intent:verify $owner $job $turn $q $proof $view $value $budget)
             (Refused changed-turn)))
          ($bad (Refused inactive)))))
      ((Contextual 0 $bad) (Outside advice))
      ($open (Outside open)))))

(= (intent:verify $owner $job $turn $q $proof $view $value $budget)
   (let $m (math:freeze)
     (case (interface:replay-application $m $q $proof $view $budget)
       (((Application $sig $asked $raw (Has $checked $T))
         (case (module:query $m (quote (type:normal $checked)))
           (((Answers ((Normal $B $v)))
             (if (== $v $value)
                 (intent:license $owner $job $turn $q $T $v)
                 (Refused value)))
            ($bad (Refused $bad)))))
        ($bad (Refused $bad))))))

; The issuing Space checks the original call, including operands that
; beta reduction would discard. A declaration edit invalidates the grant.
(= (intent:license $owner $job $turn (Call $f $early $late) $T $value)
   (let* (($method (foldl-atom $early $f $g $x (quote (App $g $x))))
          ($full (foldl-atom $late $method $g $x (quote (App $g $x))))
          ($v (quote (Ann $T $value)))
          ($premise (quote (Has (Refl $v) (Id $T $full $v)))))
     (world:grant $owner (quote (Requires $premise (Rule (take $turn) (Sent $job $value)))))))
