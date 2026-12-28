; One checked guest frontier per exchange. The module supplies rules,
; the caller owns the task, and only the sender owns the offer.
!(import! &self guest)
!(import! &self consult)
!(import-as! &self mathematics math)
!(import-as! &self effects program)
!(import! &self relay (reverse))

(= (experiment:book $document)
   (case (guest:book $document)
     (((Book $pick)
       (let $m (math:freeze)
         (Lab (fn request
           (case request
             (((Prepare $name $plan $budget)
                (experiment:prepare $m (App $pick (quote (Open $name))) $plan () $budget))
              ((After $name $plan $events $budget)
               (case (scope:generalize $events)
                 (((Contextual 0 $history)
                    (if (== (get-metatype $history) Expression)
                      (experiment:prepare $m (App $pick (quote (Open $name))) $plan $history $budget)
                      MalformedHistory))
                  ($bad MalformedHistory))))
              ($bad (Outside request))))))))
      ($bad $bad))))

(= (experiment:prepare $m $guest $plan $prior $budget)
   (case $guest
     (((Guest $stamp $syntax $ask)
       (case (App $ask (quote (Query Infer (planType $plan) $budget)))
         (((Inferred $id (planType $p $ty) $proof)
           (let $rules (Session $m $ask $budget $ty)
             (Prepared (quote (Plan $id $p $ty $proof (Adopt $prior)))
               (fn turn (experiment:launch $rules $p $prior))
               (fn events (experiment:replay $rules $p events)))))
          ($bad (TypeUnproved $bad)))))
      ($bad $bad))))

(= (experiment:launch $rules $plan $prior)
   (let* (($work (work:live (experiment:walk $rules $plan 0 (Read $prior (Adopt $prior)))))
          ($_ (work:schedule $work dfs)))
      $work))

(= (experiment:replay $rules $plan $events)
   (case (scope:generalize $events)
     (((Contextual 0 $history)
       (if (== (get-metatype $history) Expression)
          (experiment:walk $rules $plan 0 (Read $history Only)) MalformedHistory))
      ($bad MalformedHistory))))

(= (experiment:walk $rules $plan $i $state)
   (let* (((Session $m $ask $budget $ty) $rules)
          ($mode (case $state
            (((Read () (Adopt $prefix)) (Live $prefix ()))
             ($other $other)))))
     (case (App $ask (quote (Query Infer (front $plan) $budget)))
       (((Inferred $id (front $p (EndPlan $out)) $proof)
         (case $mode
           (((Live $prefix $past) (let $events (reverse $past) (quote (Finished $out (Adopted $prefix) (Delivered $events)))))
            ((Read () Only) (quote (Replayed $out)))
            ((Read $extra $policy) TrailingEvents))))
        ((Inferred $id (front $p (AwaitReply $q $k)) $proof)
         (let $front (quote (AwaitReply $q $k))
           (case (App $ask (quote (Query Infer (sense $q) $budget)))
             (((Inferred $id (sense $d $reply) $evidence)
                (experiment:ask $rules $i $mode $front $q $reply))
              ($bad (PolicyUnproved $bad))))))
        ($bad (FrontUnproved $bad))))))

; The expected bit is a type constraint, not a received event.
(= (experiment:program $q $reply)
   (let $expected (== $reply Pass)
      (quote (program:AskFor Nat (fn i Nat (Sigma b Bool (Id Bool b $expected))) Bool $q
          (fn x (program:Return Nat (fn i Nat (Sigma b Bool (Id Bool b $expected))) Bool (Fst x)))))))

(= (experiment:ask $rules $i $mode $front $q $reply)
   (if (or (== $reply Pass) (== $reply Fail))
     (let* (((Session $m $ask $budget $ty) $rules)
            ($program (experiment:program $q $reply)))
       (case $mode
         (((Live $prefix $past)
           (consult:exchange $m $i measurement $program
            (fn step (let (Step $event $next) step
               (experiment:continue $rules $i $front $reply $next (Live $prefix (cons-atom $event $past)))))))
          ((Read $events $policy)
           (let $request (quote (Consult $i () measurement $q))
             (if (== $events ()) (quote (Next $request))
               (experiment:read $rules $i $front $reply $request $program $events $policy)))))))
     (Outside reply)))

(= (experiment:continue $rules $i $front $reply $next $mode)
   (let (Session $m $ask $budget $ty) $rules
     (case $next
       (((program:Return $Q $R Bool $bit)
         (if (== $bit (== $reply Pass))
           (case (App $ask (quote (Query Infer (resume $front $reply) $budget)))
             (((Inferred $id (resume $f $r $body) $article)
               (case (App $ask (quote (Query Check (planType $body $ty) $budget)))
                 (((Checked $stamp) (experiment:walk $rules $body (+ $i 1) $mode))
                  ($bad (TypeUnproved $bad)))))
              ($bad (ResumeUnproved $bad))))
           (ChangedReply $i)))
        ($bad (Outside result))))))

(= (experiment:read $rules $i $front $reply $request $program $events $policy)
   (let* (((Session $m $ask $budget $ty) $rules)
          (($event $rest) (decons-atom $events)))
     (case $event
       (((Observed $old $sender $raw $type $value)
         (if (== $request $old)
           (case (module:query $m (quote (type:normal $program)))
             (((Answers ((Normal $T $client)))
               (case (consult:step $m $client $request $sender $raw)
                 (((Step $now $next)
                   (if (== $now $event)
                     (experiment:continue $rules $i $front $reply $next (Read $rest $policy))
                     (ChangedReading $i)))
                  ($bad (ChangedReply $i)))))
              ($bad (Outside question))))
           (quote (ChangedRequest $request $old))))
        ($bad MalformedHistory)))))
