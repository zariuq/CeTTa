; A single live cursor over a checked program and a proposed inspection.
; The participant supplies a letter, not a value or a verdict. The
; receiver opens it privately and reports selection without the payload.
!(import! &self inspect)
!(import! &self port)
!(import! &self pattern)
!(import! &self direction (Direction Left Right))
!(import-as! &self equations eqs)
!(import! &self family-equations (tel:app))
!(import! &self effects (AskFor Choose Fail Program Return))

; Pick the next requested constructor in preorder. Other constructors
; are internal work. A demand left over at either end is a mismatch.
(= (consult:next $index $constructor $i)
   (case (inspect:at $index $i)
     (((VisitAt $path $op)
       (if (== $op $constructor)
           (quote (Site $i $path $op))
           (case ($constructor $op)
             ((((Each $name $tag) (SelectedFields $tag $xs))
                (quote (ApplyAt $i $path $tag $xs)))
              ($other (consult:next $index $constructor (+ $i 1)))))))
      ($end $end))))

(= (consult:start $plan $args $constructor)
   (consult:launch (consult:client $plan $args $constructor)))

(= (consult:launch $ready)
   (case $ready
     (((Cursor $m $index $op $client ())
        (let* (($job (work:live (consult:walk $m $index $op 0 $client ())))
               ($_ (work:schedule $job dfs)))
          $job))
      ($other $other))))

(= (consult:client $plan $args $constructor)
   (let (Inspection $m $name $view) $plan
     (case $constructor
       (((Each $tag)
          (let $index (inspect:index (inspect:project $plan $args (cons-atom $tag ())))
             (case $index
               (((Span $n $op $uses $children) (quote (Cursor $m $index (Each $name $tag) Begin ())))
                ($other $other)))))
        ($simple
          (let $index (inspect:index (inspect:read $plan $args))
            (case $index
              (((Span $n $op $uses $children)
                 (consult:invoke $m $index $constructor (cons-atom $name $args)))
               ($other $other)))))))))

(= (consult:invoke $m $index $op $call)
    (case (module:query $m $call)
      (((Answers ($program)) (consult:open $m $index $op $program (cons-atom Ref $call)))
       ($other (quote (NoClient $other))))))

; Ask the frozen checker whether this very live result has the checked
; meaning before starting. This test does not execute its effects.
(= (consult:open $m $index $op $program $subject)
   (case (module:query $m (quote (type:normal $subject)))
      (((Answers ((Normal (Program $Q $R $A) $client)))
        (case (module:query $m (quote (type:equal (Program $Q $R $A) $program $client)))
          (((Answers ((Equal $T)))
             (quote (Cursor $m $index $op $client ())))
           ($other (quote (NotLinked $other))))))
       ($other (quote (NotProgram $other))))))

; Each composes one-question programs in order, discarding the
; intermediate return values, never the committed events. It uses
; the same scoped call and reply checks as a single whole program.
(= (consult:focus $m $index $op $i $client)
   (if (== $index Dialogue)
       (case $client
         (((AskFor $Q $R $A $q $k) (quote (Frame (Site $i () dialogue) $client)))
          ((Choose $Q $R $A $l $r) (quote (Frame (Junction $i) $client)))
          ($other (quote (Frame PastEnd $client)))))
       (consult:scheduled $m $index $op $i $client)))

(= (consult:scheduled $m $index $op $i $client)
   (let $site (consult:next $index $op $i)
     (case ($op $site)
        ((((Each $name $tag) (ApplyAt $n $path $tag $xs))
           (if (case $client ((Begin True) ((Return $Q $R $A $x) True) ($other False)))
               (let $call (cons-atom $name (cons-atom (tel:app $tag $xs) ()))
                 (case (consult:invoke $m $index $op $call)
                    (((Cursor $module $span $kind $next ())
                       (quote (Frame (Site $n $path $tag) $next)))
                     ($bad (quote (Frame $site $bad))))))
               (quote (Frame $site ExcessDemand))))
         ($other (quote (Frame $site $client)))))))

(= (consult:walk $m $index $op $i $previous $past)
   (let (Frame $site $client) (consult:focus $m $index $op $i $previous)
     (case $client
       (((AskFor $Q $R $A $q $k)
          (case $site
            (((Site $at $path $tag)
               (let* (($request (quote (Consult $at $path $tag $q)))
                      ($resume (fn step (let (Step $event $next) step
                         (consult:walk $m $index $op (+ $at 1) $next (cons-atom $event $past))))))
                 (consult:invite (Port $m $client $resume) $request Initial)))
             ($bad (quote (MissingVisit $q $bad))))))
        ((Return $Q $R $A $x)
           (if (== $site PastEnd)
              (let $events (inspect:reverse $past) (quote (Finished $x $events)))
              (quote (UnusedVisit $site))))
        ((Fail $Q $R $A)
           (if (== $index Dialogue)
               (let $events (inspect:reverse $past) (quote (Stopped $events))) Failed))
        ((Choose $Q $R $A $p $r)
           (if (== $index Dialogue)
               (consult:fork $m $i $client $past)
               ChoiceRequired))
        ($other (quote (Unresolved $other)))))))

; A single checked question for a local controller. Only the receiver
; supplies the continuation. A letter contains data, never this code.
(= (consult:exchange $m $i $tag $program $resume)
   (case (module:query $m (quote (type:normal $program)))
     (((Answers ((Normal (Program $Q $R $A) (AskFor $qtype $reply $answer $q $k))))
        (let* (($client (quote (AskFor $qtype $reply $answer $q $k)))
               ($request (quote (Consult $i () $tag $q))))
          (consult:invite (Port $m $client $resume) $request Initial)))
      ($bad (quote (NotQuestion $bad))))))

(= (consult:invite $state $request $why)
   (let* (((Port $m (AskFor $Q $R $A $q $k) $resume) $state)
          ($ty (port:fibre $Q $R $q))
          ((Mailbox $key $address) (mail:new)))
      (amb (quote (Question $request $why $m $ty $address $input))
           (let $letter (superpose $input)
              (consult:select $state $request (mail:open $key $letter $request))))))

(= (consult:select $state $request $grant)
   (if (== $grant unauthorized)
       (consult:invite $state $request WrongInvitation)
       (let $p (propose $grant)
         (case $p
            ((no-match (consult:invite $state $request Unavailable))
             (revoked (consult:invite $state $request revoked))
             (changed-theory (consult:invite $state $request changed-theory))
             ($offer
               (amb (quote (Selected $request $confirm))
                    (if $confirm
                       (consult:publish $state $request (commit $grant $offer))
                       (consult:invite $state $request Declined)))))))))

(= (consult:publish $state $request $result)
    (case $result
       (((Committed ((Delivered $target $sender $value)))
          (if (== $target $request)
              (consult:advance $state $request $sender $value)
              WrongRequest))
        ((Committed $other) WrongDelivery)
        ($reason (consult:invite $state $request $reason)))))

; The same step is used on live delivery and pure re-reading. Keep
; the submitted syntax as well as what it denotes at this question.
(= (consult:step $m (AskFor $Q $R $A $q $k) $request $sender $raw)
   (let $ty (port:fibre $Q $R $q)
     (case (module:query $m (quote (type:normal (Ann $ty $raw))))
       (((Answers ((Normal $T $value)))
          (case (port:continue $m $Q $R $A $q $k $raw)
             (((Answers ((Normal (Program $Q $R $A) $next)))
               (quote (Step (Observed $request $sender $raw $T $value) $next)))
              ($bad (quote (NotApplied $request $bad))))))
        ($bad (quote (NotDecoded $request $bad)))))))

(= (consult:advance (Port $m $client $resume) $request $sender $raw)
   (case (consult:step $m $client $request $sender $raw)
     (((Step $event $next)
       (amb $event (App $resume (quote (Step $event $next)))))
      ($bad $bad))))

; Each uninterrupted turn can yield one observation followed by
; either a question or a result. Asking for a third answer reaches
; the wait or the end. On a pause retain that turn's partial page.
(= (consult:pull $job $budget)
   (consult:more $job (Page () paused) $budget))
(= (consult:more $job $partial $budget)
   (case $partial
     (((Page $prior paused)
       (let $next (if (== $budget Unbounded) (take $job 3) (take $job 3 $budget))
         (case $next
           (((Page $events $phase)
              (let $all (eqs:append $prior $events) (quote (Page $all $phase))))
            ($stopped $stopped)))))
      ($other $other))))

(= (consult:prompt $page)
   (case $page
     (((Page ((Observed $visit $who $raw $type $value) $next) waiting)
         (quote (Page ($next) waiting)))
      ((Page ((Chose $i $side) $next) waiting)
         (quote (Page ($next) waiting)))
      ($other $other))))

(= (consult:events $page)
   (case $page
     (((Page $events paused) paused)
      ((Page $events $status)
       (filter-atom $events $e
          (case $e (((Observed $visit $who $raw $type $value) True)
                    ((Chose $i $side) True) ($other False)))))
      ($other $other))))

; Only the participant keeps the offer. Pass just consult:letter to
; the receiver. The two permitted transitions consume the same Open.
(= (consult:offer $page $sender $value $license)
    (case (consult:prompt $page)
      (((Page ((Question $request $why $m $ty $addr $slot)) waiting)
        (case (scope:generalize (quote ($sender $value $license)))
          (((Contextual 0 $closed)
             (case (module:query $m (quote (type:check $value $ty)))
               (((Answers ((Checked $T)))
                   (consult:issue $addr $request $sender $value $license))
                ((Answers ((Rejected $why $term))) (BadReply $why))
                ($other (quote (WaitingForEvidence $other))))))
           ($bad OpenOffer))))
       ($other NotAsking))))

; Discriminate the issuer's result here only. The receiver checks the
; actual letter, address and request with mail:open, not the text.
(= (consult:issue $addr $request $sender $value $license)
   (let* (($world (world:recorded (quote ((Open)))))
          ($letter (world:grant $world
                     (quote (Requires $license
                        (Rule (take (Open)) (Delivered $request $sender $value))))
                     (quote (For $addr $request)))))
     (if (case $letter (((NativeHandle "relay-mail-letter" $id) True) ($refusal False)))
         (let* (($stop (world:grant $world (quote (Rule (take (Open)) (Withdrawn)))))
                ($lock (world:seal $world)))
            (if (== $lock sealed)
                (quote (Offer $world $letter $stop)) NotSealed))
         (quote (NotIssued $letter)))))

(= (consult:letter (Offer $world $letter $stop)) $letter)
(= (consult:state (Offer $world $letter $stop)) (world:facts $world))
(= (consult:withdraw (Offer $world $letter $stop))
    (case (propose $stop)
       ((no-match AlreadyDecided)
        ($p (commit $stop $p)))))

(= (consult:describe $page)
   (case (consult:prompt $page)
      (((Page ((Question $request $why $m $ty $addr $slot)) waiting)
           (quote (Asked $request $why)))
       ((Page ((Selected $request $confirm)) waiting) (quote (Selected $request)))
       ((Page ((Junction $i $m $client $slot)) waiting) (consult:options $i $client))
       ($other $other))))

(= (consult:submit $work $page $letter)
   (case (consult:prompt $page)
      (((Page ((Question $request $why $m $ty $addr $slot)) waiting)
            (work:input $work $slot (cons-atom $letter ())))
       ($other NotAsking))))

(= (consult:decide $work $page $approve)
   (case (consult:prompt $page)
      (((Page ((Selected $request $confirm)) waiting)
         (case $approve
           ((Continue (work:input $work $confirm True))
            (Decline (work:input $work $confirm False))
            ($other NoDecision))))
       ($other NotSelected))))

; Replay never opens a mailbox or issues a grant. A prefix can still
; fit when the next question or the result changes. It certifies
; compatibility of data, not the origin or permission to act on it.
(= (consult:replay $plan $args $op $events)
   (if (and (== (get-metatype $events) Expression) (pattern:closed $events))
     (case (consult:client $plan $args $op)
       (((Cursor $m $index $op $client ())
          (consult:read $m $index $op 0 $client $events))
        ($other $other)))
     MalformedHistory))

(= (consult:read $m $index $op $i $previous $events)
   (let (Frame $site $client) (consult:focus $m $index $op $i $previous)
     (case ($client $site)
        ((((AskFor $Q $R $A $q $k) (Site $at $path $tag))
          (let $request (quote (Consult $at $path $tag $q))
            (if (== $events ())
                (quote (Next $request))
                (let ($e $rest) (decons-atom $events)
                    (case $e
                       (((Observed $old $sender $raw $type $value)
                          (if (== $old $request)
                              (case (consult:step $m $client $request $sender $raw)
                                (((Step $now $next)
                                   (if (== $now $e)
                                       (consult:read $m $index $op (+ $at 1) $next $rest)
                                       (quote (ChangedReading $request))))
                                 ($bad $bad)))
                              (quote (ChangedRequest $request $old))))
                        ((Chose $at $direction)
                            (quote (ExpectedReading $request $e)))
                        ($bad MalformedHistory)))))))
         (((Return $Q $R $A $x) PastEnd)
            (if (== $events ()) (quote (Replayed $x)) TrailingEvents))
         (((Fail $Q $R $A) $any) (if (== $events ()) Failed TrailingEvents))
         (((Choose $Q $R $A $l $r) (Junction $at))
             (consult:branch $m $op $at $client $events))
         (((Choose $Q $R $A $l $r) $any) ChoiceRequired)
         ($other (quote (ScheduleMismatch $site)))))))

; At a fork no letter has been solicited from either side. Give the
; controller the alternatives as inert terms. Only one input wakes
; the continuation. A choice counts even if its two arms are equal.
(= (consult:fork $m $i (Choose $Q $R $A $l $r) $past)
   (amb (quote (Junction $i $m (Choose $Q $R $A $l $r) $slot))
        (if $slot
            (consult:chosen $m $i $past Left $l)
            (if (== $slot False) (consult:chosen $m $i $past Right $r) NoDecision))))

(= (consult:chosen $m $i $past $side $next)
   (let $event (quote (Chose $i $side))
      (amb $event (consult:walk $m Dialogue Path (+ $i 1) $next (cons-atom $event $past)))))

(= (consult:head $arm)
   (case $arm
     (((AskFor $Q $R $A $q $k) (quote (Ask $q)))
      ((Return $Q $R $A $x) Done)
      ((Fail $Q $R $A) Failed)
      ((Choose $Q $R $A $l $r) More)
      ($other Unresolved))))
(= (consult:options $i (Choose $Q $R $A $l $r))
   (let* (($a (consult:head $l)) ($b (consult:head $r)))
     (quote (Options $i $a $b))))

(= (consult:choose $job $page $side)
   (case (consult:prompt $page)
     (((Page ((Junction $i $m $client $slot)) waiting)
        (if (== $side Left) (work:input $job $slot True)
            (if (== $side Right) (work:input $job $slot False) NoDecision)))
      ($other NotChoosing))))

; A selector is a mathematical function of the two typed arms. Rechecking
; a selector on today's menu is stronger than accepting the path taken.
(= (consult:rank $m (Choose $Q $R $A $l $r) $policy)
   (let* (($T (quote (Program $Q $R $A)))
          ($f (quote (Ann (Pi left $T (Pi right $T Direction)) $policy))))
     (case (module:query $m (quote (type:normal (App (App $f $l) $r))))
       (((Answers ((Normal Direction Left))) Left)
        ((Answers ((Normal Direction Right))) Right)
        ($other (quote (Undecided $other)))))))

(= (consult:branch $m $mode $i $client $events)
   (if (== $events ()) (consult:options $i $client)
     (let ($e $rest) (decons-atom $events)
       (case $e
         (((Chose $at $side)
            (if (and (== $i $at) (or (== $side Left) (== $side Right)))
               (let $vote (case $mode
                     ((Path $side) ((By $policy) (consult:rank $m $client $policy))))
                 (if (== $vote $side)
                    (let (Choose $Q $R $A $l $r) $client
                      (consult:read $m Dialogue $mode (+ $i 1)
                         (if (== $side Left) $l $r) $rest))
                    (case $vote
                      (((Undecided $why) $vote)
                       ($changed (quote (DifferentChoice $i $side $vote)))))))
               WrongChoice))
          ((Observed $request $who $raw $type $value)
            (quote (ExpectedChoice $i $request)))
          ($bad WrongChoice))))))
