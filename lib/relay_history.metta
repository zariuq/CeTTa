; Journals for typed programs. The ordinary handle function needs no
; history. A journal is one ordered path, not a proof of receipt origin.
; Replay never calls a handler, even if a saved answer fails to check.
!(import! &self effects (AskFor Choose Fail Program Return))
!(import! &self direction (Left Right))

(= (history:closed $a)
   (case (get-metatype $a)
     ((Variable False)
      (Expression (foldl-atom $a True $ok $v (and $ok (history:closed $v))))
      ($else True))))
(= (history:record $handler $program)
    (history:enter (RecordWith $handler) $program ()))
(= (history:replay $program $journal)
    (if (history:closed $journal)
       (case $journal
          (((Journal $events $observed)
            (if (== (get-metatype $events) Expression)
                (history:enter (ReplayFrom $events $observed) $program ())
                Malformed))
           ($other Malformed)))
       Malformed))

(= (history:enter $mode $program $past)
   (case (type:normal $program)
     (((Normal (Program $Q $R $A) $checked) (history:walk $mode $checked $past))
      ((Normal $other $value) (NotAProgram $other))
      ($obligation $obligation))))

(= (history:finish (RecordWith $h) $past $out)
   (Journal (foldl-atom $past () $acc $e (cons-atom $e $acc)) $out))
(= (history:finish (ReplayFrom $events $expected) $past $out)
   (if (== $events ())
      (if (== $out $expected) (Replayed $out) (ChangedOutcome $out))
      TrailingEvents))
(= (history:walk $mode (Return $Q $R $A $x) $past)
   (history:finish $mode $past (Result $x)))
(= (history:walk $mode (Fail $Q $R $A) $past)
   (history:finish $mode $past Failed))
(= (history:walk (RecordWith $h) (Choose $Q $R $A $left $right) $past)
   (amb (history:walk (RecordWith $h) $left (cons-atom Left $past))
        (history:walk (RecordWith $h) $right (cons-atom Right $past))))
(= (history:walk (ReplayFrom $events $expected) (Choose $Q $R $A $left $right) $past)
   (if (== $events ()) MissingChoice
       (let ($e $rest) (decons-atom $events)
         (case $e
           ((Left (history:walk (ReplayFrom $rest $expected) $left $past))
            (Right (history:walk (ReplayFrom $rest $expected) $right $past))
            ($other WrongChoice))))))
(= (history:walk (RecordWith $h) (AskFor $Q $R $A $q $k) $past)
   (let $r ($h $q)
     (history:reply (RecordWith $h) $Q $R $A $q $k $r (cons-atom (Saw $q $r) $past))))
(= (history:walk (ReplayFrom $events $expected) (AskFor $Q $R $A $q $k) $past)
   (if (== $events ()) (MissingAnswer $q)
     (let ($e $rest) (decons-atom $events)
       (case $e
         (((Saw $actual $r)
            (if (== $q $actual)
                (history:reply (ReplayFrom $rest $expected) $Q $R $A $q $k $r $past)
                (ChangedRequest $q $actual)))
          ($other WrongEvent))))))
(= (history:reply $mode $Q $R $A $q $k $r $past)
   (case (type:check $r (App $R $q))
     (((Checked $T)
        (history:enter $mode
          (quote (App (Ann (Pi answer (App $R $q) (Program $Q $R $A)) $k) $r))
          $past))
      ((Rejected $why $term) (history:finish $mode $past (BadReply $q $why)))
      ($open (history:finish $mode $past (Waiting $q $open))))))

; Occurrence-sensitive ground of an event. In an exported graph each
; parent precedes its child; never expand an untrusted cycle recursively.
(= (history:has $ids $i)
   (foldl-atom $ids False $ok $j (or $ok (== $i $j))))
(= (history:extend $ids $more)
   (foldl-atom $more $ids $acc $id
      (if (history:has $acc $id) $acc (cons-atom $id $acc))))
(= (history:past $graph $i)
   (case (history:index $graph)
     (((Valid $size $rev)
       (if (if (history:number $i) (<= $i $size) False)
         (sort-atom
            (foldl-atom $rev (cons-atom $i ()) $ids (Event $id $parents $kind)
              (if (history:has $ids $id) (history:extend $ids $parents) $ids)))
         UnknownEvent))
      ($other $other))))
(= (history:number $i)
   (if (== (get-metatype $i) Grounded)
      (if (== (type:infer $i) (Typed Number))
          (and (== (- $i $i) 0) (and (> $i 0) (== (// $i 1) $i)))
          False)
      False))
(= (history:index $graph)
   (if (and (== (get-metatype $graph) Expression) (history:closed $graph))
      (if (== $graph ()) NotHistory
        (if (== (car-atom $graph) History)
          (foldl-atom (cdr-atom $graph) (Valid 0 ()) $s $e (history:add $s $e))
          NotHistory))
      NotHistory))

(= (history:add $s $e)
   (case ($s $e)
     ((((Valid $n $rev) (Event $id $parents $kind))
        (if (and (== $id (+ $n 1)) (== (get-metatype $parents) Expression))
            (if (foldl-atom $parents True $ok $j
                 (and $ok (if (history:number $j) (< $j $id) False)))
               (Valid $id (cons-atom $e $rev))
               InvalidParents)
            InvalidIndex))
      ($other InvalidHistory))))

; Project a saved request computation onto the same causal graph as a
; recorded world. Keep a shared read once. Each choice arm has its own
; event, even when both branches produce exactly the same observation.
(= (history:graph $saved)
   (case (history:visit $saved () (Events 1 ()))
     (((Events $next $rev)
       (cons-atom History (foldl-atom $rev () $xs $e (cons-atom $e $xs))))
      ($bad $bad))))

(= (history:visit $saved $parents $state)
   (case $state
     (((Events $i $rev)
       (case $saved
         (((Retained $keys $body) (history:visit $body $parents $state))
          ((ReadOnly $q $x $next)
           (history:visit $next ($i) (history:emit $state $parents (Saw $q $x))))
          ((MissingCode (ReadOnly $q $x $next) $why)
           (history:emit $state $parents (Blocked $q $why)))
          ((Returned $x) (history:emit $state $parents (Result $x)))
          (Failed (history:emit $state $parents Failed))
          ((Waiting (AskFor $Q $R $A $q $k)) (history:emit $state $parents (Awaiting $q)))
          ((Blocked (AskFor $Q $R $A $q $k) $why) (history:emit $state $parents (Blocked $q $why)))
          ((Asked (AskFor $Q $R $A $q $k) $x $next)
           (history:visit $next ($i) (history:emit $state $parents (Saw $q $x))))
          ((Fork $l $r)
           (case (history:visit $l ($i) (history:emit $state $parents Left))
             (((Events $j $more)
               (history:visit $r ($j) (history:emit (Events $j $more) $parents Right)))
              ($bad $bad))))
          ($other (Outside saved)))))
      ($bad $bad))))

(= (history:emit (Events $i $rev) $parents $event)
   (Events (+ $i 1) (cons-atom (Event $i $parents $event) $rev)))

; Select a single ancestry for the existing replay procedure. Validate
; the entire graph first. Only earlier event numbers can be followed.
(= (history:path $graph $i)
   (case (history:index $graph)
     (((Valid $size $rev)
       (if (if (history:number $i) (<= $i $size) False)
         (let (Event $id $parents $out) (index-atom $graph $i)
           (case $out
             (((Result $x) (history:tape $graph $parents () $out))
              (Failed (history:tape $graph $parents () $out))
              ((Awaiting $q) (history:tape $graph $parents () $out))
              ((Blocked $q $why) (history:tape $graph $parents () $out))
              ($other NotLeaf))))
         UnknownEvent))
      ($bad $bad))))

(= (history:tape $graph $parents $es $out)
   (case $parents
     ((() (case $out
            (((Awaiting $q) (Prefix $es $out))
             ((Blocked $q $why) (Prefix $es $out))
             ($finished (Journal $es $finished)))))
      (($i)
       (let (Event $id $next $step) (index-atom $graph $i)
         (case $step
           ((Left (history:tape $graph $next (cons-atom Left $es) $out))
            (Right (history:tape $graph $next (cons-atom Right $es) $out))
            ((Saw $q $x) (history:tape $graph $next (cons-atom $step $es) $out))
            ($other WrongEvent)))))
      ($many MultipleParents))))
