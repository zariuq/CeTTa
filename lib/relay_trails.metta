; One route through a checked client, relative to a family of
; admissible responses. No enumeration of alternative routes.
!(import! &self session)
!(import! &self session (Access PathResult record-one))
!(import! &self port)
!(import! &self pattern)
!(import! &self nat)
!(import! &self direction (Direction Left Right))
!(import! &self empty (Void))
!(import-as! &self occurs hop)
!(import! &self occurs (Occurs position-of))
!(import! &self lists (cons List nil))
!(import! &self effects (AskFor Choose Fail Program Return))
!(import! &self results (AllResults))

(: turn-type (Definition
   (Pi L (Sort 0) (Pi B (Sort 0) (Pi d Direction (Sort 0))))
   (fn L (fn B (fn d
     (IndG Direction (Params) (fn s (Sort 0))
        (Cases (Case Left L) (Case Right B)) (Indices) d))))))

(: Trail (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
     (Pi E (Pi q Q (Pi r (App R q) (Sort 0))) (Pi p (Program Q R A) (Sort 0))))))
  (fn Q (fn R (fn A (fn E (fn p
    (IndG Program (Params Q R A) (fn s (Sort 0))
      (Cases
        (Case Return (fn x Unit))
        (Case Fail Void)
        (Case Choose (fn l (fn b (fn L (fn B
           (Sigma side Direction (Ref turn-type L B side)))))))
        (Case AskFor (fn q (fn k (fn answers
           (Sigma r (App R q) (Sigma witness (App (App E q) r) (App answers r))))))))
      (Indices) p))))))))

(: trace-one (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
     (Pi E (Pi q Q (Pi r (App R q) (Sort 0))) (Pi p (Program Q R A)
        (Pi t (Ref Trail Q R A E p) (Ref PathResult Q R A)))))))
  (fn Q (fn R (fn A (fn E (fn p
    (IndG Program (Params Q R A)
      (fn s (Pi t (Ref Trail Q R A E s) (Ref PathResult Q R A)))
      (Cases
        (Case Return (fn x (fn t (Pair (nil (Sigma q Q (App R q))) x))))
        (Case Fail (fn t (IndG Void (Params) (fn v (Ref PathResult Q R A))
                           (Cases) (Indices) t)))
        (Case Choose (fn l (fn b (fn L (fn B (fn t
          (App (IndG Direction (Params)
             (fn d (Pi u (Ref turn-type (Ref Trail Q R A E l) (Ref Trail Q R A E b) d)
                     (Ref PathResult Q R A)))
             (Cases (Case Left L) (Case Right B)) (Indices) (Fst t))
            (Snd t))))))))
        (Case AskFor (fn q (fn k (fn answers (fn t
           (Ref record-one Q R A q (Fst t)
              (App (App answers (Fst t)) (Snd (Snd t))))))))))
      (Indices) p))))))))

; A policy that holds for all results supplies a reason for any
; completed route. Each choice projects its own component.
(: reason-along (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
     (Pi E (Pi q Q (Pi r (App R q) (Sort 0))) (Pi P (Pi x A (Sort 0))
       (Pi p (Program Q R A) (Pi h (Ref AllResults Q R A P p)
         (Pi t (Ref Trail Q R A E p) (App P (Snd (Ref trace-one Q R A E p t)))))))))))
  (fn Q (fn R (fn A (fn E (fn P (fn p
    (IndG Program (Params Q R A)
      (fn s (Pi h (Ref AllResults Q R A P s)
         (Pi t (Ref Trail Q R A E s) (App P (Snd (Ref trace-one Q R A E s t))))))
      (Cases
        (Case Return (fn x (fn h (fn t h))))
        (Case Fail (fn h (fn t (IndG Void (Params)
          (fn v (App P (Snd (Ref trace-one Q R A E (Fail Q R A) v))))
          (Cases) (Indices) t))))
        (Case Choose (fn l (fn b (fn L (fn B (fn h (fn t
          (App (IndG Direction (Params)
             (fn d (Pi u (Ref turn-type (Ref Trail Q R A E l) (Ref Trail Q R A E b) d)
                     (App P (Snd (Ref trace-one Q R A E (Choose Q R A l b) (Pair d u))))))
             (Cases (Case Left (App L (Fst h))) (Case Right (App B (Snd h))))
             (Indices) (Fst t))
            (Snd t)))))))))
        (Case AskFor (fn q (fn k (fn proofs (fn h (fn t
           (App (App (App proofs (Fst t)) (App h (Fst t))) (Snd (Snd t))))))))))
      (Indices) p)))))))))

; Going back to a claim over every reply needs a way to cover
; each reply. A test on a restricted menu does not suffice.
(: cover-replies (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
     (Pi E (Pi q Q (Pi r (App R q) (Sort 0))) (Pi P (Pi x A (Sort 0))
       (Pi cover (Pi q Q (Pi r (App R q) (App (App E q) r))) (Pi p (Program Q R A)
         (Pi test (Pi t (Ref Trail Q R A E p) (App P (Snd (Ref trace-one Q R A E p t))))
             (Ref AllResults Q R A P p)))))))))
  (fn Q (fn R (fn A (fn E (fn P (fn cover (fn p
    (IndG Program (Params Q R A)
      (fn s (Pi test (Pi t (Ref Trail Q R A E s) (App P (Snd (Ref trace-one Q R A E s t))))
             (Ref AllResults Q R A P s)))
      (Cases
        (Case Return (fn x (fn test (App test ()))))
        (Case Fail (fn test ()))
        (Case Choose (fn l (fn b (fn L (fn B (fn test
           (Pair (App L (fn u (App test (Pair Left u))))
                 (App B (fn v (App test (Pair Right v)))))))))))
        (Case AskFor (fn q (fn k (fn proofs (fn test (fn r
           (App (App proofs r) (fn t (App test (Pair r (Pair (App (App cover q) r) t))))))))))))
      (Indices) p))))))))))

(: TrailLaw (Definition
   (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
     (Pi E (Pi q Q (Pi r (App R q) (Sort 0))) (Pi P (Pi x A (Sort 0))
       (Pi p (Program Q R A) (Pi t (Ref Trail Q R A E p)
          (Pi row (Ref PathResult Q R A) (Sort 0)))))))))
   (fn Q (fn R (fn A (fn E (fn P (fn p (fn t (fn row
      (Sigma h (Ref AllResults Q R A P p)
         (Sigma eq (Id (Ref PathResult Q R A) (Ref trace-one Q R A E p t) row)
           (App P (Snd row))))))))))))))

; The action is determined by the row checked against this proof.
; A slot is local to the menu at the question where it was chosen.
(= (trail:evidence $K $R $menu)
   (let* (($Q (quote (Access $K)))
          ($response (session:response $K $R))
          ($options (session:options $K $R $menu)))
      (quote (fn q (fn r (Occurs
         (App (Ann (Pi i $Q (Sort 0)) $response) q) r
         (App (Ann (Pi i $Q (List (App (Ann (Pi j $Q (Sort 0)) $response) i))) $options) q)))))))

; An open session supplies a predicate on replies in place of
; enumeration. The caller must provide a term in the indicated fibre.
(= (trail:as-open $session)
   (case $session
     (((Session $K $R $A $P $menu $client $proof)
        (let $E (trail:evidence $K $R $menu)
          (quote (OpenSession $K $R $A $P $E $client $proof))))
      ((OpenSession $K $R $A $P $E $client $proof) $session)
      ($bad (Outside session)))))
(= (trail:plan $session $path)
   (case (trail:as-open $session)
     (((OpenSession $K $R $A $P $E $client $proof)
        (trail:read $K $R $A $P $E $client $proof $path))
      ($bad (Outside session)))))
(= (trail:read $K $R $A $P $E $client $proof $path)
   (let* (($Q (quote (Access $K)))
          ($response (session:response $K $R))
          ($word (quote (Ref trace-one $Q $response $A $E $client $path))))
      (case (type:normal $word)
        (((Normal $type $row)
          (let* (($law (quote (Ref TrailLaw $Q $response $A $E $P $client $path $row)))
                 ($reason (quote (Ref reason-along $Q $response $A $E $P $client $proof $path)))
                 ($w (quote (Pair $proof (Pair (Refl $row) $reason)))))
            (case (type:check $w $law)
              (((Checked $T) (quote (SelectedPath $row (Has $w $law))))
               ($other $other)))))
         ($other $other)))))

; The result says selected, not an ordinal in a table that was not
; constructed. Retain the checked path separately for inspection.
(= (trail:compile $tag $program $path)
   (case (scope:generalize (quote (For $tag $program $path)))
     (((Contextual 0 $closed)
        (case (trail:plan $program $path)
          (((SelectedPath (Pair $events $answer) $premise)
             (case (session:row $tag selected $events $answer)
                (((Outside $why) (Outside $why))
                 ($rule (quote (Requires $premise (Transform ((step one) $rule) (observe Returned))))))))
           ($bad $bad))))
      ($open (Outside open)))))
(= (trail:grant $owner $tag $program $path)
   (case (trail:compile $tag $program $path)
     (((Requires $premise $rule) (world:grant $owner (quote (Requires $premise $rule))))
      ($bad $bad))))

; A cursor builds evidence. It does not own a world or issue a grant.
(= (trail:start $m $session)
   (case $session
     (((Session $K $R $A $P $menu $client $proof)
       (trail:begin $m $session $K $R $A $client))
      ((OpenSession $K $R $A $P $E $client $proof)
       (trail:begin $m $session $K $R $A $client))
      ($bad (Outside session)))))
(= (trail:begin $m $session $K $R $A $client)
   (let* (($reply (session:response $K $R))
          ($type (quote (Program (Access $K) $reply $A))))
     (case (module:query $m (quote (type:normal (Ann $type $client))))
        (((Answers ((Normal $t $p))) (quote (TrailCursor $m $session $p ())))
         ($bad (NotStarted $bad))))))
(= (trail:menu $m (Session $K $R $A $P $menu $client $proof) $q)
   (let* (($type (session:response $K $R))
          ($options (session:options $K $R $menu))
          ($ty (quote (Pi i (Access $K) (List (App (Ann (Pi j (Access $K) (Sort 0)) $type) i))))))
     (case (module:query $m (quote (type:normal (App (Ann $ty $options) $q))))
       (((Answers ((Normal (List $T) $vs))) (quote (Menu $T $vs)))
        ($bad (NotListed $bad))))))

; A prompt asks for a dependent pair: the answer, then the
; evidence required at precisely that answer.
(= (trail:required $Q $R $q $E)
    (let* (($ty (port:fibre $Q $R $q))
           ($law (quote (Pi i $Q (Pi x (App (Ann (Pi j $Q (Sort 0)) $R) i) (Sort 0))))))
       (quote (Sigma r $ty (App (App (Ann $law $E) $q) r)))))
(= (trail:menu $m (OpenSession $K $R $A $P $E $client $proof) $q)
   (let $ty (trail:required (quote (Access $K)) (session:response $K $R) $q $E)
      (case (module:query $m (quote (type:normal $ty)))
        (((Answers ((Normal (Sort $i) $t))) (quote (Provide $t)))
         ($bad (NotListed $bad))))))
(= (trail:nth $xs $i)
   (case $xs
     (((nil $T) (Outside position))
      ((cons $T $x $tail)
        (if (== $i 0) (quote (AtValue $x)) (trail:nth $tail (- $i 1))))
      ($neutral (Unresolved menu)))))
(= (trail:pending (TrailCursor $m $session $p $past))
   (case $p
     (((Return $Q $R $A $x) (quote (Reached $x)))
      ((Fail $Q $R $A) Failed)
      ((Choose $Q $R $A $l $r) (Fork Left Right))
      ((AskFor $Q $R $A $q $k) (let $menu (trail:menu $m $session $q) (quote (Question $q $menu))))
      ($rest (Unresolved program)))))

(= (trail:continue $m $session (AskFor $Q $R $A $q $k) $past $v $path)
   (case (port:continue $m $Q $R $A $q $k $v)
     (((Answers ((Normal (Program $t $f $a) $next)))
       (let $history (cons-atom (quote (Used $q $v $path)) $past)
         (quote (TrailCursor $m $session $next $history))))
      ($bad (NotContinued $bad)))))
(= (trail:answer $m $session $p $past $i)
   (let (AskFor $Q $R $A $q $k) $p
     (case (trail:menu $m $session $q)
        (((Menu $T $xs)
           (case (trail:nth $xs $i)
             (((AtValue $v)
               (trail:continue $m $session $p $past $v (hop:path $T $v $xs $i)))
              ($other $other))))
         ((Provide $t) (Outside position))
         ($bad $bad)))))
(= (trail:give $m $session $p $past $v $path)
   (let* (((OpenSession $K $G $B $P $E $client $proof) (trail:as-open $session))
          ((AskFor $Q $R $A $q $k) $p)
          ($ty (trail:required $Q $R $q $E)))
      (case (module:query $m (quote (type:normal (Ann $ty (Pair $v $path)))))
        (((Answers ((Normal $t (Pair $value $evidence))))
           (trail:continue $m $session $p $past $value $evidence))
         ((Answers ((Rejected $why $where))) (BadReply $why))
         ($rest (Unresolved $rest))))))
(= (trail:advance (TrailCursor $m $session $p $past) $pick)
   (case ($p $pick)
     ((((Choose $Q $R $A $l $r) Left)
       (let $history (cons-atom Left $past) (quote (TrailCursor $m $session $l $history))))
      (((Choose $Q $R $A $l $r) Right)
       (let $history (cons-atom Right $past) (quote (TrailCursor $m $session $r $history))))
      (((AskFor $Q $R $A $q $k) (At $i))
       (if (nat:integer? $i)
           (trail:answer $m $session $p $past $i) (Outside position)))
      (((AskFor $Q $R $A $q $k) (Give $v $witness))
       (if (pattern:closed $pick)
           (trail:give $m $session $p $past $v $witness) (Outside reply)))
      ($bad (Outside decision)))))

; A prefix can be copied. Reading a finished one checks the original
; program, not just the type of the last returned value.
(= (trail:resume $cursor $steps)
   (if (and (== (get-metatype $steps) Expression) (pattern:closed $steps))
       (foldl-atom $steps $cursor $s $step
         (case $s
           (((TrailCursor $m $session $p $past) (trail:advance $s $step))
            ($bad $bad))))
       (Outside steps)))
(= (trail:word $frames)
   (foldl-atom $frames () $t $frame
      (case $frame
        (((Used $q $v $p) (quote (Pair $v (Pair $p $t))))
         (Left (quote (Pair Left $t)))
         (Right (quote (Pair Right $t)))
         ($bad InvalidStep)))))
(= (trail:aligned $past $events)
   (let* (($items (foldl-atom $past () $rest $e
              (case $e
                (((Used $q $r $p) (cons-atom (quote (Pair $q $r)) $rest))
                 ($branch $rest)))))
          ($tail (foldl-atom $items $events $xs $item
              (case $xs
                (((cons $T $next $rest) (if (== $item $next) $rest Mismatch))
                 ($bad Mismatch))))))
      (case $tail (((nil $T) True) ($other False)))))
(= (trail:finish $cursor)
   (case $cursor
     (((TrailCursor $m $session (Return $a $b $c $x) $past)
         (let* (($path (trail:word $past))
                ((OpenSession $K $R $A $P $E $client $proof) (trail:as-open $session))
                ($response (session:response $K $R))
                ($read (quote (Ref trace-one (Access $K) $response $A $E $client $path))))
            (case (module:query $m (quote (type:normal $read)))
              (((Answers ((Normal $T (Pair $events $value))))
                  (if (trail:aligned $past $events)
                    (if (== $value $x) (quote (Complete $path $events $value)) ChangedResult)
                    ChangedHistory))
               ($bad (NotEstablished $bad))))))
      ((TrailCursor $m $s $p $past) (trail:pending $cursor))
      ($other $other))))

; A reusable prefix records actual questions and normalized answers.
; It contains no world, grant, or authority to repeat a delivery.
(= (trail:history (TrailCursor $m $session $p $past))
   (let $events (foldl-atom $past () $xs $e (cons-atom $e $xs))
     (quote (History $events))))
(= (trail:restore Exact $q $v $path)
    (quote (Give $v $path)))
(= (trail:restore (With $f) $q $v $path)
    ($f (quote (Used $q $v $path))))
(= (trail:again $mode (TrailCursor $m $s $p $past) $event)
   (case ($p $event)
     ((((AskFor $Q $R $A $q $k) (Used $asked $v $path))
         (if (== $q $asked)
            (let* (($cursor (quote (TrailCursor $m $s $p $past)))
                   ($step (trail:restore $mode $q $v $path)))
               (case (trail:advance $cursor $step)
                 (((TrailCursor $basis $a $next $log)
                    (let (Used $site $value $evidence) (car-atom $log)
                       (if (== $value $v)
                          (if (or (not (== $mode Exact)) (== $evidence $path))
                              (quote (TrailCursor $basis $a $next $log)) ChangedEvidence)
                          ChangedReply)))
                  ($bad $bad))))
            ChangedQuestion))
      (((Choose $Q $R $A $l $r) $side)
         (trail:advance (quote (TrailCursor $m $s $p $past)) $side))
      ($bad ChangedProgram))))

; Stop at the first discrepancy. Keep the newly validated prefix,
; and the untouched part of the old history including the failed step.
(= (trail:repeat $mode $cursor $xs)
   (if (== $xs ()) $cursor
     (case (trail:again $mode $cursor (car-atom $xs))
       (((TrailCursor $m $session $p $past)
         (trail:repeat $mode (quote (TrailCursor $m $session $p $past)) (cdr-atom $xs)))
        ($why (quote (Stopped $why $cursor (History $xs))))))))
(= (trail:replay $module $session $saved)
   (trail:review Exact $module $session $saved))
(= (trail:repair $module $session $saved $repair)
   (trail:review (quote (With $repair)) $module $session $saved))
(= (trail:review $mode $module $session $saved)
   (case $saved
      (((History $xs)
        (if (and (== (get-metatype $xs) Expression) (pattern:closed $xs))
           (case (trail:start $module $session)
             (((TrailCursor $m $s $p $past)
                (trail:repeat $mode (quote (TrailCursor $m $s $p $past)) $xs))
              ($bad $bad)))
           (Outside history)))
       ($bad (Outside history)))))

; A repair policy can nominate a new path, but the reply must still
; agree. The position policy asks the old proof for its index. This
; keeps an ordinal and value, not any external right or provenance.
(= (trail:by-position $m (Used $q $v $proof))
   (case (module:query $m (quote (type:infer $proof)))
     (((Answers ((Typed (Occurs $T $found $xs))))
        (if (== $found $v)
          (case (module:query $m (quote (type:normal (Ref position-of $T $v $xs $proof))))
           (((Answers ((Normal Nat $n))) (At (nat:read $n)))
            ($bad (Unresolved position))))
          ChangedReply))
      ($other (Outside position)))))
