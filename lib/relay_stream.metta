(: Stream (Inductive 1 (Pi A (Sort 0) (Sort 1))
   (Constructors
     (Unfold (Pi A (Sort 0) (Pi S (Sort 0) (Pi seed S
        (Pi step (Pi i S (Sigma value A S)) (Stream A)))))))))
(: next (Definition
   (Pi A (Sort 0) (Pi stream (Stream A) (Sigma value A (Stream A))))
   (fn A (fn stream
     (IndG Stream (Params A) (fn s (Stream A) (Sigma value A (Stream A)))
       (Cases (Case Unfold (fn S (fn state (fn move
         (Pair (Fst (App move state)) (Unfold A S (Snd (App move state)) move)))))))
       (Indices) stream)))))

; An observation exposes exactly one state transition. The tail remains
; a value, so this definition does not need an unguarded recursive type.
(= (stream:tick $A $s)
   (case (type:normal (Ref next $A $s))
      (((Normal $type (Pair $value $rest)) (Tick $value $rest))
       ($other (Unresolved $other)))))

; Every successful turn has an output alternative. Use search and take
; to observe finite pieces, not an exhaustive collapse.
(= (stream:run $A $s)
    (case (stream:tick $A $s)
      (((Tick $value $rest) (amb $value (stream:run $A $rest)))
       ($other $other))))

; The final row of a private queue is the producer. Each firing replaces
; it by one numbered sample and the next cursor. Earlier samples stay put.
(= (stream:buffer $A $s)
   (case (type:normal (Ann (Stream $A) $s))
     (((Normal $type $state)
       (let* (($q (new-space queue))
              ($_ (add-atom $q (Cursor 1 $A $state))))
         $q))
      ($other (Unresolved $other)))))

(= (stream:emit $q)
   (if (== (get-type $q) (Typed (Space queue)))
     (let (Cursor $i $A $s) (match $q (Cursor $j $T $t) (Cursor $j $T $t))
       (case (stream:tick $A $s)
         (((Tick $x $rest)
           (let* (($next (+ 1 $i))
                  (2 (count (transform:commit-one $q (take (Cursor $i $A $s))
                              (, (Sample $i $x) (Cursor $next $A $rest))))))
             (Queued $i)))
          ($other $other))))
     InvalidBuffer))

; Select a single occurrence even with fair scheduling. If another reader
; removes it before the firing, this call cannot take its successor.
(= (stream:deliver $q $to)
   (if (or (== $q $to) (not (== (get-type $to) (Typed (Space queue)))))
     InvalidReceiver
     (case (space:queue:peek $q)
       (((Cursor $i $T $s) Idle)
        ((Sample $i $x)
         (let 1 (count (transform:commit-one $q (take (Sample $i $x)) (Sample $i $x) $to))
           (Delivered $i)))))))

; Compare at most budget pairs of heads. Equality needs a repeat of
; the entire pair of states in one fixed theory. Seeing the same head
; twice does not suffice.
(= (stream:find $states $pair)
    (foldl-atom $states None $result (Visit $i $old)
      (if (== $pair $old) (Found $i) $result)))
(= (stream:compare $A $p $q $budget)
    (case (type:normal (Ann (Stream $A) $p))
      (((Normal $x $u)
         (case (type:normal (Ann (Stream $A) $q))
           (((Normal $y $v) (stream:loop $A $u $v $budget 0 ()))
            ($error (Unresolved $error)))))
       ($error (Unresolved $error)))))

(= (stream:loop $A $p $q $limit $i $seen)
   (let $pair (StatePair $p $q)
     (case (stream:find $seen $pair)
       (((Found $j) (Cycle $j (- $i $j)))
        (None (if (>= $i $limit) (Open $i)
               (case (stream:tick $A $p)
                 (((Tick $x $u)
                   (case (stream:tick $A $q)
                     (((Tick $y $v)
                        (case (type:equal $A $x $y)
                          (((Equal $T)
                             (stream:loop $A $u $v $limit (+ $i 1)
                               (cons-atom (Visit $i $pair) $seen)))
                           ((Rejected not-convertible $term) (Different $i $x $y))
                           ($other (Unresolved $other)))))
                      ($error $error))))
                  ($error $error)))))))))

; Public mathematical observations are functions of the position.
; Stream is the producer's inspectable machine, not a hidden package.
(: Signal (Definition (Pi A (Sort 0) (Sort 0)) (fn A (Pi n Nat A))))
(: stream-project (Definition
   (Pi A (Sort 0) (Pi s (Stream A) (Ref Signal A)))
   (fn A (fn s (fn n
     (App (IndG Nat (Params) (fn k (Pi t (Stream A) A))
            (Cases (Case zero (fn t (Fst (Ref next A t))))
                   (Case succ (fn k (fn go (fn t (App go (Snd (Ref next A t))))))))
            (Indices) n)
          s))))))
(: signal-head (Definition
   (Pi A (Sort 0) (Pi s (Ref Signal A) A))
   (fn A (fn s (App s zero)))))
(: signal-tail (Definition
   (Pi A (Sort 0) (Pi s (Ref Signal A) (Ref Signal A)))
   (fn A (fn s (fn n (App s (succ n)))))))
(: stream-project-head (Definition
   (Pi A (Sort 0) (Pi s (Stream A)
      (Id A (Ref signal-head A (Ref stream-project A s)) (Fst (Ref next A s)))))
   (fn A (fn s (Refl (Fst (Ref next A s)))))))
(: stream-project-tail (Definition
   (Pi A (Sort 0) (Pi s (Stream A) (Pi n Nat
      (Id A (App (Ref signal-tail A (Ref stream-project A s)) n)
            (Ref stream-project A (Snd (Ref next A s)) n)))))
   (fn A (fn s (fn n (Refl (Ref stream-project A (Snd (Ref next A s)) n)))))))
