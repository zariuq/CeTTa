; Select a position during production, before a search policy
; chooses its answer. The same producer can have several observers.
!(import! &self relay_relations)
!(import! &self relay_stream)

(= (stream:positions $s $i)
   (case (stream:tick Nat $s)
     (((Tick $v $rest)
        (let $n (nat:read $v)
          (if (== $n Unresolved) (Unresolved head $i)
             (amb ($i $n) (stream:positions $rest (+ 1 $i))))))
      ($other $other))))
(= (stream:observe $s)
   (case (type:check $s (Stream Nat))
     (((Checked $T) (search (stream:positions $s 0)))
      ($other $other))))

(= (stream:project-row $s $i $limit)
   (if (>= $i $limit) (Pending position $i)
     (let $k (nat:term $i)
        (case (type:normal (Ref stream-project Nat $s $k))
          (((Normal Nat $answer) (nat:read $answer))
           ($other (Unresolved projection)))))))

; Re-read each supplied position by induction against the producer,
; not by trusting the displayed page. No assumption of coverage.
(= (stream:review $s $slice $limit)
   (if (and (ev:closed $slice) (set:nat $limit))
     (case $slice
       (((Slice $rows $picture)
          (if (relation:check $rows $picture)
            (case (type:check $s (Stream Nat))
              (((Checked $T)
                 (foldl-atom $rows (Agrees 0) $state ($i $v)
                   (case $state
                     (((Agrees $n)
                        (let $projected (stream:project-row $s $i $limit)
                          (if (set:nat $projected)
                            (if (== $v $projected) (Agrees (+ 1 $n))
                                (Different $i $v $projected))
                            $projected)))
                      ($other $other)))))
               ($other $other)))
            (Rejected table)))
        ((Deferred $rows $need) (Pending relation $need))
        ($other (Outside slice))))
     (Invalid review)))
