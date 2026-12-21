; A private append-only given-clause run. Each nonempty kept clause
; acquires its ID once. The cursor is the first ID without a score.
; Age can consume an entry before the priority queue reaches it.
!(import! &self heap)

; The native pairing heap works in all three modes. Extended profiles
; can use a mutable priority Space under the same ordered key.
(= (agenda:empty heap) (Heap (heap:empty)))
(= (agenda:empty priority) (Queue (new-space priority) 0))
(= (agenda:insert (Heap $h) $key $id) (Heap (heap:insert $h $key $id)))
(= (agenda:insert (Queue $q $size) $key $id)
   (let $_add (add-atom $q (Entry $key $id)) (Queue $q (+ $size 1))))
(= (agenda:take (Heap $h))
   (case (heap:take $h)
     (((Heap:Item $_key $id $next) (Pop $id (Heap $next)))
      (Heap:Empty Drained))))
(= (agenda:take (Queue $q $size))
   (if (== $size 0) Drained
       (let (Entry $_key $id) (space:priority:pop $q)
         (Pop $id (Queue $q (- $size 1))))))

; A scorer only sees ground rows. Require one finite score per row,
; paired with its own ID in batch order. A bad batch retires the adviser.
(= (agenda:valid $rows $scores)
   (if (== $rows ()) (== $scores ())
       (if (== (get-metatype $scores) Expression)
           (if (== $scores ()) False
               (let* ((($row $more) (decons-atom $rows))
                      (($entry $rest) (decons-atom $scores)))
                 (if (gc:sized? $entry 2)
                     (let ($id $score) $entry
                       (if (and (== $id (car-atom $row)) (== (get-type $score) Number))
                           (if (or (isnan-math $score) (isinf-math $score)) False
                               (agenda:valid $more $rest))
                           False))
                     False)))
           False)))
(= (agenda:enqueue $q $rows $answers)
   (case $answers
     ((($scores)
        (if (agenda:valid $rows $scores)
            (foldl-atom $scores $q $queue $pair
              (let ($id $score) $pair (agenda:insert $queue ((- 0 $score) $id) $id)))
            ByAge))
      ($_other ByAge))))

; The constructor is trusted to supply exactly one row for each ID.
; It observes the clause at admission or a frozen input context.
(= (agenda:rows $kb (View $fn $ctx) $lo $hi $rows)
   (if (== $lo $hi) $rows
       (let* (($id (- $hi 1))
              ($w (match $kb (passive $id $weight) $weight))
              ($row ($fn $ctx $kb $id $w)))
         (agenda:rows $kb (View $fn $ctx) $lo $id (cons-atom $row $rows)))))
(= (agenda:push $kb $view $score $q $start $end)
   (if (or (== $start $end) (== $q ByAge)) $q
       (let* (($rows (agenda:rows $kb $view $start $end ()))
              ($answers (collapse ($score $rows))))
          (agenda:enqueue $q $rows $answers))))

; Carry the weight from the successful lookup to activation. No callback
; runs between that lookup and the update of this private search Space.
(= (agenda:oldest $kb $age $end)
   (if (>= $age $end) Drained
       (case (gc:available $kb $age)
         ((unavailable (agenda:oldest $kb (+ $age 1) $end))
          ($live $live)))))
(= (agenda:best $kb $q)
   (case (agenda:take $q)
      (((Pop $id $rest)
          (case (gc:available $kb $id)
            ((unavailable (agenda:best $kb $rest))
             ($live (Pop $live $rest)))))
       (Drained Drained))))
(= (agenda:select $kb $q $age $end $turn)
   (if (or (== $q ByAge) (== (% $turn 4) 3))
       (let (P $w $id) (agenda:oldest $kb $age $end) (Pick $id $w (+ $id 1) $q))
       (case (agenda:best $kb $q)
          (((Pop (P $w $id) $rest) (Pick $id $w $age $rest))
           (Drained (agenda:select $kb ByAge $age $end $turn))))))

; Before a refutation, each ID below next is active or passive.
; Test for a proof before testing the budget, as in gc:run.
(= (agenda:loop $kb $view $score $q $start $age $turn $limit)
   (let $stop (gc:run $kb 0)
     (if (== $stop out-of-fuel)
         (if (>= $turn $limit) out-of-fuel
             (let $end (match $kb (next $n) $n)
               (if (== $end $turn) (gc:run $kb 1)
                   (let* (($ready (agenda:push $kb $view $score $q $start $end))
                          ((Pick $id $w $oldest $rest) (agenda:select $kb $ready $age $end $turn))
                          ((given $_taken) (gc:activate $kb $id $w)))
                     (agenda:loop $kb $view $score $rest $end $oldest (+ $turn 1) $limit)))))
         $stop)))
(= (agenda:run $kb $view $score $kind $limit)
   (agenda:loop $kb $view $score (agenda:empty $kind) 0 0 0 $limit))
