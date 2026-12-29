; Close a telescope of lets over the preceding values. Each expression
; keeps its binders. The ith value and its type can read the first i
; entries, with loose index 0 pointing to entry i - 1. The proof program
; must type every assignment before the body is used as a definition.
; Nothing is published by this operation.
!(bind! &assignment:next (new-state 0))
(= (assignment:begin) (change-state! &assignment:next 0))

; Keep short lets with ordinary type inference. Inspect no names here.
(= (assignment:long $expr $fuel)
   (if (== $fuel 0) true
       (let (Let $_x $_d $_type $_value $tail) (statement:term-at $expr)
         (assignment:long $tail (- $fuel 1)))))
(= (assignment:propose $t $v $m)
   (let* (($base (get-state &assignment:next)) (true (!= $base disabled))
          (true (assignment:long $v 64)) (true (statement:grounded $m))
          ; Never use partial tables after an unsuccessful instantiation.
          ($_reserve (change-state! &assignment:next disabled))
          ((End $n $body) (assignment:build $v $base 0))
          ($next (+ $base $n))
          ($_commit (change-state! &assignment:next $next))
          ($checks (of assignments (- $next 1)))
          ($value (if (lean-session:query-answered checkedAssignments $checks)
                     (assignment:body $t $body $base $n)
                     (if (lean-session:query-answered wrongAssignment $checks) WrongAssignment none)))
          (true (assignment:release $base $next)))
     $value))

; A failed instantiation leaves the ordinary declaration to be checked.
; Reserve the new entry only on success. In particular a loose index in
; the body must reach the scope check, not turn into a session error.
(= (assignment:body $t $body $base $n)
   (let* (($id (get-state &statement:next))
          ($entries ((app "@tuple" "Says" (of ie $t)
                      (app "@tuple" "Defined" (instantiate images $base $n (of ie $body)))))))
     (case (checker:enter made $id $entries)
       ((true (let* (($_note (statement:note made $id $entries))
                     ($_next (change-state! &statement:next (+ $id 1))))
                $id))
        ($_ none)))))

; Send short batches so the reader need not construct a syntax tree
; containing the entire telescope. All references point backwards.
(= (assignment:build $expr $base $n)
   (let* ((($m $body $values $checks) (assignment:batch $expr $base $n 64 () ()))
          ($first (+ $base $n)))
     (if (== $n $m) (End $n $body)
         (let* ((true (checker:enter images $first (reverse $values)))
                (true (checker:enter assignments $first (reverse $checks))))
           (if (< (- $m $n) 64) (End $m $body)
               (assignment:build $body $base $m))))))
(= (assignment:batch $expr $base $n $fuel $values $checks)
   (if (== $fuel 0) ($n $expr $values $checks)
       (case (statement:term-at $expr)
         (((Let $_x $_d $t $v $body)
           (let* (($id (+ $base $n))
                  ($tail (if (== $n 0) (app "@tuple" "NoAssignments") (of assignments (- $id 1))))
                  ($value (instantiate images $base $n (of ie $v)))
                  ($type (instantiate images $base $n (of ie $t)))
                  ($check (app "@tuple" "Assignment" $type (of images $id) $tail)))
             (assignment:batch $body $base (+ $n 1) (- $fuel 1)
                               (cons $value $values) (cons $check $checks))))
          ($_ ($n $expr $values $checks))))))
(= (assignment:release $first $end)
   (if (== $first $end) true
       (let* (($last (min $end (+ $first 128)))
              ($ids (assignment:ids $first $last ()))
              (true (checker:release assignments $ids))
              (true (checker:release images $ids)))
         (assignment:release $last $end))))
(= (assignment:ids $first $end $ids)
   (if (== $first $end) $ids
       (let $last (- $end 1) (assignment:ids $first $last (cons $last $ids)))))
