!(include "../../examples/relay/observations/queens_frontier.metta")

; Each known proposal gets a checked positive or negative witness.
(= (partial-table $known)
   (map-atom $known ($q $xs) (entry $q $xs)))

; Read the actual reason supplied with a refusal. Its row is one-based.
(= (collision-row (clash-col $_q $d $_xs)) $d)
(= (collision-row (clash-up $_r $d $_xs)) $d)
(= (collision-row (clash-down $_q $d $_xs)) $d)
(= (collision-row (clash-next $_q $_d $_r $_xs $tail)) (collision-row $tail))
(= (guard-observation $q $xs)
   (let* ((($key $reply) (entry $q $xs))
          ($kind (case $reply
                   (((accept $_c $_b $_clear) ClearPath)
                    ((reject $_c $_b $clash) (At (collision-row $clash))))))
          ($checked (type:check $reply (Verdict $key))))
     (Guard (safe $q 1 $xs) $kind (car-atom $checked))))

; Read an independent new run directly at its leaves, bypassing repair.
(= (fresh-row $row)
   (case $row
     (((Answered $b $_) (Answer $b))
      ((Pending (effects::AskFor $_q $_r $_a $proposal $_k) $_) (Question $proposal))
      ($other (Unexpected $other)))))

(= (display-row $row)
   (case $row
     (((Answer $b) (Answer (board $b)))
      ((Question (proposal $q $xs)) (Question (num:read $q) (board $xs)))
      ($other (Unexpected $other)))))

; The marker leaves one output line even if every branch was rejected.
(= (partial-queens $cols $n $xs $before $after)
   (let* (($old (partial-table $before))
          ($new (partial-table $after))
          ($saved (keep-decisions $cols $n $xs $old))
          ($weighted (weigh $cols $n $xs $old))
          ($staged (more-rows $new (ask-rows $cols $n $xs ())))
          ($updated (more-rows $new (ordered-rows $cols $n $xs $old)))
          ($fresh (open:save $new (search-rows $cols $n $xs))))
     (amb Marker
          (Staged (display-row (row-answer $staged)))
          (Revised (display-row (row-answer $updated)))
          (Compact (display-row (decisions $new $saved)))
          (Weighted (display-row (expand-copies (weights $new $weighted))))
          (let (Copies $count $row) (weights $new $weighted)
            (Copies $count (display-row $row)))
          (Fresh (display-row (fresh-row (open:rows $fresh)))))))

; A cut tests whether the old tree can be used as it stands. Repair
; can also reopen a failed branch. Observe the page before and after
; the edit even when both sets of final boards would be empty.
(= (ordered-queens $cols $n $xs $before $edits)
   (let* (($old (partial-table $before))
          ((BoardSearch $_ $tree) (path $cols $n $xs $old))
          ($rows (ordered-rows $cols $n $xs $old))
          ((Page $shown $_status) (available $rows))
          ($pages (map-atom $edits ($after $left $right)
            (let* (($new (partial-table $after))
                   ($updated (more-rows $new $rows))
                   ($a (foldl-atom $left $rows $t ($c $b) (withdraw-guard $c $b $t)))
                   ($b (foldl-atom $right $updated $t ($c $b) (withdraw-guard $c $b $t))))
              (Edit (== (open:cut $new $tree) $tree)
                    (available (open:repair $new $tree))
                    (available $updated)
                    (rest-of-page $shown $updated)
                    (== (more-rows $old $updated) $rows)
                    (== $a $b))))))
     (Pages (available $tree) (available $rows) $pages)))
