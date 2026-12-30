!(include "queens_frontier.metta")
!(import! &self port)
!(import! &self integer)

; Given a valid board and natural offers, this optional reader asks
; only whether a whole board exists. It can trade a geometric search
; now for fewer subscriptions while other people supply the evidence.
(= (scan-rest $cols $left $xs)
   (if (== $left 0) True
     (foldl-atom $cols False $done $c
       (if $done True
         (if (== (first-hit $c 1 $xs) NoClash)
           (scan-rest $cols (- $left 1) (cell $c $xs)) False)))))

; Encode finite sets of natural columns. Offsetting descending
; diagonals by board height keeps every position nonnegative.
(= (mark $set $column)
   (integer:or $set (integer:shift-left 1 $column)))

(= (lines $height nil) (Lines 0 0 0 0))
(= (lines $height (cell $c $xs))
   (let (Lines $row $used $sum $diff) (lines $height $xs)
     (Lines (+ $row 1) (mark $used $c) (mark $sum (+ $c $row))
            (mark $diff (+ (- $c $row) $height)))))

; Project both diagonals onto this row and subtract the threatened
; columns. One success suffices for this particular observer.
(= (extendable $full $row $left $used $sum $diff)
   (if (== $left 0) True
     (let* (($hit (integer:or $used (integer:or (integer:shift-right $sum $row)
                                              (integer:shift-right $diff $left))))
            ($free (integer:xor $full (integer:and $full $hit))))
       (try-column $free $full $row $left $used $sum $diff))))

(= (try-column $free $full $row $left $used $sum $diff)
   (if (== $free 0) False
     (let $c (- (integer:bit-length $free) 1)
       (if (extendable $full (+ $row 1) (- $left 1)
              (mark $used $c) (mark $sum (+ $c $row)) (mark $diff (+ $c $left)))
         True
         (try-column (% $free (integer:shift-left 1 $c)) $full $row $left $used $sum $diff)))))

(= (inside $c $height) (and (> $c 0) (<= $c $height)))
(= (inside-board nil $_height) True)
(= (inside-board (cell $c $xs) $height)
   (if (inside $c $height) (inside-board $xs $height) False))

; An offset in a sparse menu can cost more bits than the whole
; board. Retain the direct comparison for those inputs.
(= (can-finish $cols $left $xs)
   (if (== $left 0) True
     (let* (($height (+ (placed $xs) $left))
            ($dense (if (<= $left (size-atom $cols))
                      (foldl-atom $cols (inside-board $xs $height) $all $c
                        (and $all (inside $c $height)))
                      False)))
       (if $dense
         (let* (((Lines $row $used $sum $diff) (lines $height $xs))
                ($full (foldl-atom $cols 0 $mask $c (mark $mask $c))))
           (extendable $full $row $left $used $sum $diff))
         (scan-rest $cols $left $xs)))))

(= (as-numbers nil) nil)
(= (as-numbers (cell $c $xs)) (cell (num:read $c) (as-numbers $xs)))

; Keep refusals visible. The observer stops needing subscriptions
; as soon as any board is available. The ordered reader can still wait.
(= (needed-by $cols $left $tree)
   (case $tree
     (((Fork $l $r) (amb (needed-by $cols $left $l) (needed-by $cols $left $r)))
      ((Tried $_q $_x $next) (needed-by $cols (- $left 1) $next))
      ((Unanswered (proposal $c $xs))
       (let* (($q (num:read $c))
              ($board (as-numbers $xs)))
         (if (== (first-hit $q 1 $board) NoClash)
           (if (can-finish $cols (- $left 1) (cell $q $board))
             (Need (proposal $c $xs)) (fail))
           (fail))))
      ((Returned $b) Ready)
      (Failed (fail))
      ($other (Undecided $other)))))

(= (subscriptions $rows)
   (case $rows
     (((Rows $cols $n $tree)
       (let* (($all (unique-atom (answers:values (reify (needed-by (unique-atom $cols) $n $tree)))))
              ($why (filter-atom $all $row (case $row (((Undecided $_) True) ($_ False))))))
         (if (== $why ())
           (if (== (size-atom (filter-atom $all $row (== $row Ready))) 0)
             (if (== $all ()) NoBoard (Listen $all))
             Ready)
           (Undecided $why))))
      ($other (Undecided $other)))))

; A local, trusted reader keeps the grant and the prepared ticket.
; It checks the response at this particular key before consuming it.
(= (ask-office $where $q)
   (let $grant (world:grant $where
             (quote (Rule (take (Reported $q $proof)) (Seen $q $proof))))
     (Watch $q $grant (work:live (port:proposal $where $grant)))))

(= (show-needs $plan)
   (case $plan
     (((Listen $keys)
       (map-atom $keys (Need (proposal $c $xs)) (Ask (num:read $c) (board $xs))))
      ($other $other))))

(= (listen-for $where (Listen $needs))
   (map-atom $needs (Need $q) (ask-office $where $q)))

(= (send-square $where ($q $proof))
   (world:grant $where (quote
      (Requires (Has $proof (Verdict $q))
        (Rule (read (Open)) (Reported $q $proof))))))

(= (visit (Watch $_q $_grant $job) $fuel) (take $job 1 $fuel))

(= (receive-square (Watch $key $grant $_job) $ticket)
   (case (preview $ticket)
     ((((Seen $q $proof))
       (if (== $q $key)
         (case (type:check $proof (Verdict $key))
           (((Checked $T)
             (case (commit $grant $ticket)
               (((Committed $_) (Received ($q $proof)))
                ($why $why))))
            ($why (Unconfirmed $why))))
         WrongQuestion))
      (not-proposed NoTicket)
      ($other MultipleReports))))
