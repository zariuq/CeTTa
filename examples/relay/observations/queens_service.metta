!(include "queens_watch.metta")

; One slot for each question. Only the owner issues grants. A report
; replaces exactly one slot and must prove a verdict at its own key.
(= (report $office $previous ($q $proof))
   (world:grant $office
      (quote (Requires (Has $proof (Verdict $q))
               (Rule (take (Slot $q $previous)) (Slot $q (Reply $proof)))))))
(= (retract $office ($q $proof))
   (world:grant $office
      (quote (Rule (take (Slot $q (Reply $proof))) (Slot $q Missing)))))
(= (use $grant)
   (case (propose $grant)
     ((no-match no-match) (revoked revoked)
      ($p (case (commit $grant $p) (((Committed $_) Updated) ($reason $reason)))))))

; The office retains the replies under a withdrawn parent. The
; incremental reader can forget the subtree and still reconstruct it.
(= (table-of $office)
   (let $rows (filter-atom (world:facts $office) $row
                 (case $row (((Slot $_ (Reply $_p)) True) ($_ False))))
      (map-atom $rows (Slot $q (Reply $p)) ($q $p))))

(= (first-change $i $shown $now)
   (if (== $shown ()) (Rest $now)
     (if (== $now ()) (ChangedAt $i)
       (let* ((($a $as) (decons-atom $shown)) (($b $bs) (decons-atom $now)))
          (if (== $a $b) (first-change (+ $i 1) $as $bs) (ChangedAt $i))))))

(= (observe-page $shown $rows)
   (case (available $rows)
      (((Page $xs $state)
         (case (first-change 0 $shown $xs)
           (((Rest $ys) (Page $ys $state))
            ($change $change))))
       ($other $other))))

; Reserve the publication before testing the epoch. An edit during
; repair fails the epoch test. A later one makes the ticket stale.
(= (review $office $prior $shown)
   (let* (($start (work:source-epoch $office))
          ($table (table-of $office))
          ($rows (more-rows $table $prior))
          ($page (observe-page $shown $rows))
          ($g (world:grant $office (quote (Rule (take (Request $shown)) (Delivered $page)))))
          ($ticket (propose $g)))
     (case (work:source-status $office $start)
       ((Work:Current (case $ticket
                         ((no-match NoRequest)
                          ($p (Prepared $g $p $rows)))))
        ($other Retry)))))

(= (issue (Prepared $g $ticket $rows))
   (case (commit $g $ticket)
      (((Committed ((Delivered $page))) $page)
       ($why $why))))
(= (issue Retry) Retry)
(= (issue NoRequest) NoRequest)

; Repeating column 1 repeats both the offer and its descendants.
!(bind! &cols (1 3 1))
!(bind! &one (entry 1 nil))
!(bind! &three (entry 3 nil))
!(bind! &last (entry 3 (cell 3 nil)))
!(bind! &below (union-atom (facts (1 3) (cell 1 nil)) (facts (1 3) (cell 3 nil))))
!(bind! &questions (union-atom (facts (1 3) nil) &below))
!(bind! &office (world:new (cons-atom (Request ())
   (map-atom &questions ($key $_proof) (Slot $key Missing)))))
!(bind! &blank (ordered-rows &cols 2 nil ()))
!(map-atom &below $row (use (report &office Missing $row)))
!(bind! &hidden (more-rows (table-of &office) &blank))
!(available &hidden)
!(use (report &office Missing &one))
!(bind! &early (more-rows (table-of &office) &hidden))
!(available &early)
!(bind! &shown (quote ((3 1))))
!(use (report &office Missing &three))
!(bind! &full (more-rows (table-of &office) &early))
!(observe-page &shown &full)

; Withdraw a rejection. Existence stays settled. The second answer
; still holds, but its ordered suffix can shrink.
!(use (retract &office &last))
!(bind! &partial (withdraw-guard 3 (cell 3 nil) &full))
!(subscriptions &partial)
!(observe-page &shown &partial)
!(== &partial (ordered-rows &cols 2 nil (table-of &office)))

; Reissue the report, then revoke the right to remove the parent.
!(use (report &office Missing &last))
!(bind! &denied (retract &office &one))
!(world:revoke &office &denied)
!(use &denied)
; A new proof of the same rejection changes the witness. The list
; of boards stays the same. A reader interrupted during the edit
; cannot publish a mixture of the two revisions.
!(bind! &reader (work:live (review &office &partial ())))
!(take &reader 1 50)
!(bind! &other (let ($q $proof) &last ($q (Ann (Verdict $q) $proof))))
!(let ($q $proof) &last (use (report &office (Reply $proof) &other)))
!(let (Page ($v) complete) (take &reader 1 2000000) (issue $v))
!(work:cancel &reader)
!(bind! &changed (more-rows (table-of &office) &full))
!(Witness (== &changed &full) (== &changed (ordered-rows &cols 2 nil (table-of &office))))
!(== (available &changed) (available &full))
!(let ($q $proof) &other (use (report &office (Reply $proof) &last)))

; Withdrawing a parent after preparation invalidates the ticket.
!(bind! &old (review &office &partial ()))
!(use (retract &office &one))
!(issue &old)
!(bind! &gap (withdraw-guard 1 nil &full))
!(observe-page &shown &gap)
!(subscriptions &gap)
!(use (report &office Missing &one))
!(bind! &restored (more-rows (table-of &office) &gap))
!(== &restored &full)
!(bind! &new (review &office &gap ()))
!(issue &new)
!(issue &new)
!(issue (review &office &restored ()))
