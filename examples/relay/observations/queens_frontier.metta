!(include "queens_routes.metta")
!(import! &self open)
!(import! &self effects)
!(import! &self nat (compare-nat))
!(import! &self rank)
!(import-as! &self numerals num)
!(import-as! &self mathematics math)

; A column is tested at a particular board. A rejection cites a
; specific collision, even when it occurs beyond the first row.
(: Candidate (Inductive 0 (Sort 0)
    (Constructors (proposal (Pi q Nat (Pi xs Board Candidate))))))

!(by-family &self (quote (Clash () ((q d : Nat) (xs Board)) (Sort 0)
   ((clash-col  ((q d : Nat) (xs Board)) (q d (cell q xs)))
    (clash-up   ((r d : Nat) (xs Board)) ((+ r d) d (cell r xs)))
    (clash-down ((q d : Nat) (xs Board)) (q d (cell (+ q d) xs)))
    (clash-next ((q d r : Nat) (xs Board) (more (Clash q (succ d) xs)))
                (q d (cell r xs)))))))

!(by-family &self (quote (Verdict () ((c Candidate)) (Sort 0)
   ((accept ((q Nat) (xs Board) (p (Clear q 1 xs))) ((proposal q xs)))
    (reject ((q Nat) (xs Board) (p (Clash q 1 xs))) ((proposal q xs)))))))

; Search from the nearest row. A clear path and an attack on a
; specific row both require evidence at the original proposal.
(= (first-hit $q $d nil) NoClash)
(= (first-hit $q $d (cell $r $xs))
   (if (== $q $r) (Hit (clash-col $q $d $xs))
     (if (== $q (+ $r $d)) (Hit (clash-up $r $d $xs))
       (if (== (+ $q $d) $r) (Hit (clash-down $q $d $xs))
         (case (first-hit $q (+ $d 1) $xs)
           ((NoClash NoClash)
            ((Hit $proof) (Hit (clash-next $q $d $r $xs $proof)))))))))

(= (entry $q $xs)
   (let* (((Normal Candidate $c) (type:normal (proposal $q $xs)))
          ($reply (case (first-hit $q 1 $xs)
                    ((NoClash (accept $q $xs (walk-row $q 1 $xs)))
                     ((Hit $proof) (reject $q $xs $proof))))))
     ($c $reply)))

!(bind! &answer (quote (fn p (Verdict p))))
(= (attempt $q $xs $next)
   (let $R &answer
     (quote (effects::AskFor Candidate $R Board (proposal $q $xs) (fn v
       (IndG Verdict (Params)
         (fn c Candidate (fn w (Verdict c) (effects::Program Candidate $R Board)))
         (Cases (Case accept (fn a (fn b (fn proof $next))))
                (Case reject (fn a (fn b (fn proof (effects::Fail Candidate $R Board))))))
         (Indices (proposal $q $xs)) v))))))

; Compile a finite call with the original right-nested column choices.
; A reply must prove that move safe or exhibit an attack on this board.
(= (search-rows $cols $n $xs)
   (if (== $n 0) (let $R &answer (quote (effects::Return Candidate $R Board $xs)))
     (offer-all $cols $cols (- $n 1) $xs)))
(= (offer-all $all $cols $n $xs)
   (let $R &answer
     (if (== $cols ()) (quote (effects::Fail Candidate $R Board))
       (let* ((($q $rest) (decons-atom $cols))
              ($test (attempt $q $xs (search-rows $all $n (cell $q $xs))))
              ($more (offer-all $all $rest $n $xs)))
         (quote (effects::Choose Candidate $R Board $test $more))))))

(= (path $cols $k $xs $answers)
   (BoardSearch $cols (open:save $answers (search-rows $cols $k $xs))))
(= (wake $answers (BoardSearch $cols $tree))
   (BoardSearch $cols (open:repair $answers $tree)))

; Only search-rows uses this reader. Both guard arms ignore the proof.
; A replacement witness must still check at the exact same proposal.
(= (keep-decisions $cols $k $xs $answers)
   (let (Retained () $tree) (open:save $answers (search-rows $cols $k $xs) ())
     (Decisions $tree)))
(= (decisions $answers (Decisions $tree))
   (case (open:common $answers $answers)
     (((Common $table) (read-decisions $table $tree))
      ($why $why))))
(= (reply-at $table $q)
   (foldl-atom $table Missing $found ($key $x)
     (if (== $q $key) (Reply $x) $found)))
(= (read-decisions $table $tree)
   (case $tree
     (((Fork $l $r) (amb (read-decisions $table $l) (read-decisions $table $r)))
      ((ReadOnly $q $old $next)
       (case (reply-at $table $q)
         ((Missing (Question $q))
          ((Reply $x)
           (case (guard-check $q $old $x)
             ((Current (read-decisions $table $next))
              ($why $why)))))))
      ($other (open:view $table $other)))))
(= (guard-check $q $old $x)
   (if (== $old $x) Current
     (case (type:check $x (Verdict $q))
       (((Checked $T) Current)
        ((Rejected $why $term) (BadReply $q $why))
        ($open (Unresolved $open))))))

!(bind! &m (math:freeze))

; For every target slot, locate the equal-ranked source occurrence.
(= (backwards $xs) (foldl-atom $xs () $out $x (cons-atom $x $out)))
(= (as-list $xs)
   (foldl-atom (backwards $xs) (lists::nil Nat) $out $x (cons Nat $x $out)))
(= (order $from $to)
   (if (== (reify (superpose $from)) (reify (superpose $to)))
     (let* (($cs (as-list $from)) ($ds (as-list $to))
            ($indices (range-atom 0 (size-atom $to))))
       (backwards (map-atom $indices $i
         (let* (($q (index-atom $to $i))
                ($here (hop:path Nat $q $ds $i))
                ((Mapped (Give $v $path) $claim)
                 (rank:locate &m Nat (quote (Ref compare-nat)) $q $ds $here $cs))
                ((Normal Nat $j) (type:normal (Ref position-of Nat $v $cs $path))))
           (num:read $j)))))
     ChangedOffers))

; The same ordered fork occurs in a saved tree and under each typed
; reply binder. A row is right-nested and ends with failure.
(= (split-row $t)
   (case $t
     (((Fork $x $xs) (Arm Saved $x $xs))
      ((Contextual $depth $term)
       (case (scope:view $t)
         (((Children ($op $Q $R $A $x $xs))
           (if (== (scope:view $op) (Leaf effects::Choose))
             (Arm (Code $t $op $Q $R $A) $x $xs) End))
          ($other End))))
      ($other End))))
(= (join-row Saved $x $xs) (Fork $x $xs))
(= (join-row (Code $site $choice $Q $R $A) $x $xs)
   (scope:make $site (Children ($choice $Q $R $A $x $xs))))
(= (collect-row $t $seen)
   (case (split-row $t)
     (((Arm $join $x $xs) (collect-row $xs (cons-atom $x $seen)))
      (End (Row (backwards $seen) $t)))))

; Move only rows made by search-rows. Traverse each saved continuation
; in its binding scope. The move has no table and cannot ask a guard.
(= (move $plan $t)
   (case (split-row $t)
     (((Arm $join $head $rest)
       (let (Row $xs $end) (collect-row $rest ($head))
         (if (== (size-atom $xs) (size-atom $plan))
           (foldl-atom $plan $end $acc $i
             (join-row $join (move $plan (index-atom $xs $i)) $acc))
           WrongWidth)))
      (End
       (case $t
         (((Waiting $ask) (Waiting (move-request $plan $ask)))
          ((Blocked $ask $reason) (Blocked (move-request $plan $ask) $reason))
          ((Asked $ask $x $next) (Asked (move-request $plan $ask) $x (move $plan $next)))
          ((Tried $q $x $next) (Tried $q $x (move $plan $next)))
          ((Contextual $n $e)
           (case (scope:view $t)
             (((Children $parts)
               (scope:make $t (Children (map-atom $parts $sub (move $plan $sub)))))
              ($leaf $t))))
          ($done $t)))))))
(= (move-request $plan $ask)
   (let (Contextual 0 $new) (move $plan (Contextual 0 $ask)) $new))
(= (reorder $to (BoardSearch $from $tree))
   (case (order $from $to)
     ((ChangedOffers ChangedOffers)
      ($plan (BoardSearch $to (move $plan $tree))))))
(= (reorder $to (Rows $from $n $tree))
   (case (order $from $to)
     ((ChangedOffers ChangedOffers)
      ($plan (Rows $to $n (move $plan $tree))))))

(= (board nil) ())
(= (board (cell $q $xs)) (cons-atom (num:read $q) (board $xs)))
(= (facts $qs $xs) (map-atom $qs $q (entry $q $xs)))
(= (both-rows $qs)
   (foldl-atom $qs (facts $qs nil) $out $q
     (union-atom $out (facts $qs (cell $q nil)))))

; For the counted result, visit each distinct column once per row.
; The board records the choices in reverse order. A waiting question
; contributes its proposed column too. Skip the supplied suffix.
(= (placed nil) 0)
(= (placed (cell $q $xs)) (+ 1 (placed $xs)))
(= (copies $cols $n $moves)
   (if (== (size-atom $moves) $n) 1
     (let* ((($q $rest) (decons-atom $moves))
            ($count (foldl-atom $cols 0 $i $c (if (== $q $c) (+ $i 1) $i))))
       (* $count (copies $cols $n $rest)))))
(= (weigh $cols $k $xs $table)
   (ByColumn $cols (placed $xs) (keep-decisions (unique-atom $cols) $k $xs $table)))
(= (weights $table (ByColumn $cols $n $saved))
   (let $item (decisions $table $saved)
     (case $item
       (((Answer $b) (Copies (copies $cols $n (board $b)) $item))
        ((Question (proposal $q $xs))
         (Copies (copies $cols $n (cons-atom (num:read $q) (board $xs))) $item))
        ($why $why)))))
(= (expand-copies $record)
   (case $record
     (((Copies $n $item)
       (let $slots (range-atom 0 $n) (let $_ (superpose $slots) $item)))
      ($why $why))))
(= (withhold $table $q $xs)
   (let (Normal Candidate $target) (type:normal (proposal $q $xs))
     (filter-atom $table ($key $value) (not (== $target $key)))))
(= (display-count (Copies $n (Answer $b))) (Boards $n (board $b)))
(= (display-count (Copies $n (Question (proposal $q $b))))
   (Waiting $n (Try (num:read $q) (board $b))))

; Build one row at a time. Each wait owns its checked one-row
; continuation and the remaining number of rows to build. Failed
; leaves are absent, so only an extension can resume this record.
(= (ask-rows $cols $n $xs $table)
   (case (open:common $table $table)
     (((Common $known)
       (case (type:normal $xs)
         (((Normal Board $start) (Survey $known (reify (row-from $known $cols $n $start ()))))
          ($other (BadStart $other)))))
      ($why $why))))
(= (row-from $table $cols $n $xs $reads)
   (if (== $n 0) (Answered $xs $reads)
     (let $one (open:run $table (search-rows $cols 1 $xs))
       (row-then $table $cols (- $n 1) $reads $one))))
(= (row-then $table $cols $left $earlier $one)
   (case $one
     (((Answered $b $reads) (row-from $table $cols $left $b (union-atom $reads $earlier)))
      ((Pending $ask $reads) (Later $cols $left (Pending $ask (union-atom $reads $earlier))))
      ($why $why))))
(= (revisit-row $table $item)
   (case $item
     (((Later $cols $left $wait)
       (let $one (open:resume $table $wait) (row-then $table $cols $left () $one)))
      ($other $other))))
(= (more-rows $table (Survey $old $entries))
   (case (open:common $old $table)
     (((Common $same)
       (if (== $same $old)
         (Survey $table (reify (let $item (reflect $entries) (revisit-row $table $item))))
         ChangedReplies))
      ($why $why))))
(= (row-answer (Survey $table $entries))
   (let $entry (reflect $entries)
     (case $entry
       (((Answered $b $reads) (Answer $b))
        ((Later $cols $left $wait)
         (let (Waiting $q $T $reads) (open:view $wait) (Question $q)))
        ($why $why)))))

; The ordered reader keeps one key and witness for each used offer.
; A missing offer needs just its key. The menu and remaining depth
; specify its continuation even after the original reply disappears.
(= (ordered-rows $cols $n $xs $table)
   (if (if (num:integer? $n) (>= $n 0) False)
     (case (open:common $table $table)
       (((Common $known)
         (case (type:normal $xs)
           (((Normal Board $start)
             (Rows $cols $n (extend-row $cols $n $known (Returned $start))))
            ($other (BadStart $other)))))
        ($why $why)))
     InvalidDepth))

; Use the checked one-row program for a new row or a single new reply.
; Its result determines whether there is another row to construct.
(= (enter-row $cols $n $table $p)
   (case (open:save $table $p ())
     (((Retained () $tree) (extend-row $cols $n $table $tree))
      ($why (InvalidRow $why)))))
(= (extend-row $cols $n $table $tree)
   (case $tree
     (((Returned $b)
       (if (== $n 0) $tree (enter-row $cols $n $table (search-rows $cols 1 $b))))
      ((Fork $l $r)
       (Fork (extend-row $cols $n $table $l) (extend-row $cols $n $table $r)))
      ((ReadOnly $q $x $next)
       (Tried $q $x (extend-row $cols (- $n 1) $table $next)))
      ((Waiting (effects::AskFor $_q $_r $_a $q $_k)) (Unanswered $q))
      ((Blocked (effects::AskFor $_q $_r $_a $q $_k) $why) (BadGuard $q $why))
      (Failed Failed)
      ($other (InvalidRow $other)))))
(= (retry-guard $cols $n $table $q)
   (let (proposal $c $xs) $q
     (enter-row $cols $n $table
       (attempt $c $xs (search-rows $cols 0 (cell $c $xs))))))

; A valid replacement proof at the same square has the same decision.
; A client displaying the attacking row must also update the witness.
(= (repair-guard $cols $n $table $q $saved)
   (case (reply-at $table $q)
     ((Missing (Unanswered $q))
      ((Reply $x)
       (case $saved
         (((Tried $_ $old $next)
           (case (guard-check $q $old $x)
             ((Current (Tried $q $x (repair-row $cols (- $n 1) $table $next)))
              ($why (BadGuard $q $why)))))
          ($other (retry-guard $cols $n $table $q))))))))
(= (repair-row $cols $n $table $tree)
   (case $tree
     (((Fork $l $r)
       (Fork (repair-row $cols $n $table $l) (repair-row $cols $n $table $r)))
      ((Tried $q $_x $_next) (repair-guard $cols $n $table $q $tree))
      ((Unanswered $q) (repair-guard $cols $n $table $q $tree))
      ((BadGuard $q $_why) (repair-guard $cols $n $table $q $tree))
      ($done $done))))
(= (more-rows $table (Rows $cols $n $tree))
   (case (open:common $table $table)
     (((Common $known) (Rows $cols $n (repair-row $cols $n $known $tree)))
      ($why $why))))

; A single withdrawal needs no copy of either table. The board in
; the question identifies its ancestors in reverse order. Every
; occurrence of an equal offer must be visited.
(= (withdraw-guard $q $xs (Rows $cols $n $tree))
   (case (type:normal (proposal $q $xs))
     (((Normal Candidate (proposal $c $b)) (Rows $cols $n (withdraw-at $c $b $tree)))
      ($why (BadProposal $why)))))
(= (has-suffix $xs $tail)
   (if (== $xs $tail) True
     (case $xs
       ((nil False)
        ((cell $_ $rest) (has-suffix $rest $tail))))))
(= (withdraw-at $c $b $tree)
   (case $tree
     (((Fork $l $r) (Fork (withdraw-at $c $b $l) (withdraw-at $c $b $r)))
      ((Tried (proposal $d $ys) $x $next)
       (if (== (proposal $d $ys) (proposal $c $b))
         (Unanswered (proposal $d $ys))
         (if (has-suffix $b (cell $d $ys))
           (Tried (proposal $d $ys) $x (withdraw-at $c $b $next))
           $tree)))
      ((BadGuard (proposal $d $ys) $why)
       (if (== (proposal $d $ys) (proposal $c $b)) (Unanswered (proposal $d $ys)) $tree))
      ($done $done))))

(= (row-answer (Rows $_cols $_n $tree)) (row-items $tree))
(= (row-items $tree)
   (case $tree
     (((Fork $l $r) (amb (row-items $l) (row-items $r)))
      ((Tried $_q $_x $next) (row-items $next))
      ((Unanswered $q) (Question $q))
      ((Returned $b) (Answer $b))
      (Failed (fail))
      ((BadGuard $_q $why) $why)
      ($other $other))))

; This reader stops at the first unanswered guard. Issuance is
; stronger than just counting the completed leaves of the tree.
(= (available (BoardSearch $cols $tree)) (available $tree))
(= (available (Rows $_cols $_n $tree)) (available $tree))
(= (available (Tried $_q $_x $next)) (available $next))
(= (available (Unanswered $_q)) (Page () waiting))
(= (available (BadGuard $_q $why)) (Blocked $why))
(= (available (InvalidRow $why)) (Blocked $why))
(= (available (Returned $b)) (Page ((board $b)) complete))
(= (available Failed) (Page () complete))
(= (available (Waiting $ask)) (Page () waiting))
(= (available (Blocked $ask $reason)) (Blocked $reason))
(= (available (Asked $ask $x $next)) (available $next))
(= (available (Fork $l $r))
   (case (available $l)
     (((Page $xs complete)
       (case (available $r)
         (((Page $ys $status) (Page (union-atom $xs $ys) $status))
          ($other $other))))
      ($stop $stop))))
(= (suffix $shown $xs)
   (if (== $shown ()) (Rest $xs)
     (if (== $xs ()) ChangedPrefix
       (let* ((($a $as) (decons-atom $shown)) (($b $bs) (decons-atom $xs)))
         (if (== $a $b) (suffix $as $bs) ChangedPrefix)))))
(= (fits $shown $tree)
   (case (available $tree)
     (((Page $xs $status)
       (case (suffix $shown $xs) (((Rest $ys) True) ($no False))))
      ($other False))))
(= (rest-of-page $shown $tree)
   (case (available $tree)
     (((Page $xs $status)
       (case (suffix $shown $xs)
         (((Rest $ys) (Page $ys $status)) ($stop $stop))))
      ($other $other))))
(= (resume-page (BoardSearch $cols $tree) $shown $table)
   (if (fits $shown $tree)
     (rest-of-page $shown (wake $table (BoardSearch $cols $tree)))
     ChangedPrefix))
(= (resume-page (Rows $cols $n $tree) $shown $table)
   (if (fits $shown $tree)
     (case (more-rows $table (Rows $cols $n $tree))
       (((Rows $_cols $_n $next) (rest-of-page $shown $next))
        ($why $why)))
     ChangedPrefix))
(= (switch $to $old $shown $knowledge)
   (case (reorder $to $old)
     ((ChangedOffers ChangedOffers)
      ($new
        (if (fits $shown $old)
          (resume-page $new $shown $knowledge)
          ChangedPrefix)))))
