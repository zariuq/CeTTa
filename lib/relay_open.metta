; A partial world is a finite table of (question reply) pairs, keyed
; by the normal question. A conflicting key has no usable reply.
; A wait retains checked program syntax, not a live work handle.
!(import! &self effects (Program AskFor Choose Fail Return))
!(import! &self pattern (closed))

(= (open:lookup $known $q)
   (foldl-atom $known Missing $old $entry
     (case $entry
       ((($key $value)
          (if (== $q $key)
            (if (or (== $old Missing) (== $old (Reply $value))) (Reply $value) Conflict)
            $old))
        ($bad Malformed)))))

(= (open:table $rows)
   (if (and (== (get-metatype $rows) Expression) (closed $rows))
     (foldl-atom $rows True $ok $row
       (case $row ((($q $x) $ok) ($other False))))
     False))

(= (open:run $known $program)
   (if (open:table $known) (open:check $known () $program) InvalidTable))

(= (open:check $known $reads $program)
   (case (type:normal $program)
     (((Normal (Program $Q $R $A) $checked) (open:walk $known $reads $checked))
      ((Normal $other $value) (NotAProgram $other))
      ($obligation (Unresolved $obligation)))))

(= (open:walk $known $reads (Return $Q $R $A $x)) (Answered $x $reads))
(= (open:walk $known $reads (Fail $Q $R $A)) (fail))
(= (open:walk $known $reads (Choose $Q $R $A $p $r))
   (amb (open:walk $known $reads $p) (open:walk $known $reads $r)))
(= (open:walk $known $reads (AskFor $Q $R $A $q $k))
   (case (open:lookup $known $q)
     ((Missing (Pending (quote (AskFor $Q $R $A $q $k)) $reads))
      ((Reply $x)
       (case (type:check $x (App $R $q))
         (((Checked $T)
           (open:check $known (cons-atom ($q $x) $reads)
             (quote (App (Ann (Pi answer (App $R $q) (Program $Q $R $A)) $k) $x))))
          ((Rejected $why $term) (BadReply $q $why))
          ($open (Unresolved $open)))))
      ($why (InvalidWorld $q $why)))))

; To record one request, let the same evaluator return its residual
; program as a value. The ordinary path needs no mode test. One use
; keeps the original continuation above all branches it produces.
(= (open:save $known $program)
   (if (open:table $known) (open:begin $known $program Repair) InvalidTable))

(= (open:save $known $program $keys)
   (if (open:keys $keys)
     (if (open:table $known)
       (open:selected $keys (open:begin $known $program (Keep $keys))) InvalidTable)
     InvalidKeys))

(= (open:begin $known $program $policy)
   (case (type:normal $program)
     (((Normal (Program $Q $R $A) $checked) (open:record $known $policy $checked))
      ((Normal $other $value) (NotAProgram $other))
      ($obligation (Unresolved $obligation)))))

(= (open:record $known $policy (Return $Q $R $A $x)) (Returned $x))
(= (open:record $known $policy (Fail $Q $R $A)) Failed)
(= (open:record $known $policy (Choose $Q $R $A $p $r))
   (Fork (open:record $known $policy $p) (open:record $known $policy $r)))
(= (open:record $known $policy (AskFor $Q $R $A $q $k))
   (let* (($ask (quote (AskFor $Q $R $A $q $k)))
          ($T (quote (Program $Q $R $A)))
          ($step (quote (AskFor $Q $R $T $q (fn x
            (Return $Q $R $T (App (Ann (Pi answer (App $R $q) $T) $k) x)))))))
     (case (open:walk $known () $step)
       (((Answered $next (($question $x)))
         (open:used $policy $q $ask $x (open:record $known $policy $next)))
        ((Pending $query $reads) (Waiting $ask))
        ($why (Blocked $ask $why))))))

; Retain the already used continuations for just these normal keys.
; Every read and every pending continuation stays visible. Selecting
; again can only narrow the keys, never recreate discarded code.
(= (open:has $keys $q)
   (foldl-atom $keys False $seen $k (or $seen (== $q $k))))

(= (open:keys $keys) (and (== (get-metatype $keys) Expression) (closed $keys)))
(= (open:used Repair $q $ask $x $next) (Asked $ask $x $next))
(= (open:used (Keep $keys) $q $ask $x $next)
   (if (open:has $keys $q) (Asked $ask $x $next) (ReadOnly $q $x $next)))

(= (open:selected $keys $body)
   (case $body
     (((Outside saved) $body)
      ((NotAProgram $type) $body)
      ((Unresolved $why) $body)
      (InvalidTable InvalidTable)
      ($tree (Retained $keys $tree)))))

(= (open:retain $keys $saved)
   (if (open:keys $keys)
     (case $saved
       (((Retained $old $tree)
         (if (foldl-atom $keys True $ok $q (and $ok (open:has $old $q)))
           (open:selected $keys (open:select $keys $tree)) MissingCode))
        ($other (open:selected $keys (open:select $keys $other)))))
     InvalidKeys))

(= (open:select $keys $tree)
   (case $tree
     (((Asked (AskFor $Q $R $A $q $k) $x $next)
       (open:used (Keep $keys) $q (quote (AskFor $Q $R $A $q $k)) $x (open:select $keys $next)))
      ((ReadOnly $q $x $next) (ReadOnly $q $x (open:select $keys $next)))
      ((MissingCode $read $why) (MissingCode (open:select $keys $read) $why))
      ((Fork $l $r) (Fork (open:select $keys $l) (open:select $keys $r)))
      ((Waiting $ask) $tree)
      ((Blocked $ask $reason) $tree)
      ((Returned $x) $tree)
      (Failed Failed)
      ((Unresolved $why) $tree)
      ((NotAProgram $type) $tree)
      (InvalidTable InvalidTable)
      ($other (Outside saved)))))

; A cut never enters a continuation. Repair enters only the cut
; questions, checking new replies at their original dependent types.
(= (open:cut $known $saved)
   (if (open:table $known) (open:adjust $known Cut $saved) InvalidTable))
(= (open:repair $known $saved)
   (if (open:table $known) (open:adjust $known Repair $saved) InvalidTable))

(= (open:adjust $known $action $tree)
   (case $tree
     (((Retained $keys $body)
       (Retained $keys (open:adjust $known (if (== $action Cut) Cut (Keep $keys)) $body)))
      ((ReadOnly $q $x $next)
       (case (open:lookup $known $q)
         ((Conflict (MissingCode $tree (InvalidWorld $q Conflict)))
          ($reply (if (== $reply (Reply $x))
                    (ReadOnly $q $x (open:adjust $known $action $next))
                    (MissingCode $tree (NeedsContinuation $q)))))))
      ((MissingCode (ReadOnly $q $x $next) $why)
       (open:adjust $known $action (ReadOnly $q $x $next)))
      ((Asked (AskFor $Q $R $A $q $k) $x $next)
       (let $ask (quote (AskFor $Q $R $A $q $k))
         (if (== (open:lookup $known $q) (Reply $x))
           (Asked $ask $x (open:adjust $known $action $next))
           (open:again $known $action $ask))))
      ((Fork $l $r) (Fork (open:adjust $known $action $l) (open:adjust $known $action $r)))
      ((Waiting $ask) (open:again $known $action $ask))
      ((Blocked $ask $reason) (open:again $known $action $ask))
      ((Returned $x) $tree)
      (Failed Failed)
      ((Unresolved $why) $tree)
      ((NotAProgram $type) $tree)
      (InvalidTable InvalidTable)
      ($other (Outside saved)))))

(= (open:again $known $action $ask)
   (case $ask
     (((AskFor $Q $R $A $q $k)
       (if (== $action Cut)
         (if (== (open:lookup $known $q) Conflict)
           (Blocked $ask (InvalidWorld $q Conflict)) (Waiting $ask))
         (open:begin $known $ask $action)))
      ($other (Outside saved)))))

; Reconstruct read records at the leaves, including a separate copy
; of the inherited reads for each answer and each outstanding question.
(= (open:rows $saved) (open:emit $saved ()))
(= (open:emit $tree $reads)
   (case $tree
     (((Retained $keys $body) (open:emit $body $reads))
      ((ReadOnly $q $x $next) (open:emit $next (cons-atom ($q $x) $reads)))
      ((MissingCode $read $why) $why)
      ((Returned $x) (Answered $x $reads))
      (Failed (fail))
      ((Fork $l $r) (amb (open:emit $l $reads) (open:emit $r $reads)))
      ((Asked (AskFor $Q $R $A $q $k) $x $next)
       (open:emit $next (cons-atom ($q $x) $reads)))
      ((Waiting (AskFor $Q $R $A $q $k)) (Pending (quote (AskFor $Q $R $A $q $k)) $reads))
      ((Blocked $ask $reason) $reason)
      ((Unresolved $why) $tree)
      ((NotAProgram $type) $tree)
      (InvalidTable InvalidTable)
      ($other (Outside saved)))))

; A finished answer and a pending request can depend on the same reply.
; Check the reads before running any continuation.
(= (open:current $known $reads)
   (if (open:table $reads)
     (if (foldl-atom $reads True $ok ($key $x)
           (and $ok (== (open:lookup $known $key) (Reply $x))))
       Current Invalidated)
     InvalidTable))

; Plan a shared run for two finite tables of normal replies. An
; inconsistent table cannot supply a common interpretation.
(= (open:common $left $right)
   (case (Pair (open:current $left $left) (open:current $right $right))
     (((Pair Current Current)
       (Common (filter-atom $left ($q $x) (== (open:lookup $right $q) (Reply $x)))))
      ((Pair InvalidTable $_) InvalidTable)
      ((Pair $_ InvalidTable) InvalidTable)
      ($bad Conflict))))

; Resume only a suspended occurrence. Revise also checks completed rows.
(= (open:resume $known $branch)
   (if (open:table $known) (open:continue $known $branch) InvalidTable))

(= (open:revise $known $branch)
   (if (open:table $known)
     (case $branch
       (((Answered $value $reads)
         (case (open:current $known $reads) ((Current $branch) ($other $other))))
        ($other (open:continue $known $branch))))
     InvalidTable))

(= (open:continue $known $branch)
   (case $branch
     (((Pending (AskFor $Q $R $A $q $k) $reads)
       (case (open:current $known $reads)
         ((Current (open:check $known $reads (quote (AskFor $Q $R $A $q $k))))
          ($other $other))))
      ($other NotPending))))

(= (open:view $branch)
   (case $branch
     (((Pending (AskFor $Q $R $A $q $k) $reads) (Waiting $q (App $R $q) $reads))
      ($other $other))))

; Count questions and answers after an edit. Withdrawal at a shared
; read contributes one question, even when it used to feed many leaves.
; A question here offers no permission or program to resume.
(= (open:view $known $saved)
   (let $row (open:rows (open:repair $known $saved))
     (case $row
       (((Answered $x $reads) (Answer $x))
        ((Pending (AskFor $Q $R $A $q $k) $reads) (Question $q))
        ((NeedsContinuation $q)
         (if (== (open:lookup $known $q) Missing) (Question $q) (NeedsContinuation $q)))
        ($other $other)))))
