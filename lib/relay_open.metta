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

; Only the suspended occurrence runs. Replacement of an earlier reply
; invalidates this path. An unrelated edit is harmless.
(= (open:resume $known $branch)
   (if (open:table $known) (open:continue $known $branch) InvalidTable))

(= (open:continue $known $branch)
   (case $branch
     (((Pending (AskFor $Q $R $A $q $k) $reads)
       (if (open:table $reads)
         (if (foldl-atom $reads True $ok ($key $x)
               (and $ok (== (open:lookup $known $key) (Reply $x))))
           (open:check $known $reads (quote (AskFor $Q $R $A $q $k)))
           Invalidated)
         InvalidTable))
      ($other NotPending))))

(= (open:view $branch)
   (case $branch
     (((Pending (AskFor $Q $R $A $q $k) $reads) (Waiting $q (App $R $q) $reads))
      ($other $other))))
