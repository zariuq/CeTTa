; Search for different sets of transparent bodies, not different proof
; terms using the same bodies. Each result gets its own checked article.
!(import! &self interface)
!(import! &self theory)
!(import! &self relay (reverse))
!(import-as! &self mathematics math)
!(import! &self cuts)

(= (reasons:names $slots) (sort-atom (interface:visible $slots)))

; Ask about equality to this value, not whatever a later module
; normalizes to. A successful equality proof need not give a new
; normal form in a different signature.
(= (reasons:value-claim $m $term)
   (case (scope:generalize $term)
     (((Contextual 0 $t)
       (case (module:query $m (quote (type:normal $t)))
         (((Answers ((Normal $T $value))) (quote (Has (Refl $value) (Id $T $t $value))))
          ($bad (NoProposal $bad)))))
      ($other (Outside open)))))

(= (reasons:read $packet)
   (case $packet
     (((Translation $key $slots $src $dst $article)
          (Reason (reasons:names $slots) $packet))
      ((Layer $key $src $T $dst (Using $names $slots $article))
          (Reason (reasons:names $slots) $packet))
      ((Prefix $key $call $dst (Using $names $slots $article))
          (Reason (reasons:names $slots) $packet))
      ($bad $bad))))

(= (reasons:try $m $claim $budget $omit)
   (case $claim
     (((FirstStep $t)
        (case (module:query $m (quote (type:infer $t)))
          (((Answers ((Typed $T))) (reasons:with $m $claim $t $T $budget $omit))
           ($bad (NoProposal $bad)))))
      ((Specialize $call)
        (interface:prefix $m $call (quote (Without $omit)) $budget))
      ((Has $t $T)
        (if (== $omit ()) (interface:translate-one $m $claim $budget)
            (reasons:with $m $claim $t $T $budget $omit)))
      ($bad (Outside question)))))

; A support sufficient for checking the input is a proposal only. The
; higher-order judgment must actually derive the requested conclusion.
(= (reasons:with $m $claim $t $T $budget $omit)
   (case (module:query $m (quote (type:uses $t $T (Without $omit))))
     (((Answers ((Uses $names)))
        (case $claim
          (((FirstStep $x) (interface:layer $m $x (quote (Using $names)) $budget))
           ($other (interface:translate-one $m $claim (quote (Using $names)) $budget)))))
      ((Answers ((Residual $why $q))) (Residual $why))
      ($other (NoProposal $other)))))

(= (reasons:step $m $claim $budget $agenda)
   (let* (((Agenda (Ask $omit $stack) $gaps $supports) $agenda)
          ($proposal (reasons:read (reasons:try $m $claim $budget $omit))))
     (case $proposal
       (((Reason $names $packet)
         (case (cuts:via $agenda $names)
           (((Rejected $why)
              (Yield (Unresolved (Without $omit) (Rejected $why)) (cuts:gap $agenda)))
            ($next (Yield $proposal $next)))))
        ($bad (Yield (Unresolved (Without $omit) $bad) (cuts:gap $agenda)))))))

(= (reasons:walk $m $claim $budget $agenda)
   (case $agenda
     (((Agenda Done $gaps $supports) (fail))
      ($active
        (let (Yield $row $next) (reasons:step $m $claim $budget $active)
          (case $next
            (((Agenda Done $gaps $supports) $row)
             ($more (amb $row (reasons:walk $m $claim $budget $more))))))))))

(= (reasons:search $m $claim $budget)
   (search
     (case (scope:generalize $claim)
       (((Contextual 0 $closed) (reasons:walk $m $closed $budget (cuts:begin ())))
        ($bad (Unresolved (Without ()) (Outside open)))))))

; The public description must agree with the slots, and the packet
; must replay at both modules. The description cannot license use.
(= (reasons:carry $origin $target $claim $reason $budget)
   (case (scope:generalize (quote ($claim $reason)))
     (((Contextual 0 ($question (Reason $names $packet)))
        (let $result (case $question
              (((FirstStep $x) (interface:carry-layer $origin $target $x $packet $budget))
               ((Specialize $x) (interface:carry-prefix $origin $target $x $packet $budget))
               ($other (interface:carry $origin $target $question $packet $budget))))
          (case (reasons:read $result)
            (((Reason $actual $checked)
               (if (== $names $actual) (quote (Reason $names $checked)) (Rejected support)))
             ($bad $bad)))))
      ($other (Outside reason)))))

; Only this closure retains proof objects. The cheaper stream tracks
; their names alone. A view cannot be passed back to install evidence.
(= (reasons:retain $m $claim $budget)
   (case (scope:generalize $claim)
     (((Contextual 0 $q)
        (if (theory:budget $budget)
          (case (math:stamp $m)
            (((Signature $key) (Ready (reasons:cursor $m $q $budget (cuts:begin ()) ())))
             ($bad (OriginRefused $bad))))
          (Outside budget)))
      ($bad (Outside open)))))

(= (reasons:cursor $m $q $budget $agenda $book)
   (fn request (reasons:request $m $q $budget $agenda $book request)))

(= (reasons:request $m $q $budget $agenda $book $command)
   (let (Agenda $due $gaps $supports) $agenda
     (case $command
       ((View (Frontier (Known $supports) (Unresolved $gaps)
                (case $due ((Done Done) ((Ask $omit $stack) (Next (Without $omit)))))))
        (Evidence $book)
        (Remaining (search (reasons:walk $m $q $budget $agenda)))
        (Next
          (if (== $due Done) Done
            (let* (((Yield $row $next) (reasons:step $m $q $budget $agenda))
                   ($saved (case $row
                       (((Reason $s $proof) (cons-atom $row $book)) ($other $book)))))
              (Yield $row (reasons:cursor $m $q $budget $next $saved)))))
        ((At $target $limit)
          (if (theory:budget $limit)
             (case (math:stamp $target)
               (((Signature $key) (reasons:revise $key $target $q $limit $agenda $book))
                ($bad (TargetRefused $bad))))
             (Outside budget)))
        ($other (Outside request))))))

; This book is built only by checked discovery or successful recipient
; replay in an immutable module. Do not review the origin twice. The
; receiver still reconstructs the claim and checks the whole article.
(= (reasons:receive $m $key $q $budget (Reason $names $p))
   (reasons:read
     (case $p
       (((Translation $old $rows $src $dst $proof)
          (interface:replay $m $q (quote (Translation $key $rows $src $dst $proof)) $budget))
        ((Layer $old $call $T $out $proof)
          (let (FirstStep $x) $q
            (interface:replay-layer $m $x (quote (Layer $key $call $T $out $proof)) $budget)))
        ((Prefix $old $call $out $proof)
          (let (Specialize $x) $q
            (interface:replay-prefix $m $x (quote (Prefix $key $call $out $proof)) $budget)))
        ($bad (Outside packet))))))

(= (reasons:revise $key $m $q $budget $agenda $book)
   (let* (((Move $kept $lost)
            (foldl-atom (reverse $book) (Move () ()) $state $row
              (let (Move $saved $refused) $state
                (case (reasons:receive $m $key $q $budget $row)
                  (((Reason $s $p)
                     (Move (cons-atom (quote (Reason $s $p)) $saved) $refused))
                   ($why
                     (let (Reason $s $p) $row
                       (Move $saved (cons-atom (Drop $s $why) $refused)))))))))
          ($supports (map-atom $kept (Reason $s $p) $s))
          ($next (cuts:revise $agenda $supports)))
     (Revised (Kept $supports) (Lost $lost)
        (reasons:cursor $m $q $budget $next $kept))))
