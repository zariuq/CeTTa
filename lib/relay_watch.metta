!(import! &self stage)
!(import! &self twin)
!(import! &self relation)
!(import! &self care)
!(import! &self recall)
!(import! &self skill)
!(import! &self learn)
!(import! &self relay (reverse))
!(import! &self image)
!(import! &self nat)
!(import! &self vectors (end Tuple))
!(import-as! &self evidence ev)
!(import-as! &self probability dm)
!(import! &self set)

; Ask an observer for a complete discriminating plan, not a decision
; about a particular job. Each forwarded plan retains its certificate.
(= (watch:menu (Models $letters $left $right))
   (twin:options $letters $left $right))

(= (watch:quote $tariff $n)
   (case (stage:run (stage:build $tariff (cons-atom (nat:term $n) ())))
     (((Normal Nat $answer) (nat:read $answer))
      ($other (NotPriced $other)))))

; Price of one finite request. The integer method is optional;
; the checked function's staged result is the reference on this request.
(= (watch:rate) (fn n (+ 1 (* 2 n))))
(= (watch:bill (Tariff $tariff $law $support) $method $n)
   (let $full (watch:quote $tariff $n)
     (if (nat:integer? $full)
       (if (== (method:check (watch:rate) (method:plan $method)) matches)
         (let $v (App $method $n)
           (if (== $v $full) (Charge $v Native) (Charge $full Review)))
         (Charge $full Staged))
       $full)))

; Learn an affine candidate from observed costs, not from the pricing
; proof. A successful fit says nothing about an unseen length. The
; staged function and the independently checked plan decide actual use.
(= (watch:learn $code $sample)
   (if (nat:integer? $sample)
     (let $examples (map-atom (range-atom 0 $sample) $i (watch:price $code $i))
       (skill:admit (skill:fit $examples 1)))
     (Invalid sample)))

; The policy for a family of affine candidates is to buy the first
; reading on which at least two of them would disagree. Number the
; readings from zero. For shortest and longest orders k,m, agreement
; through position k+m already implies agreement at every later position.
(= (watch:forecast-test $library $seen $support $checks)
   (case (skill:transfer $library $seen $support $checks 1)
     (((Competing $prefix $fitted)
       (watch:divide-forecasts $prefix $fitted))
      ((Transferred $hyp $template $sources $agreeing ($next))
       (Consensus (size-atom $seen) $next $agreeing))
      ($other $other))))

(= (watch:divide-forecasts $prefix $fitted)
   (let* (($length (size-atom $prefix))
          (($lo $hi)
           (foldl-atom $fitted ($length 0) ($low $high) (Forecast (Template $w) $r $fc $why)
              (let $k (size-atom $w)
                ((if (< $k $low) $k $low) (if (> $k $high) $k $high)))))
          ($need (- (+ 1 (+ $lo $hi)) $length)))
      (if (<= $need 0) (Unresolved comparison)
        (let* (($table (map-atom $fitted (Forecast $t $r $fc $why)
                        (Column $t (learn:forecast $r $prefix $need) $why)))
               ($plan (foldl-atom (range-atom 0 $need) None $result $j
                       (if (== $result None)
                         (let* (($votes (map-atom $table (Column $t $values $why)
                                           (Expect (index-atom $values $j) $t $why)))
                                ($answers (map-atom $votes (Expect $x $t $why) $x)))
                            (if (> (size-atom (unique-atom $answers)) 1)
                              (Observe (+ $length $j) $prefix $votes) None))
                         $result))))
           (if (== $plan None) (Unresolved comparison) $plan)))))

; A proposal can be mailed or stored. The receiver reconstructs it
; from the current observations and supporting library before use.
(= (watch:after-measurement $library $seen $support $checks $proposal $value)
   (if (and (skill:closed $proposal) (skill:closed $value))
      (case $proposal
        (((Observe $index $prior $votes)
          (if (dm:exact $value)
            (if (== $proposal (watch:forecast-test $library $seen $support $checks))
              (let $remaining (filter-atom $votes (Expect $x $t $sources) (== $x $value))
                 (if (== $remaining ()) (OutsideModels $index $value)
                    (ConsistentWith $index $value $remaining)))
              ChangedExperiment)
            Malformed))
         ($other NotAProbe)))
      Malformed))

(= (watch:prepare $hyp)
   (case (skill:evidence $hyp)
      (((Candidate $samples (Recurrence ($b) ($a 1)))
        (method:prepare (fn n (+ $b (* $a n)))))
       ($other NoMethod))))

(= (watch:roundtrip $doc $syntax)
    (let $text (source:write $syntax $doc)
      (case $text
        (((Unreadable $why) (Unreadable $why))
         ($ok (== (image:pack $doc) (image:pack (source:read $syntax $text))))))))

(= (watch:offers $terms $machine (Stable $depth $proof))
   (Unresolved (Indistinguishable $depth $proof)))
(= (watch:offers $terms $machine (Options $choices))
   (map-atom $choices ($d (Separated $n $table))
      (case (watch:bill $terms $machine $n)
         (((Charge $fee $via) (Plan $d $n $fee $via (Separated $n $table)))
          ($other $other)))))

; A person sets two independent limits, not a scalar value of comfort.
; The scoring program must yield exactly one numeric answer per eligible
; plan. A residual score, failure or a second answer is not a tie.
(= (watch:rank $best $plan $scores)
   (case $scores
     ((($value)
       (if (dm:exact $value)
         (case $best
           ((Wait (Selected $value $plan))
            ((Selected $prior $old) (if (> $value $prior) (Selected $value $plan) $best))))
         (Unresolved score)))
      ($other (Unresolved score)))))

(= (watch:consider $depth $budget $score $best $plan)
   (case $best
     (((Unresolved $reason) $best)
      ($prior
        (case $plan
          (((Plan $d $n $fee $via $proof)
            (if (and (set:nat $d) (set:nat $fee))
              (if (and (<= $d $depth) (<= $fee $budget))
                (watch:rank $prior $plan (answers:values (reify ($score (Costs $d $fee)))))
                $prior)
              (Unresolved price)))
           ($other (Unresolved plan))))))))

(= (watch:choose $plans $depth $budget $score)
   (if (and (set:nat $depth) (set:nat $budget))
     (if (and (set:closed $plans) (== (get-metatype $plans) Expression))
       (case $plans
         (((Unresolved $why) $plans)
          ($xs (case $score
                 (((Unresolved $why) $score)
                  ($f (foldl-atom $xs Wait $best $plan
                       (watch:consider $depth $budget $f $best $plan))))))))
       (Unresolved plans))
     (Unresolved bounds)))
(= (watch:discreet (Costs $depth $price)) (- 0 $depth))
(= (watch:quick (Costs $depth $price)) (- 0 $price))

; These are local interpretations of a history, not universal utilities.
; Different observers can judge urgency differently at the same goal.
(= (watch:appraise $observer $subject $concern $events)
   (case (care:observe $events)
     (((Signal $adj $repeated $count)
         (Appraisal $observer $subject $concern
            (if $adj Prompt Unhurried) (Evidence $adj $repeated $count)))
      ($other (Unresolved history)))))

(= (watch:strategy (Appraisal $observer $subject $concern $need $basis))
   (if (== $need Prompt) watch:quick watch:discreet))

(= (watch:strategy (Unresolved $reason)) (Unresolved $reason))

; A retrieved plan is only a suggestion. The nearest stored match may
; have been qualified before the worker changed its retry protocol.
(= (watch:recall $k $bounds $plans)
   (let (Limits $d $budget) $bounds
     (recall:k $k recall:l2 ($d $budget)
       (map-atom $plans (Plan $a $n $fee $via $proof)
          (Item (View $a) ($a $fee) (Selected recalled (Plan $a $n $fee $via $proof)))))))

(= (watch:applicable (Models $rs $l $r) (Selected $score (Plan $d $n $p $via $proof)))
   (twin:check $rs $l $r $d $proof))

(= (watch:summary $selected)
   (case $selected
     (((Selected $k (Plan $d $n $price $how $proof)) (Use $d $n $price $how))
      ($other $other))))

; Observe a worker model through the same depth-limited alphabet used
; by the diagnostic proof. Keep only the requested prefix, as shadows.
(= (watch:sample (Models $rs $l $r) $d $n $stream)
   (if (and (set:table 0 $rs) (and (set:nat $d) (set:nat $n)))
     (if (== (get-metatype $stream) Expression)
       (if (< (size-atom $stream) $n) (Pending records (- $n (size-atom $stream)))
         (let $letters (map-atom (range-atom 0 $n) $i (index-atom $stream $i))
           (if (set:closed $letters)
             (if (foldl-atom $letters True $ok $j (and $ok (set:index $j (size-atom $rs))))
               (Reports (map-atom $letters $j (set:observe (Material compact $j $rs) $d)))
               (Invalid letter))
             (Unresolved records))))
       (Unresolved records))
     (Invalid observer)))

; Track all possible current states. Multiple paths may reconverge;
; for trace membership only, multiplicities do not matter.
(= (watch:possible $views (Monitor $start $rows $labels) $log)
   (foldl-atom $log ($start) $states $sample
     (foldl-atom $states () $next $i
       (if (== (index-atom $views (index-atom $labels $i)) $sample)
         (ev:union $next (index-atom $rows $i)) $next))))

(= (watch:read (Models $rows $left $right) $d $reports)
   (let $views (map-atom (set:indices $rows) $i (set:observe (Material compact $i $rows) $d))
     (watch:classify $views $left $right $reports)))

(= (watch:classify $views $left $right $reports)
     (case ((== (watch:possible $views $left $reports) ())
            (== (watch:possible $views $right $reports) ()))
       (((False True) Delivered)
        ((True False) Missing)
        ((True True) OutsideModels)
        ((False False) StillOpen))))

; A pure instrument-side calculation, before messages cross a boundary.
; Class numbers travel only inside this closure. They preserve report
; equality for one alphabet and depth; they do not reconstruct reports.
(= (watch:reader (Models $rows $left $right) $d)
   (case (twin:admit $rows $left $right $d)
     ((Admitted
       (let $cs (twin:colours $rows (set:initial $rows) $d)
         (fn labels (watch:recognize $cs $left $right labels))))
      ($other $other))))

(= (watch:recognize $cs $left $right $xs)
   (if (and (== (get-metatype $xs) Expression) (set:closed $xs))
     (if (foldl-atom $xs True $ok $j (and $ok (set:index $j (size-atom $cs))))
       (watch:classify $cs $left $right (map-atom $xs $j (index-atom $cs $j)))
       (Invalid letter))
     (Unresolved records)))

; The granted claim also carries the compatible state pairs used by
; the diagnosis. Store the same addresses as a material relation, with
; the rank table kept separately. Equal readings do not merge sources.
(= (watch:points (Models $rs $left $right) $d $table)
   (let* (((Monitor $i $rows $labels) $left)
          ((Fibre $dict $type) (twin:fibre $rs $left $right $d))
          ($n (nat:term (size-atom $table)))
          ($values (foldl-atom (reverse $table) end $rest (($x $y) $rank)
              (let* (($label (index-atom $labels $x))
                     ($view (set:observe (Material compact $label $rs) $d))
                     ($v (twin:point $x $y (set:pos $dict $view))))
                (quote (Pair $v $rest))))))
     (quote (Has $values (Ref Tuple $type $n)))))

(= (watch:relation (Selected $score (Plan $d $n $fee $via (Separated $k $table))) $budget)
   (relation:slice (map-atom $table ($p $rank) $p) $budget))

; Check the proposed price and depth against the owner's bounds.
; Scoring, similarity, a "Native" tag or a proposed price alone cannot
; supply a missing proof or a person's consent.
(= (watch:request $who $models $bounds $selected $alternative $article $fuel)
   (if (set:closed ($who $models $bounds $selected $alternative $article))
     (case ($models $bounds $selected)
       ((((Models $alphabet $l $r) (Limits $max $money)
          (Selected $score (Plan $d $n $fee $via (Separated $count $table))))
         (if (and (== (get-metatype $who) Symbol)
                  (foldl-atom ($max $money $d $n $fee $count) True $v $k (and $v (set:nat $k))))
           (if (and (<= $d $max) (<= $fee $money))
             (if (and (== $n $count)
                      (twin:check $alphabet $l $r $d (Separated $n $table)))
               (case (watch:review $alternative $article $fuel)
                 (((Tariff $code $why $support)
                    (watch:certify (Scan $who $models $bounds $d $n $fee $code) $table $why))
                  ($other $other)))
               (Refused diagnosis))
             (Refused limits))
           (Invalid input)))
        (($a $b Wait) Wait)
        ($other (Invalid plan))))
     (Unresolved open request)))

(= (watch:certify $scan $table (Has $proof $law))
   (let (Scan $who $models $bounds $d $n $fee $code) $scan
     (let $charged (watch:price $code $n)
       (if (nat:integer? $charged)
         (if (== $charged $fee)
           (let* (($k (nat:term $n)) ($price (nat:term $fee))
                  ($cost (quote (Id Nat (App $code $k) $price)))
                  ((Has $vs $T) (watch:points $models $d $table))
                  ($requires (quote (Has (Pair $proof (Pair (Refl $price) $vs))
                                    (Sigma evidence $law (Sigma paid $cost $T))))))
             (quote (Request $scan $requires)))
           (Refused price))
         (Unresolved price)))))

; The instrument holds the raw log. Its sealed world contains only
; the requested projection, not the unread suffix or the full rows.
; Each invitation binds a person, the experiment and the exact code.
(= (watch:open $who $models $bounds $chosen $code $article $fuel $address $input)
   (if (mail:address? $address)
     (case (watch:request $who $models $bounds $chosen $code $article $fuel)
       (((Request $scan $premise) (watch:install $scan $premise $address $input))
        ($other $other)))
     (Invalid address)))

(= (watch:install $scan $premise $address $input)
   (let (Scan $who $models $bounds $d $n $fee $code) $scan
     (case (watch:sample $models $d $n $input)
       (((Reports $xs)
          (let* (($facts (quote ((Invited $who) (LimitsFor $who $bounds)
                                (Send $who $xs)
                                (Receive $who (fn packet (Inbox $who $d $n packet))))))
                 ($w (world:recorded $facts))
                 ($comm (quote (Rule (, (read (LimitsFor $who $bounds)) (take (Agree $who))
                                      (take (Send $who $msg))
                                      (take (Receive $who (fn x (ctx $body x)))))
                                    (ctx $body $msg))))
                 ($grant (world:grant $w (quote (Requires $premise $comm))))
                 ($card (care:card $w $who $address $scan))
                 ($lock (world:seal $w)))
            (case $grant
              (((NativeHandle "relay-grant" $id)
                  (if (== $lock sealed) (Watch $scan $w $grant $card) NotSealed))
               ($other (NoGrant $other))))))
        ($other $other)))))

; The same record can be recognizable under one reading and outside
; both models under another. Reject the wrong horizon before inference.
(= (watch:listen $scan $outcome)
   (if (set:closed ($scan $outcome))
      (watch:listen-closed $scan $outcome)
      (Unresolved observation)))

(= (watch:listen-closed $scan $outcome)
   (case ($scan $outcome)
     ((((Scan $who (Models $rs $l $r) $bounds $d $n $fee $code)
        (Committed ((Inbox $who $d $n $reports))))
       (if (and (== (get-metatype $reports) Expression)
                (== (twin:admit $rs $l $r $d) Admitted))
         (if (and (== (size-atom $reports) $n)
                  (foldl-atom $reports True $ok $v
                    (and $ok (if (set:shadow? $v) (== (index-atom $v 1) $d) False))))
           (Under $who $d $n (watch:read (Models $rs $l $r) $d $reports))
           (Invalid records))
         (Invalid observation)))
      ($other (NotReceived $outcome)))))

(= (watch:reply (Watch $scan $w $g $card) $key $vote)
   (care:reply $key $card $vote $scan))

(= (watch:propose (Watch $scan $w $g $card)) (propose $g))

(= (watch:commit (Watch $scan $w $g $card) $ticket)
   (watch:listen $scan (commit $g $ticket)))

(= (watch:history (Watch $scan $w $g $card)) (world:history $w))
