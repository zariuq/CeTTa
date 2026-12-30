!(import-as! &self numerals nat)

; A read-only mathematical module has its own basis. Only mathematical
; declarations cross this boundary, never equations, grants or registries.
(= (math:document $tail)
   (let $defs (filter-atom (cdr-atom (type:declarations)) (: $label $body) (not (== $label Nat)))
     (cons-atom Source
       (if (== $tail ())
          (map-atom $defs $e (quote (Record $e)))
          (let $rev (foldl-atom $defs () $acc $e (cons-atom (quote (Record $e)) $acc))
             (foldl-atom $rev $tail $a $r (cons-atom $r $a)))))))

(= (math:freeze) (module:install (math:document ())))

; Save a judgment against an immutable mathematical module. The key
; names the scoped signature including the basis and the rules version.
; This is a replay request, not a certificate validated by another kernel.
(= (math:stamp $module)
   (case (module:query $module (quote (type:declarations)))
     (((Answers ($declarations))
       (case (source:write atoms (Source (Record
               (RelayMath 1 $declarations (module:inspect $module)))))
         (((Unreadable $why) (NotRecorded $why))
          ($canonical (Signature (sha256 $canonical))))))
      ($bad (NotRecorded $bad)))))

(= (math:question $q)
   (case $q
     (((type:infer $x) True) ((type:normal $x) True)
      ((type:check $x $t) True) ((type:uses $x $t) True) ((type:equal $a $x $y) True)
      ((type:levels $x $t) True) ((type:check $x $t (Levels $i $j $k)) True)
      ((type:equal $a $x $y (Levels $i $j $k)) True)
      ((type:uses $x $t (Without $names)) True)
      ((type:induction $family) True) ((type:elaborate $x) True)
      ((type:specialize $x) True) ((type:spine $x $args) True)
      ($other False))))

; The installed module is immutable. Capture its signature with that
; module, not a result or a mutable registry. Calling the function
; still checks the scope and submits each question separately.
(= (math:reviewer $module)
   (let $stamp (math:stamp $module)
     (fn question
       (case (scope:generalize question)
         (((Contextual 0 $q)
           (if (math:question $q)
             (case $stamp
               (((Signature $key)
                 (case (module:query $module $q)
                   (((Answers ($answer)) (Judged $key $q $answer))
                    ($other (NotRecorded $other)))))
                ($bad $bad)))
             NotAJudgment))
          ($open OpenQuery))))))

(= (math:review $module $question)
   (App (math:reviewer $module) $question))

; Comparing two descriptions cannot by itself establish replay.
(= (math:compare-records $record $fresh)
   (case ($record $fresh)
     ((((Judged $key $q $old) (Judged $next $request $new))
        (if (== $q $request)
          (if (== $key $next)
             (if (== $old $new) SameRecord ChangedAnswer)
             ChangedSignature)
          ChangedQuestion))
      (($prior (NotRecorded $why)) (NotRecorded $why))
      (($prior OpenQuery) OpenQuery)
      (($prior NotAJudgment) NotAJudgment)
      ($bad InvalidRecord))))

(= (math:recheck $module $record)
   (case $record
     (((Judged $key $q $old)
       (case (math:compare-records $record (math:review $module $q))
         ((SameRecord Replayed) ($why $why))))
      ($bad InvalidRecord))))

; Observe gives the input domain, two type families and a readout.
; Check the functions at their declared family even if the readout
; discards part of a result. The input variable is shared by both sides.
(= (math:pointwise (Observe $input $value $result $read) $left $right)
   (let* (($function (quote (Pi x $input (App $value x))))
          ($view (quote (Ann (Pi x $input (Pi y (App $value x) (App $result x))) $read))))
     (quote (Pi x $input
       (Id (App $result x)
         (App (App $view x) (App (Ann $function $left) x))
         (App (App $view x) (App (Ann $function $right) x)))))))

(= (math:agreement $m $obs $left $right $proof $levels)
   (case $obs
     (((Observe $input $value $result $read)
       (let $claim (math:pointwise $obs $left $right)
         (math:review $m (quote (type:check $proof $claim $levels)))))
      ($other (Outside observation)))))

; A successful check travels with its exact question. Reconstruct the
; requested comparison before replay, including the readout and both
; functions. A different question needs a fresh check.
(= (math:replay-agreement $m $obs $left $right $record)
   (case (scope:generalize (quote ($obs $left $right $record)))
     (((Contextual 0 ((Observe $a $b $c $read) $f $g
         (Judged $key (type:check $p $statement (Levels $i $j $k)) (Checked $answer))))
       (if (== $statement (math:pointwise $obs $left $right))
           (math:recheck $m $record) ChangedQuestion))
      ((Contextual 0 $other) NotAnAgreement)
      ($open OpenQuery))))

; A view gives the input type X, a key into Q and an observation into Y.
; Ask for the full Respects judgment, even if a module gives the name
; Respects another meaning. Both functions must have the requested type.
(= (math:fibre-law (View $X $Q $key $Y $f))
   (let* (($p (quote (Ann (Pi $X $Q) $key)))
          ($g (quote (Ann (Pi $X $Y) $f))))
     (quote (Pi $X (Pi $X
       (Pi (Id $Q (App $p (idx 1)) (App $p (idx 0)))
           (Id $Y (App $g (idx 2)) (App $g (idx 1)))))))))

(= (math:check-at $p $claim $bounds)
   (case $bounds
     ((Declared (quote (type:check $p $claim)))
      ((Levels $i $j $k) (quote (type:check $p $claim $bounds)))
      ($_ NotAJudgment))))

; The bounds belong to the question, even when no law was established.
(= (math:bounds $record)
   (case $record
     (((Judged $_s (type:check $_p $_t (Levels $i $j $k)) $_answer) (Levels $i $j $k))
      ((Try $_p (Levels $i $j $k)) (Levels $i $j $k))
      ($_ Declared))))

(= (math:respects $m $view $p $levels)
   (case (scope:generalize (quote (Test $view $p $levels)))
     (((Contextual 0 (Test (View $_X $_Q $_key $_Y $_f) $_p $_bounds))
       (math:review $m (math:check-at $p (math:fibre-law $view) $levels)))
      ((Contextual 0 $_) (Outside observation))
      ($_ OpenQuery))))

(= (math:use-law $m $view $record $p $claim $bounds)
   (if (== $claim (math:fibre-law $view))
     (case (math:recheck $m $record)
       ((Replayed (quote (Shared (Ann $claim $p) $bounds)))
        ($why (Direct $why))))
     (Direct ChangedQuestion)))

(= (math:sharing $m $view $record)
   (case $record
     (((Judged $_key (type:check $p $claim (Levels $i $j $k)) (Checked $_T))
       (math:use-law $m $view $record $p $claim (Levels $i $j $k)))
      ((Judged $_key (type:check $p $claim) (Checked $_T))
       (math:use-law $m $view $record $p $claim Declared))
      ($_ (Direct NoProof)))))

(= (math:read-at $m $X $Y $f $x)
   (case (module:query $m (quote (type:normal (App (Ann (Pi $X $Y) $f) $x))))
     (((Answers ((Normal $_T $v))) (quote (Value $v)))
      ((Answers ((Rejected $why $q))) (quote (Invalid $x (Rejected $why $q))))
      ($why (quote (Unresolved $x $why))))))

(= (math:compute $m (View $X $_Q $_key $Y $f) $x)
   (case (math:read-at $m $X $Y $f $x)
     (((Value $v) (quote (Computed $x $v (Refl $v))))
      ($why $why))))

; Each row answers the caller's original question. It can be checked
; again without a table or a witness that this was the first occurrence.
(= (math:row-claim (View $X $_Q $_key $Y $f) $x $v)
   (quote (Id $Y (App (Ann (Pi $X $Y) $f) $x) $v)))

; Checking the full result equality here would normalize the expensive
; observation again. Check the key path, then apply the checked law.
; The recipient can replay this term against the original input.
(= (math:key-path $m (View $X $Q $key $_Y $_f) $law $levels $x $a $k)
   (let* (($p (quote (Ann (Pi $X $Q) $key)))
          ($claim (quote (Id $Q (App $p $x) (App $p $a)))))
     (case (module:query $m (math:check-at (quote (Refl $k)) $claim $levels))
       (((Answers ((Checked $_T)))
         (quote (Path (App (App (App $law $x) $a) (Refl $k)))))
        ($_ Unresolved)))))

(= (math:lookup $m $view $law $levels $space $x $k)
   (case (match $space (Entry $k $a $v) (quote (Hit $a $v)))
     ((Empty
       (case (math:compute $m $view $x)
         (((Computed $_ $v $path)
           (let $_ok (add-atom $space (quote (Entry $k $x $v)))
             (quote (Computed $x $v $path))))
          ($why $why))))
      ((Hit $a $v)
       (case (math:key-path $m $view $law $levels $x $a $k)
         (((Path $path) (quote (Reused $x $v $path)))
          ($_ (math:compute $m $view $x)))))
      ($_ (math:compute $m $view $x)))))

; Like math:reviewer, retain a checked interpretation of one immutable
; module. Answer tables live for just one invocation of the reader.
(= (math:observer $m $view $record)
   (case (scope:generalize (quote (Use $view $record)))
     (((Contextual 0 (Use (View $_X $_Q $_p $_Y $_f) $_r))
       (let $route (math:sharing $m $view $record)
         (Ready (fn rows (math:visit $m $view $route rows)))))
      ((Contextual 0 $_) (Outside observation))
      ($_ OpenQuery))))

(= (math:batch $m $view $record $rows)
   (case (math:observer $m $view $record)
     (((Ready $read) (App $read $rows))
      ($why $why))))

; Key classification is shared by planning and execution. Keep each
; occurrence in the caller's order, even when two keys compare equal.
(= (math:serve $m $view $route $rows $prepared)
   (case $route
     (((Shared $law $levels)
        (let* (((View $X $Q $key $_Y $_f) $view)
               ($space (new-space))
               ($answers (map-atom (range-atom 0 (size-atom $rows)) $i
                  (let* (($x (index-atom $rows $i))
                         ($value (if (== $prepared Later)
                                   (math:read-at $m $X $Q $key $x)
                                   (index-atom $prepared $i))))
                    (case $value
                      (((Value $k) (math:lookup $m $view $law $levels $space $x $k))
                       ($_ (math:compute $m $view $x))))))))
          (quote (Batch Shared $answers))))
      ($why (let $answers (map-atom $rows $x (math:compute $m $view $x))
               (quote (Batch $why $answers)))))))

(= (math:visit $m $view $route $inputs)
   (case (scope:generalize $inputs)
     (((Contextual 0 $rows)
       (if (== (get-metatype $rows) Expression)
           (math:serve $m $view $route $rows Later)
           (Outside inputs)))
      ($_ OpenQuery))))

; Prices are nonnegative estimates in a common unit. The setup charge
; is paid once per batch. With d distinct keys, d answers must be
; computed and retained. Every other occurrence needs a key proof.
(= (math:remaining (Prices $setup $_key $body $keep $hit) $n $d)
   (+ $setup (+ (* $d (+ $body $keep)) (* (- $n $d) $hit))))

(= (math:direct $m $view $record $rows $reason)
   (let $batch (math:serve $m $view (Direct Price) $rows Later)
     (quote (Decision $reason $record $batch))))

; A lower bound before classification. Inspect permits an attempt,
; never the reuse of an answer. The estimate can precede proof search.
(= (math:estimate $n $prices)
   (case $prices
     (((Prices $_setup $key $body $keep $hit)
       (if (foldl-atom (cdr-atom $prices) (nat:integer? $n) $ok $v (and $ok (nat:integer? $v)))
         (let* (($direct (* $n $body))
                ($scan (* $n $key))
                ($cheapest (if (or (== $n 0) (< (+ $body $keep) $hit)) $n 1))
                ($best (+ $scan (math:remaining $prices $n $cheapest))))
            (if (<= $direct $best)
              (Skip $direct $best)
              (Inspect $direct $best $scan)))
         Unpriced))
      ($_ Unpriced))))

; For repeated demand for the same law, count the work that could
; have been saved so far. The first field of the next quote is the
; remaining threshold. The cost of the proof itself has not changed.
(= (math:break-even $n $prices)
   (case (math:estimate $n $prices)
     (((Skip $direct $best)
       (let* (((Prices $left $key $body $keep $hit) $prices)
              ($gap (- $best $direct))
              ($next (if (< $gap $left) $gap $left)))
         (Defer $direct $best (Prices $next $key $body $keep $hit))))
      ($other $other))))

(= (math:price $m $view $record $rows $prices)
   (case (math:estimate (size-atom $rows) $prices)
     (((Inspect $direct $_best $scan) (math:inspect $m $view $record $rows $prices $scan $direct))
      ($reason (math:direct $m $view $record $rows $reason)))))

; Try is an unchecked proof term in the requested module. Submit the
; exact question once, only on the profitable path. A supplied judgment
; instead needs the usual independent check of its signature and answer.
(= (math:admit $m $view $record)
   (case $record
     (((Try $p $bounds)
        (let $fresh (math:respects $m $view $p $bounds)
          (case $fresh
            (((Judged $_s $_q (Checked $_T))
              (let $law (math:fibre-law $view)
                 (quote (Basis $fresh (Shared (Ann $law $p) $bounds)))))
             ((Judged $_s $_q $_answer) (quote (Basis $fresh (Direct NoProof))))
             ($_ (quote (Basis $record (Direct NoProof))))))))
      ($_ (let $route (math:sharing $m $view $record) (quote (Basis $record $route)))))))

(= (math:inspect $m $view $record $rows $prices $scan $direct)
   (let* (((View $X $Q $key $_Y $_f) $view)
          ($keys (map-atom $rows $x (math:read-at $m $X $Q $key $x))))
     (if (foldl-atom $keys True $ok $q (and $ok (== (car-atom $q) Value)))
       (let* (($d (size-atom (unique-atom $keys)))
              ($next (math:remaining $prices (size-atom $rows) $d))
              ($quote (Inspected $d $scan $direct $next)))
         (if (< $next $direct)
            (let* (((Basis $basis $route) (math:admit $m $view $record))
                   ($batch (math:serve $m $view $route $rows $keys)))
               (quote (Decision $quote $basis $batch)))
            (math:direct $m $view $record $rows $quote)))
       (math:direct $m $view $record $rows (UnknownKey $scan)))))

(= (math:priced-batch $m $view $record $inputs $prices)
   (case (scope:generalize (quote (Plan $view $record $inputs $prices)))
     (((Contextual 0 (Plan (View $_X $_Q $_key $_Y $_f) $_r $rows $_cost))
        (if (== (get-metatype $rows) Expression)
          (case $record
            (((Judged $_s $_q (Checked $_T)) (math:price $m $view $record $rows $prices))
             ((Try $_p Declared) (math:price $m $view $record $rows $prices))
             ((Try $_p (Levels $i $j $k))
              (if (and (nat:integer? $i) (and (nat:integer? $j) (nat:integer? $k)))
                (math:price $m $view $record $rows $prices) (Outside bounds)))
             ((Try $_p $_bad) (Outside bounds))
             ($_ (math:direct $m $view $record $rows NoLaw))))
          (Outside inputs)))
      ((Contextual 0 $_) (Outside observation))
      ($_ OpenQuery))))

; Only a reflexive row can be used as a representative. An arbitrary
; path to v does not make v convertible to the observation at x.
(= (math:confirm $m $view $route $bounds $past $input $row)
   (case $row
     (((Computed $x $v (Refl $w))
        (if (and (== $input $x) (== $v $w))
          (let $claim (math:row-claim $view $input $v)
            (case (module:query $m (math:check-at (quote (Refl $v)) $claim $bounds))
              (((Answers ((Checked $_T)))
                 (let $_ok (add-atom $past (quote (Verified $x $v))) True))
               ((Answers ((Residual $_why $_q))) Pending)
               ($_ False))))
          False))
      ((Reused $x $v $path)
        (case (quote ($route $path))
          ((((Shared $law $levels) (App (App (App $_p $_arg) $a) (Refl $k)))
             (if (and (== $x $input)
                      (> (count (reify (match $past (Verified $a $v) yes))) 0))
               (case (math:key-path $m $view $law $levels $input $a $k)
                 (((Path $expected) (== $expected $path)) ($_ False)))
               False))
           ($_ False))))
      ((Unresolved $_x $_why)
        (if (== $row (math:compute $m $view $input)) Pending False))
      ($_ False))))

; A pending row confers no evidence. Confirm it independently and
; continue checking the suffix. A later bad row still refuses the batch.
(= (math:review-row $m $view $route $bounds $past $input $row $i $state)
   (case $state
     (((Refused $_where) $state)
      ($_ (case (math:confirm $m $view $route $bounds $past $input $row)
            ((True $state)
             (Pending (if (== $state Replayed) (Pending $i) $state))
             ($_ (Refused $i))))))))

; A new reader checks the law and each representative from scratch.
; An earlier row from a different batch cannot discharge an obligation.
(= (math:replay-batch $m $view $record $inputs $batch)
   (case (scope:generalize (quote (Check $view $record $inputs $batch)))
     (((Contextual 0 (Check (View $_X $_Q $_p $_Y $_f) $_r $_xs (Batch $mode $rows)))
        (if (and (== (get-metatype $inputs) Expression) (== (get-metatype $rows) Expression))
          ; A price can decline sharing. A direct batch must prove
          ; every row independently, under the original bounds.
          (let* (($route (if (== $mode (Direct Price)) (Direct Price)
                             (math:sharing $m $view $record)))
                 ($bounds (math:bounds $record))
                 ($expected (case $route (((Shared $_law $_levels) Shared) ($why $why)))))
            (if (and (== $mode $expected) (== (size-atom $rows) (size-atom $inputs)))
              (let $past (new-space)
                (foldl-atom (range-atom 0 (size-atom $rows)) Replayed $answer $i
                  (math:review-row $m $view $route $bounds $past
                    (index-atom $inputs $i) (index-atom $rows $i) $i $answer)))
              (Refused batch)))
          (Outside inputs)))
      ((Contextual 0 $_) (Refused batch))
      ($_ OpenQuery))))

; A historical judgment cannot by itself justify a current call. Check
; that the ordinary unary definition, with the helpers it resolves here,
; still agrees with its mathematical reference at every input.
(= (math:replay-calls $view $record $inputs $batch)
   (case (scope:generalize (quote (Calls $view $record $inputs $batch)))
     (((Contextual 0 (Calls (View $X $_Q $_key $Y (Ref $f)) $_r $_xs $_batch))
       (if (== (get-metatype $f) Symbol)
         (let* (($bounds (math:bounds $record))
                ($path (quote (Lam $X (Refl (Ref $f (idx 0))))))
                ($goal (quote (Pi $X (Id $Y ($f (idx 0)) (Ref $f (idx 0)))))))
           (case (if (== $bounds Declared) (type:check $path $goal) (type:check $path $goal $bounds))
             (((Checked $_T) (math:replay-batch (math:freeze) $view $record $inputs $batch))
              ($why (Withheld (car-atom $why))))))
         (Outside function)))
      ((Contextual 0 $_) (Outside function))
      ($_ OpenQuery))))

; A different dialect may present a closed mathematical signature.
; Install declarations only. Its equations and commands stay with the
; caller. The receiver reconstructs the law and checks every use here.
(: math:arguments (AbtSignature math:receive (Fields source question) Bind0))
(: (Strategy math:receive) (seq))
(= (math:declaration $row)
   (case $row
     (((Record (: $name (Definition $_T $_body))) (== (get-metatype $name) Symbol))
      ((Record (: $name (Opaque $_T $_body))) (== (get-metatype $name) Symbol))
      ((Record (: $name (Inductive $_n $_kind $_cases))) (== (get-metatype $name) Symbol))
      ((Record (: (Levels $name) (FromParameter $_n))) (== (get-metatype $name) Symbol))
      ($_ False))))

(= (math:receive $source $question)
   (case (scope:generalize (quote (Use $source $question)))
     (((Contextual 0 (Use $doc $q))
       (if (and (== (get-metatype $doc) Expression) (not (== $doc ())))
         (if (and (== (car-atom $doc) Source)
                  (foldl-atom (cdr-atom $doc) True $ok $row (and $ok (math:declaration $row))))
           (let $m (module:install $doc)
             (case $m
               (((NativeHandle "relay-module" $_id)
                 (case $q
                    (((Respects $view $p $levels) (math:respects $m $view $p $levels))
                     ((Batch $view $law $inputs) (math:batch $m $view $law $inputs))
                     ((PricedBatch $view $law $inputs $prices)
                       (math:priced-batch $m $view $law $inputs $prices))
                     ((Replay $view $law $inputs $rows)
                       (math:replay-batch $m $view $law $inputs $rows))
                     ($_ (Outside question)))))
                ($_ (Outside declarations)))))
           (Outside declarations))
         (Outside declarations)))
      ($_ (Outside data)))))

; A signature change invalidates a stamp, not necessarily its result.
; Replay at the origin first. The destination judges the old equation
; at the old interface, interpreting its references in the new module.
; A positive answer is a fresh judgment, not a transfer of authority.
(= (math:carry $origin $target $record)
   (car-atom (math:carry-all $origin $target (cons-atom $record ()))))

(= (math:carry-all $origin $target $records)
   (delay $before (math:reviewer $origin)
     (delay $after (math:reviewer $target)
       (map-atom $records $record
         (case (scope:generalize $record)
           (((Contextual 0 (Judged $key (type:normal $term) (Normal $T $value)))
             (let $fresh (App (force $before) (quote (type:normal $term)))
               (case (math:compare-records $record $fresh)
                 ((SameRecord (App (force $after) (quote (type:equal $T $term $value))))
                  ($why (SourceRefused $why))))))
            ((Contextual 0 $other) NotANormalResult)
            ($open OpenRecord)))))))
