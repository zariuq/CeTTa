; Enumerate paths and derivations with a resumable cursor.
;
; gslt:stage-search-diagonal keeps serving callers that ask for one proof.
; The cursor publishes checked proofs once per key, in order of discovery.
; Its state is an ordinary atom that can be printed, stored and resumed in
; another process. One round does finite work. Work bounds belong to the
; cursor's settings, never to the program being searched.
;
;   (every:start QUESTION SETTINGS)          a cursor before any round
;   (every:advance CURSOR)                   (every:advanced NEW CURSOR)
;   (every:resume CURSOR ROUNDS)             the cursor after more rounds
;   (every:published CURSOR)                 the receipts published so far
;   (every:status CURSOR)                    (exhausted CERTIFICATE) or (open)
;
; Questions:
;   (local-paths PROGRAM SORT FROM TO)       every path FROM ~>* TO
;   (local-judgment PROGRAM CLAIM)           every derivation of CLAIM
;   (local-judgment PROGRAM CLAIM (supply TERM ...))
;                                            the same, offering closed terms
;                                            to the unknowns at every level
;   (stage-paths PROBES LEFT RIGHT LIBRARY)  every path at every listed probe
;   (diagram-paths ARROWS LEFT RIGHT LIBRARY)
;                                            every path at every cospan of
;                                            the arrow listing
;   (stage-judgment VISITS POINT LIBRARY)    every derivation at every visit
;
; Settings: (every:settings UNIT SCHEDULE). A description served for the
; n-th time grants UNIT * n per search and check. For a path of rank k,
; one native call pools the k per-step allowances. The separate replay
; still gets UNIT * n. SCHEDULE is diagonal (fair dovetailing over
; probe indices) or sequential (all work to the first index, for contrast).
; Listings of probes and visits come from the stage search and from the
; route producers of tcalc_gslt_growth (sequences and arrow listings).
!(import! &self "tcalc_gslt_ind.metta")

(= (every:unit (every:settings $unit $schedule)) $unit)
(= (every:schedule (every:settings $unit $schedule)) $schedule)
(= (every:work $settings $level) (* (every:unit $settings) $level))
(= (every:profile $settings $level) (gslt:stage-profile (every:work $settings $level) presentation))

(= (every:items $program $goal $settings $level)
   (gslt:tuple-list (gslt:run-stage-goal $program $goal (every:profile $settings $level))))

;; ---------------------------------------------------------------------
;; At turn n try the new rank and revisit rank 1 + v₂(n) with the
;; same larger allowance. Every positive rank gets unbounded work.
;; An abundant family of short proofs cannot hide a fixed rank.
(= (every:retry $n)
   (if (or (<= $n 1) (== (% $n 2) 1)) 1 (+ 1 (every:retry (floor-math (/ $n 2))))))

(= (every:paths-in LNil) LNil)
(= (every:paths-in (LCons $item $rest))
   (case $item
     (((reached $claim) (LCons $claim (every:paths-in $rest)))
      ($other (every:paths-in $rest)))))

(= (every:complete LNil) False)
(= (every:complete (LCons $item $rest))
   (case $item
     (((derivations complete $work) True)
      ($other (every:complete $rest)))))

;; Identity of proofs

; A path is the sequence of its rule and equation uses. Two ways of
; cutting the same uses into edges describe one proof.
(= (every:uses (prove $sorts $x $relation $y $w)) (gslt:receipt-fields witness $w))
(= (every:flatten LNil) LNil)
(= (every:flatten (LCons $claim $rest)) (gslt:append (every:uses $claim) (every:flatten $rest)))
(= (every:path-key (prove $sort $from ~>* $to $witness))
   (if (== (car-atom $witness) derivation)
       (every:derivation-key $witness)
       (cons-atom uses (gslt:list-to-tuple (every:flatten (gslt:receipt-fields witness $witness))))))

; A derivation shares a node among several citations. Unfold it: two
; sharings of one tree are one proof; a different tree is another.
(= (every:unfold-at $items $i)
   (case (gslt:nth $items (- $i 1))
     (((some (inference $sequent $rule $fresh $parents $reads $members))
       (cons-atom node (cons-atom $sequent (cons-atom $rule (cons-atom $fresh (cons-atom $reads
         (cons-atom $members (gslt:list-to-tuple
           (every:unfold-list $items (gslt:receipt-fields parents $parents))))))))))
      ((some (computed $sequent $slot $claim $parents))
       (computed $sequent $slot $claim
         (gslt:list-to-tuple (every:unfold-list $items (gslt:receipt-fields parents $parents)))))
      ((some $other) (opaque $other))
      (none (missing $i)))))
(= (every:unfold-list $items LNil) LNil)
(= (every:unfold-list $items (LCons $p $rest))
   (LCons (every:unfold-at $items $p) (every:unfold-list $items $rest)))
(= (every:derivation-key $derivation)
   (let $items (gslt:receipt-fields derivation $derivation)
     (every:unfold-at $items (gslt:length $items))))

;; ---------------------------------------------------------------------
;; Local searches at one compiled program

; The native proof cursor keeps the entire path, including any
; judgments used by rules or equations, in one replayable claim.
(= (every:path-search $program $sort $from $to)
   (PathSearch $program $sort $from $to 0 False))

; Take an increasing prefix before replay. The native status follows
; the last claim, so a truncated list cannot announce completion.
(= (every:prefix $limit $items)
   (if (or (<= $limit 0) (== $items ())) LNil
       (let ($x $tail) (decons-atom $items)
         (LCons $x (every:prefix (- $limit 1) $tail)))))

(= (every:paths-at $program $sort $from $to $rank $settings $level)
   (every:prefix (+ 1 (* $level $level))
     (gslt:run-stage-goal $program (derivations $sort $from ~>* $to (proofs $rank))
       (every:profile $settings (* $rank $level)))))

(= (every:step-paths (PathSearch $program $sort $from $to $level True) $settings)
   (Stepped LNil (PathSearch $program $sort $from $to (+ $level 1) True)))
(= (every:step-paths (PathSearch $program $sort $from $to $level False) $settings)
   (let* (($next (+ $level 1))
          ($retry (every:retry $next))
          ($items (every:paths-at $program $sort $from $to $next $settings $next))
          ($settled (every:complete $items))
          ($older (if (or $settled (== $next $retry)) LNil
                     (every:paths-at $program $sort $from $to $retry $settings $next))))
     (Stepped (every:paths-in (gslt:append $items $older))
       (PathSearch $program $sort $from $to $next (or $settled (every:complete $older))))))

; (JudgmentSearch PROGRAM CLAIM SUPPLY LEVEL STATUS). SUPPLY is none or
; a tuple of closed terms offered to every unknown at each level, such
; as the abstractions of every:abstractions. Offers are hints: each proof
; still replays with the ordinary reader.
(= (every:judgment-search $program $claim) (JudgmentSearch $program $claim none 0 open))
(= (every:judgment-search $program $claim $supply) (JudgmentSearch $program $claim $supply 0 open))

; Closed abstractions over the given binder names whose body is one of
; the bound names or one of the constants: every projection and every
; constant function of that arity, written (x. (y. BODY)).
(= (every:abstractions $names $constants)
   (let $binders (gslt:tuple-list $names)
     (gslt:list-to-tuple
       (every:lambdas $binders (gslt:append $binders (gslt:tuple-list $constants))))))
(= (every:lambdas $binders LNil) LNil)
(= (every:lambdas $binders (LCons $body $rest))
   (LCons (every:lambda $binders $body) (every:lambdas $binders $rest)))
(= (every:lambda LNil $body) $body)
(= (every:lambda (LCons $name $rest) $body)
   (cons-atom (every:binder $name) (cons-atom (every:lambda $rest $body) ())))
(= (every:binder $name) (parse (format-args "{}." ((repr $name)))))

(= (every:derivations-in LNil) LNil)
(= (every:derivations-in (LCons $item $rest))
   (if (== (car-atom $item) derivation) (LCons $item (every:derivations-in $rest))
       (every:derivations-in $rest)))

; The native family is saturated when it reports complete at this rank.
(= (every:family-status LNil) open)
(= (every:family-status (LCons $item $rest))
   (case $item
     (((proofs $name complete (rank $r) (count $n)) (saturated $r $n))
      ($other (every:family-status $rest)))))

(= (every:goal-at $claim none $level) (derive $claim (proofs $level)))
(= (every:goal-at $claim (supply $terms) $level)
   (derive $claim (cons-atom suggest $terms) (proofs $level)))

(= (every:step-judgment (JudgmentSearch $program $claim $supply $level $previous) $settings)
   (let* (($next (+ $level 1))
          ($items (every:items $program (every:goal-at $claim $supply $next) $settings $next))
          ($proofs (every:derivations-in $items))
          ($status (case (every:family-status $items)
                     (((saturated $r $n)
                       (if (== (gslt:length $proofs) $n) (saturated $r $n) open))
                      ($other open)))))
     (let* (($retry (every:retry $next))
            ($older (if (or (not (== $status open)) (== $next $retry)) LNil
                     (every:items $program (every:goal-at $claim $supply $retry) $settings $next))))
       (Stepped (gslt:append $proofs (every:derivations-in $older))
                (JudgmentSearch $program $claim $supply $next $status)))))

;; ---------------------------------------------------------------------
;; Checking with the ordinary readers before publication

(= (every:checked-path $program $claim $settings $level)
   (case (every:items $program (check-proof $claim) $settings $level)
     (((LCons (proof checked $work) LNil) True)
      ($other False))))

(= (every:checked-derivation $program $claim $proof $settings $level)
   (case (gslt:replay-claim $program $claim $proof (every:profile $settings $level))
     (((Ok $root) True)
      ($other False))))

;; ---------------------------------------------------------------------
;; Sources: one description of the question, with its local search

; Preparing a route needs work too. Each unsuccessful attempt advances
; its local level. Only a definite refusal retires that description.
(= (every:prepare-paths $left $right $library $settings $probe $level)
   (case (gslt:prepare-stage-probe $left $right $probe $library
           (every:profile $settings (+ $level 1)))
     (((Ok $lang (StageGoal $program (prove $sort $from ~>* $to)))
       (PathSearch $program $sort $from $to $level False))
      ((gslt:refused $why $info) (Inert (gslt:refused $why $info)))
      ($other (Opening (+ $level 1))))))

(= (every:prepare (stage-paths $probes $left $right $library) $settings $probe $level)
   (every:prepare-paths $left $right $library $settings $probe $level))
(= (every:prepare (diagram-paths $arrows $left $right $library) $settings $probe $level)
   (every:prepare-paths $left $right $library $settings $probe $level))
(= (every:prepare (stage-judgment $visits $point $library) $settings $visit $level)
   (case (gslt:visit-judgment $point $visit $library (every:profile $settings (+ $level 1)))
     (((Ok (StageProgram $stage $source $declared) $claim)
       (JudgmentSearch $declared $claim none $level open))
      ((gslt:refused $why $info) (Inert (gslt:refused $why $info)))
      ($other (Opening (+ $level 1))))))

(= (every:open-each $index LNil) LNil)
(= (every:open-each $index (LCons $sample $rest))
   (let $tail (every:open-each $index $rest)
     (case $sample
       (((some $description) (LCons (Source $index $description (Opening 0)) $tail))
        ($other $tail)))))

; The sources a round opens: index ROUND of a listed question, or the one
; local description at round zero.
(= (every:opened (local-paths $program $sort $from $to) $settings $round)
   (if (== $round 0) (LCons (Source 0 here (every:path-search $program $sort $from $to)) LNil) LNil))
(= (every:opened (local-judgment $program $claim) $settings $round)
   (if (== $round 0) (LCons (Source 0 here (every:judgment-search $program $claim)) LNil) LNil))
(= (every:opened (local-judgment $program $claim $supply) $settings $round)
   (if (== $round 0) (LCons (Source 0 here (every:judgment-search $program $claim $supply)) LNil) LNil))
(= (every:opened (stage-paths $probes $left $right $library) $settings $round)
   (if (or (== (every:schedule $settings) diagonal) (== $round 0))
       (every:open-each $round
         (gslt:stage-samples $probes $round))
       LNil))
(= (every:opened (diagram-paths $arrows $left $right $library) $settings $round)
   (let $probes (gslt:diagram-probes $arrows $left $right $library)
     (every:opened (stage-paths $probes $left $right $library) $settings $round)))
(= (every:opened (stage-judgment $visits $point $library) $settings $round)
   (if (or (== (every:schedule $settings) diagonal) (== $round 0))
       (every:open-each $round
         (gslt:stage-samples $visits $round))
       LNil))

;; ---------------------------------------------------------------------
;; Serving a source once: candidates, checked, keyed and wrapped

(= (every:receipt (stage-paths $probes $left $right $library) $index $probe $work $claim)
   (found (probe-at $index $work) (between $left $right) $probe $claim))
(= (every:receipt (diagram-paths $arrows $left $right $library) $index $probe $work $claim)
   (found (probe-at $index $work) (between $left $right) $probe $claim))
(= (every:receipt (stage-judgment $visits $point $library) $index $visit $work $proof)
   (found (probe-at $index $work) (judgment-at $point) $visit $proof))
(= (every:receipt (local-paths $program $sort $from $to) $index $here $work $claim)
   (found (local $work) $claim))
(= (every:receipt (local-judgment $program $claim) $index $here $work $proof)
   (found (local $work) $proof))
(= (every:receipt (local-judgment $program $claim $supply) $index $here $work $proof)
   (found (local $work) $proof))

(= (every:key (PathSearch $p $s $f $t $l $c) $index $description $claim)
   ($index $description (every:path-key $claim)))
(= (every:key (JudgmentSearch $p $c $offers $l $st) $index $description $proof)
   ($index $description (every:derivation-key $proof)))

(= (every:checks (PathSearch $program $s $f $t $level $c) $claim $settings)
   (every:checked-path $program $claim $settings $level))
(= (every:checks (JudgmentSearch $program $claim $offers $level $st) $proof $settings)
   (every:checked-derivation $program $claim $proof $settings $level))

(= (every:step-search (PathSearch $p $s $f $t $l $c) $settings)
   (every:step-paths (PathSearch $p $s $f $t $l $c) $settings))
(= (every:step-search (JudgmentSearch $p $c $offers $l $st) $settings)
   (every:step-judgment (JudgmentSearch $p $c $offers $l $st) $settings))

(= (every:level-of (PathSearch $p $s $f $t $level $c)) $level)
(= (every:level-of (JudgmentSearch $p $c $offers $level $st)) $level)

; All candidates must already be published or pass replay before a
; complete listing can certify exhaustion. A later round retries the rest.
(= (every:publish $question $search $index $description $work LNil $keys $settings)
   (Published LNil $keys True))
(= (every:publish $question $search $index $description $work (LCons $candidate $rest) $keys $settings)
   (let $key (every:key $search $index $description $candidate)
     (if (gslt:member $key $keys)
         (every:publish $question $search $index $description $work $rest $keys $settings)
         (if (every:checks $search $candidate $settings)
             (let (Published $later $all $ready)
                  (every:publish $question $search $index $description $work $rest
                    (gslt:append $keys (LCons $key LNil)) $settings)
               (Published (LCons (every:receipt $question $index $description $work $candidate) $later)
                          $all $ready))
             (let (Published $later $all $ready)
                  (every:publish $question $search $index $description $work $rest $keys $settings)
               (Published $later $all False))))))

(= (every:pending (PathSearch $p $s $f $t $l $c))
   (PathSearch $p $s $f $t $l False))
(= (every:pending (JudgmentSearch $p $c $offers $l $status))
   (JudgmentSearch $p $c $offers $l open))

(= (every:serve $question $settings (Source $index $description $source) $keys)
   (let $search (case $source
                  (((Opening $level) (every:prepare $question $settings $description $level))
                   ($other $other)))
     (case $search
       (((Inert $why) (Served LNil (Source $index $description $search) $keys))
        ((Opening $next) (Served LNil (Source $index $description $search) $keys))
        ($live
         (let* (((Stepped $candidates $after) (every:step-search $search $settings))
                ($work (every:work $settings (every:level-of $after)))
                ((Published $receipts $known $ready)
                 (every:publish $question $after $index $description $work $candidates $keys $settings)))
           (Served $receipts (Source $index $description (if $ready $after (every:pending $after))) $known)))))))

; Diagonal: every open source works once per round. Sequential: only the
; first source ever works.
(= (every:serve-all $question $settings LNil $keys) (ServedAll LNil LNil $keys))
(= (every:serve-all $question $settings (LCons $source $rest) $keys)
   (let* (((Served $new $after $known) (every:serve $question $settings $source $keys))
          ((ServedAll $later $others $all)
           (if (== (every:schedule $settings) sequential) (ServedAll LNil $rest $known)
               (every:serve-all $question $settings $rest $known))))
     (ServedAll (gslt:append $new $later) (LCons $after $others) $all)))

;; ---------------------------------------------------------------------
;; The cursor

(= (every:start $question $settings) (every:cursor 0 $question LNil LNil LNil $settings))

(= (every:advance (every:cursor $round $question $sources $published $keys $settings))
   (let* (($open (gslt:append $sources (every:opened $question $settings $round)))
          ((ServedAll $new $after $known) (every:serve-all $question $settings $open $keys)))
     (every:advanced (gslt:list-to-tuple $new)
       (every:cursor (+ $round 1) $question $after (gslt:append $published $new) $known $settings))))

(= (every:resume $cursor $rounds)
   (if (<= $rounds 0) $cursor
       (case (every:advance $cursor)
         (((every:advanced $new $next) (every:resume $next (- $rounds 1)))))))

(= (every:run $question $settings $rounds) (every:resume (every:start $question $settings) $rounds))

(= (every:published (every:cursor $round $question $sources $published $keys $settings))
   (gslt:list-to-tuple $published))

(= (every:round (every:cursor $round $question $sources $published $keys $settings)) $round)

; Exhaustion needs a certificate: a closed local search or a saturated
; native family. A listed question stays open: the listing can always
; reach a later stage.
(= (every:status (every:cursor $round (local-paths $p $s $f $t) $sources $pub $keys $settings))
   (case $sources
     (((LCons (Source 0 here (PathSearch $a $b $c $d $level True)) LNil)
       (exhausted (closed-search $level)))
      ($other (open)))))
(= (every:status (every:cursor $round (local-judgment $p $c) $sources $pub $keys $settings))
   (every:family-certificate $sources))
(= (every:status (every:cursor $round (local-judgment $p $c $supply) $sources $pub $keys $settings))
   (every:family-certificate $sources))
(= (every:family-certificate $sources)
   (case $sources
     (((LCons (Source 0 here (JudgmentSearch $a $b $offers $level (saturated $r $n))) LNil)
       (exhausted (saturated $r $n)))
      ($other (open)))))
(= (every:status (every:cursor $round (stage-paths $p $l $r $lib) $sources $pub $keys $settings)) (open))
; Finitely many arrows admit the existing separation: an invariant that no
; stage of the diagram can connect the endpoints. Its receipt is checked by
; gslt:check-transform-diagram-separation, independently of any round.
(= (every:status (every:cursor $round (diagram-paths $arrows $l $r $lib) $sources $pub $keys $settings))
   (if (gslt:finite-arrows $arrows)
       (case (gslt:separate-transform-diagram $arrows $l $r $lib (every:work $settings 1))
         (((separation $from $to) (exhausted (separation $from $to)))
          ($other (open))))
       (open)))
(= (every:status (every:cursor $round (stage-judgment $v $p $lib) $sources $pub $keys $settings)) (open))

;; ---------------------------------------------------------------------
;; Compare two published proofs after transport. Publication itself
;; keeps the probe and index, so a later comparison loses no evidence.
;; A different image here leaves agreement at a later stage open.

(= (every:origins $question)
   (case $question
     (((stage-paths $probes $left $right $lib) (Ok $probes (between $left $right) $lib))
      ((diagram-paths $arrows $left $right $lib)
       (Ok (gslt:diagram-probes $arrows $left $right $lib) (between $left $right) $lib))
      ((stage-judgment $visits $point $lib) (Ok $visits (judgment-at $point) $lib))
      ($bad (gslt:refused "expected a question with a stage listing" $bad)))))

; Check the listing, question, reading and proof at the original probe.
; The destination checks the image against its own endpoints.
(= (every:receive (AtCone $probes $question $cone $lib $work $pinned $profile) $receipt)
   (case $receipt
     (((found (probe-at $index $used) $original $probe $proof)
       (if (== $original $question)
           (case (gslt:listed-probe $probes $index $probe)
             (((Ok)
               (case (gslt:stage-replay-work $probe $used $work)
                 (((Ok $n $before)
                   (case (ind:replay $question $probe $proof $lib $before)
                     (((Ok $_)
                       (case (gslt:probe-stage $probe)
                         (((some $stage)
                           (ind:move $question $stage $proof $cone $lib $pinned $profile))
                          ($bad (gslt:refused "expected a named receiving stage" $probe)))))
                      ($bad $bad))))
                  ($bad $bad))))
              ($bad $bad)))
           (gslt:refused "the receipt belongs to a different question" $original)))
      ($bad (gslt:refused "expected a published stage proof" $bad)))))

; Images can contain earlier checked rows that the final inference
; no longer cites. Compare the rooted trees with the same observation
; as publication. A shared term table or lemma environment must travel
; with its references. Preserve those and all other formats literally.
(= (every:root $proof)
   (if (== (car-atom $proof) derivation)
       (case (gslt:receipt-fields derivation $proof)
         (((LCons $first $rest)
           (if (== (car-atom $first) terms) (whole $proof)
               (tree (every:derivation-key $proof))))
          ($other (whole $proof))))
       (whole $proof)))

(= (every:match-images $probe $p $other $q)
   (if (== $probe $other)
       (if (== $p $q) (meeting $probe $p)
           (if (== (every:root $p) (every:root $q))
               (meeting $probe (same-tree $p $q))
               (different-at $probe $p $q)))
       (gslt:refused "the proof images arrived at different probes" ($probe $other))))

(= (every:compare-at $at $first $second)
   (case (every:receive $at $first)
     (((found $_ $_ $probe $p)
       (case (every:receive $at $second)
         (((found $_ $_ $other $q)
           (every:match-images $probe $p $other $q))
          ($bad $bad))))
      ($bad $bad))))


; A batch is an ordered tuple of (QUESTION RECEIPT RECEIPT) triples.
; All pairs use one library and the same leg at each named origin.
(= (every:batch $pairs)
   (case (gslt:tuple-list $pairs)
     (((LCons ($q $a $b) $rest)
       (case (every:origins $q)
         (((Ok $_ $_ $lib) (every:collect $lib (gslt:tuple-list $pairs) LNil))
          ($bad $bad))))
      ($bad (gslt:refused "expected a pair of receipts with its question" $bad)))))

(= (every:collect $lib LNil $acc) (Batch $lib (gslt:reverse $acc)))
(= (every:collect $lib (LCons $item $rest) $acc)
   (case $item
     ((($q $a $b)
       (case (every:origins $q)
         (((Ok $probes $goal $root)
           (if (== $lib $root)
               (every:collect $lib $rest (LCons (Compare $probes $goal $a $b) $acc))
               (gslt:refused "comparisons must share one library" $root)))
          ($bad $bad))))
      ($bad (gslt:refused "expected a pair of receipts with its question" $bad)))))

(= (every:compare-all LNil $acc $cone $lib $work $pinned $profile)
   (meeting (gslt:list-to-tuple (gslt:reverse $acc))))
(= (every:compare-all (LCons (Compare $probes $goal $a $b) $rest) $acc $cone $lib $work $pinned $profile)
   (case (every:compare-at (AtCone $probes $goal $cone $lib $work $pinned $profile) $a $b)
     (((meeting $probe $proof)
       (every:compare-all $rest (LCons ($probe $proof) $acc) $cone $lib $work $pinned $profile))
      ($bad $bad))))

(= (every:at (Batch $lib $tasks) $diagram $work)
   (case (gslt:at-probe (receiving $diagram) $work)
     (((Ok $n $reading)
       (let $pinned (gslt:stage-allowance $n $reading)
         (case (ind:prepare $diagram $lib $pinned)
           (((Cocone $scope $tip $objects $edges $legs)
             (every:compare-all $tasks LNil (Cocone $scope $tip $objects $edges $legs)
               $lib $work $pinned (gslt:stage-profile $n $reading)))
            ($bad $bad)))))
      ($bad $bad))))

(= (every:meet-at $pairs $diagram $work)
   (case (every:batch $pairs)
     (((Batch $lib $tasks) (every:at (Batch $lib $tasks) $diagram $work))
      ($bad $bad))))

; Keep the caller's policy at the original probes even if their
; readings differ from the receiver's. One search serves the batch.
(= (gslt:try-probe (meet-in $tasks $shape $policy) $cone $lib $work)
   (let* (((Ok $n $_) (gslt:stage-work $work))
          ($instance (ind:attach $shape $cone))
          ($result (every:at (Batch $lib $tasks) $instance (gslt:stage-allowance $n $policy))))
     (case $result
       (((meeting $images) (Hit (common-proof $shape) $result))
        ($other $other)))))

(= (every:find-meeting $pairs $shape (rounds $first $last $unit))
   (case (every:batch $pairs)
     (((Batch $lib $tasks)
       (case (gslt:stage-plan $unit)
         (((Ok $n $policy)
           (case (ind:search-cones $shape (meet-in $tasks $shape $policy) $lib (rounds $first $last $unit))
             (((found $_ $_ $cone $result) (found $cone $result))
              ($other $other))))
          ($bad $bad))))
      ($bad $bad))))

; The reader supplies the pairs, the diagram and the work separately.
(: every:check-meeting (-> %Undefined% %Undefined% Atom %Undefined% %Undefined%))
(= (every:check-meeting $pairs $shape $witness $work)
   (case $witness
     (((found $cone (meeting $expected))
       (let $diagram (ind:attach $shape $cone)
         (case (every:meet-at $pairs $diagram $work)
           (((meeting $images)
             (if (== $images $expected) (Ok (meeting $images))
                 (gslt:refused "the proposed common proof changed" $cone)))
            ((different-at $where $_ $_) (gslt:refused "different proof images at this cone" $where))
            ($bad $bad)))))
      ($other (gslt:refused "expected a receiving cone and its proof images" $other)))))
