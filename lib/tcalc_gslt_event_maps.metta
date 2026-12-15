; Finite proof tables on a filtered diagram. A table names occurrences,
; so equal events may occupy different positions. A generator specifies
; one receiving position per occurrence, in the order of the source.
; Check the ordinary diagram before testing this additional observation.
;
; (gslt:check-transform-event-cone DIAGRAM
;   (tables (at STAGE CLAIM ...) ...)
;   (actions (at GENERATOR INDEX ...) ...) LIBRARY WORK)
;
; Each CLAIM is a typed one-step receipt, possibly open under a scope.
; Each INDEX is zero-based. The answers retain the images of every
; position at the common stage. A fragment covers only its listed data.
;
; (gslt:check-transform-event-map MAP TABLES ACTIONS LEGS LIBRARY WORK)
; The tables include the common receiving vertex. ACTIONS describes
; the generators of the source. LEGS gives (at STAGE INDEX ...) for
; each source vertex in order, naming positions in the receiving table.
!(import! &self "tcalc_gslt_ind.metta")

(= (event:step $claim)
   (case $claim
     (((prove $sort $a ~> $b $proof) True)
      ((scope $sorts $body) (event:step $body))
      ($other (case (gslt:binder-form $claim)
                (((some (Binder $_ $_ $body)) (event:step $body)) (none False)))))))

; Use the replayed graph for comparison. Its root keeps its scope,
; endpoint sorts, actual rule, place, premises and shared citations.
; An attached judgment has its own citation table. Keep that table
; with the checked root so two proofs of one endpoint remain distinct.
(= (event:read $program $claim $profile)
   (case (gslt:attached $claim)
     (((some $receipt)
       (if (event:step $claim)
           (case (gslt:claim-check event $program $claim $profile "the event does not replay at its stage")
             (((Ok) (Ok (proof-graph (citations) $claim))) ($bad $bad)))
           (gslt:refused "a proof occurrence needs a single step" $claim)))
      (none (event:read-plain $program $claim $profile)))))

(= (event:read-plain $program $claim $profile)
   (case (gslt:run-stage-goal $program (read-proof $claim (citations)) $profile)
     ((((proof-reading (proof-graph $citations $root)) (proof checked (work $_)))
       (if (event:step $root) (Ok (proof-graph $citations $root))
           (gslt:refused "a proof occurrence needs a single step" $root)))
      (((proof unfinished (work $_))) (TransportPending event $claim))
      ($other (gslt:refused "the event does not replay at its stage" $claim)))))

(= (event:rows $program LNil $profile) (Ok LNil))
(= (event:rows $program (LCons $claim $rest) $profile)
   (case (event:read $program $claim $profile)
     (((Ok $graph)
       (case (event:rows $program $rest $profile)
         (((Ok $tail) (Ok (LCons (Row $claim $graph) $tail))) ($bad $bad))))
      ($bad $bad))))

(= (event:tables LNil $library $profile $seen) (Ok $seen))
(= (event:tables (LCons $table $rest) $library $profile $seen)
   (case (ind:fields at $table)
     (((Ok (LCons $stage $proofs))
       (case (gslt:lookup-type $seen $stage)
         ((none
           (case (gslt:compile-probe-stage $stage $library)
             (((Ok (StageProgram $stage $_ $program))
               (case (event:rows $program $proofs $profile)
                 (((Ok $rows) (event:tables $rest $library $profile (LCons ($stage (Table $program $rows)) $seen)))
                  ($bad $bad))))
              ($bad $bad))))
          ($duplicate (gslt:refused "repeated event table" $stage)))))
      ($bad (gslt:refused "expected a stage and its proofs" $table)))))

(= (event:proof identity (Row $_ $graph) $program $profile) (Ok $graph))
(= (event:proof (Action $map $before $after) (Row $claim $_) $program $profile)
   (case (ind:proof-image path $map $before $after $claim $profile)
     (((Transported $path) (event:target $program $path $profile))
      ($bad $bad))))

; A representative may cross several stages. It is the proof at the
; chosen receiving vertex that must be one step. Intermediate steps
; belong to the supplied path interpretation.
(= (event:proof (Route $start $tip $hops $library) (Row $claim $_) $program $profile)
   (case (ind:carry path $start $hops $claim $library $profile)
     (((Arrived $tip $path) (event:target $program $path $profile))
      ((Arrived $other $_) (gslt:refused "the event missed its destination" $other))
      ($bad $bad))))

(= (event:target $program $path $profile)
   (case (gslt:one-step-image $path)
     (((Ok $image) (event:read $program $image $profile)) ($bad $bad))))

(= (event:check $action LNil $program $target LNil $profile)
   (case $action
     ((identity (Ok)) ((Action $_ $_ $_) (Ok)) ((Route $_ $_ $_ $_) (Ok)) ($bad $bad))))
(= (event:check $action (LCons $row $rows) $program $target (LCons $i $indices) $profile)
   (case (gslt:nth $target $i)
     (((some (Row $_ $expected))
       (case (event:proof $action $row $program $profile)
         (((Ok $image)
           (if (gslt:alpha-eq $image $expected)
               (event:check $action $rows $program $target $indices $profile)
               (gslt:refused "the receiving position has a different proof" $i)))
          ($bad $bad))))
      (none (gslt:refused "no such receiving position" $i)))))

(= (event:action $from $to $map $library $profile)
   (if (ind:identity-map $from $to $map) identity
       (ind:hop-action $from $to $map $library $profile)))

(= (event:arrow $tables $from $to $action $indices $profile)
   (case (Pair (gslt:lookup-type $tables $from) (gslt:lookup-type $tables $to))
     (((Pair (some (Table $_ $rows)) (some (Table $program $target)))
       (if (and (ind:naturals $indices) (== (gslt:length $rows) (gslt:length $indices)))
           (case (event:check $action $rows $program $target $indices $profile)
             (((Ok) (Ok (Arrow $from $to $indices))) ($bad $bad)))
           (gslt:refused "expected one position per event" $from)))
      ($bad (gslt:refused "an event table is missing" ($from $to))))))

(= (event:generator $tables $from $hop $indices $library $profile)
   (case (gslt:route-arrow $from $hop $library)
     (((Ok $to $map)
       (event:arrow $tables $from $to (event:action $from $to $map $library $profile) $indices $profile))
      ($bad $bad))))

(= (event:actions $tables $listing LNil $library $profile $seen) (Ok $seen))
(= (event:actions $tables $listing (LCons $action $rest) $library $profile $seen)
   (case (ind:fields at $action)
     (((Ok (LCons $i $indices))
       (if (and (gslt:stage-search-natural $i) (== none (gslt:lookup-type $seen $i)))
           (case (ind:entries $listing (LCons $i LNil))
             (((Ok (LCons (arrow $from $hop) LNil))
               (case (event:generator $tables $from $hop $indices $library $profile)
                 (((Ok $f) (event:actions $tables $listing $rest $library $profile (LCons ($i $f) $seen)))
                  ($bad $bad))))
              ($bad $bad)))
           (gslt:refused "expected a distinct generator index" $i)))
      ($bad (gslt:refused "expected a generator and its action" $action)))))

; Every vector is total into the receiving table. Composition is
; lookup at each position, retaining duplicates and the original order.
(= (event:compose LNil $next) LNil)
(= (event:compose (LCons $i $slots) $next)
   (let (some $j) (gslt:nth $next $i)
     (LCons $j (event:compose $slots $next))))

(= (event:follow $actions $stage LNil $slots) (Ok $stage $slots))
(= (event:follow $actions $stage (LCons $index $word) $slots)
   (case (gslt:lookup-type $actions $index)
     (((some (Arrow $stage $next $images))
       (event:follow $actions $next $word (event:compose $slots $images)))
      ($bad (gslt:refused "missing or misplaced proof action" ($stage $index))))))

(= (event:word $tables $actions $stage $word)
   (case (gslt:lookup-type $tables $stage)
     (((some (Table $_ $rows))
       (event:follow $actions $stage $word (gslt:range-from 0 (gslt:length $rows))))
      (none (gslt:refused "missing source event table" $stage)))))

; Two selected legs must agree after each generating arrow. This
; includes arrows which identify two previously distinct occurrences.
(= (event:legs $tables $actions LNil LNil $tip) (Ok LNil))
(= (event:legs $tables $actions (LCons $stage $rest) (LCons $word $words) $tip)
   (case (event:word $tables $actions $stage (gslt:receipt-fields word $word))
     (((Ok $tip $slots)
       (case (event:legs $tables $actions $rest $words $tip)
         (((Ok $tail) (Ok (LCons ($stage $slots) $tail))) ($bad $bad))))
      ((Ok $other $_) (gslt:refused "the event route misses the common stage" $other))
      ($bad $bad))))

(= (event:squares $actions $legs LNil) (Ok))
(= (event:squares $actions $legs (LCons $i $rest))
   (case (gslt:lookup-type $actions $i)
     (((some (Arrow $a $b $slots))
       (case (Pair (gslt:lookup-type $legs $a) (gslt:lookup-type $legs $b))
         (((Pair (some $direct) (some $after))
           (if (== $direct (event:compose $slots $after))
               (event:squares $actions $legs $rest)
               (gslt:refused "a generator changes the receiving occurrence" $i)))
          ($bad (gslt:refused "the proof action needs both legs" $i)))))
      (none (gslt:refused "missing generator action" $i)))))

; A path equation holds at its declared codomain. A later merger
; cannot repair an earlier invalid law.
(= (event:laws $tables $actions LNil) (Ok))
(= (event:laws $tables $actions (LCons (parallel $a $b $left $right) $rest))
   (case (event:word $tables $actions $a (gslt:receipt-fields word $left))
     (((Ok $b $positions)
       (case (event:word $tables $actions $a (gslt:receipt-fields word $right))
         (((Ok $b $positions) (event:laws $tables $actions $rest))
          ((Ok $_ $_) (gslt:refused "a path equation changes a proof occurrence" ($left $right)))
          ($bad $bad))))
      ((Ok $other $_) (gslt:refused "the equation reaches a different stage" $other))
      ($bad $bad))))

; A listing supplies only those equations cited in the index proof.
(= (event:uses LNil) LNil)
(= (event:uses (LCons (use $i $_ $_) $rest)) (LCons $i (event:uses $rest)))
(= (event:used LNil) LNil)
(= (event:used (LCons $proof $rest))
   (gslt:append (event:uses (gslt:receipt-fields edits $proof)) (event:used $rest)))

(= (event:declared $supply LNil) (Ok LNil))
(= (event:declared $supply (LCons $i $rest))
   (case (collapse ($supply $i))
     ((((some (parallel $a $b $p $q)))
       (case (event:declared $supply $rest)
         (((Ok $tail) (Ok (LCons (parallel $a $b $p $q) $tail))) ($bad $bad))))
      ($bad (gslt:refused "expected a unique path equation" $i)))))

(= (event:presentation $scope $certificate)
   (case (Pair $scope $certificate)
     (((Pair (presented (fragment $indices) (listed $supply)) (proved $routes $proofs))
       (let $used (gslt:dedup (event:used (gslt:receipt-fields proofs $proofs)))
         (case (event:declared $supply $used)
           (((Ok $laws) (Ok (fragment $indices) $routes $laws)) ($bad $bad)))))
      ((Pair (presented $base $equations) (proved $routes $proofs))
       (Ok $base $routes (gslt:receipt-fields equations $equations)))
      ((Pair (presented $base $equations) (cone none (routes)))
       (case $equations
         (((listed $_) (Ok $base (routes) LNil))
          ($fixed (Ok $base (routes) (gslt:receipt-fields equations $fixed))))))
      ($plain (Ok $scope $certificate LNil)))))

(= (event:result LNil) ())
(= (event:result (LCons ($stage $slots) $rest))
   (cons-atom (cons-atom at (cons-atom $stage (gslt:list-to-tuple $slots)))
     (event:result $rest)))

; A map supplies the route to a common receiving stage. Check its
; proposed positions there against the transported proofs themselves.
(= (event:images $tables $routes $tip LNil LNil $library $profile) (Ok LNil))
(= (event:images $tables $routes $tip (LCons $stage $rest) (LCons $leg $more) $library $profile)
   (case (ind:fields at $leg)
     (((Ok (LCons $stage $indices))
       (case (ind:proof-leg $routes $stage $library)
         (((Ok $start $hops)
           (case (event:arrow $tables $stage $tip (Route $start $tip $hops $library) $indices $profile)
             (((Ok $_)
               (case (event:images $tables $routes $tip $rest $more $library $profile)
                 (((Ok $tail) (Ok (LCons ($stage $indices) $tail))) ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad (gslt:refused "expected the next image leg" $stage)))))

(= (event:arrivals cone $tables $actions $objects $tip $routes)
   (event:legs $tables $actions $objects (gslt:receipt-fields routes $routes) $tip))
(= (event:arrivals (Images $via $images $library $profile) $tables $actions $objects $tip $_)
   (if (== (gslt:length $images) (gslt:length $objects))
       (event:images $tables $via $tip $objects $images $library $profile)
       (gslt:refused "each source vertex needs a leg of proof positions" $objects)))

(= (event:cone $how $tables $actions $scope $objects $edges $tip $certificate)
   (case (event:presentation $scope $certificate)
     (((Ok $base $routes $laws)
       (case (event:laws $tables $actions $laws)
         (((Ok)
           (case (event:arrivals $how $tables $actions $objects $tip $routes)
             (((Ok $legs)
               (case (event:squares $actions $legs (index:indices $base $edges))
                 (((Ok)
                   (case (gslt:lookup-type $tables $tip)
                     (((some (Table $_ $rows)) (CheckedEvents $base $tip $legs $rows))
                      (none (gslt:refused "missing receiving table" $tip)))))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (event:verify $how $shape $ts $as $library $profile)
   (case $shape
     (((Ok $scope $stages $listing $edges $tip $certificate)
       (case (event:receiver $how $shape $library $profile)
         (((Ok $kind $end $objects)
           (case (event:tables $ts $library $profile LNil)
             (((Ok $tables)
               (case (event:actions $tables $listing $as $library $profile LNil)
                 (((Ok $actions) (event:cone $kind $tables $actions $scope $objects $edges $end $certificate))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (event:receiver cone $shape $library $profile)
   (case (ind:checked-shape $shape $library (gslt:route-profile $profile))
     (((Cocone $_ $tip $objects $_ $_) (Ok cone $tip $objects)) ($bad $bad))))

(= (event:receiver (Along $map $legs) (Ok $_ $stages $_ $edges $_ $_) $library $profile)
   (case (ind:read $map $library (gslt:route-profile $profile))
     (((Cocone $_ $tip $objects $edges $via)
       (if (== $objects (gslt:receipt-fields stages $stages))
           (Ok (Images $via $legs $library $profile) $tip $objects)
           (gslt:refused "the source vertices changed while reading a map" $stages)))
      ((Cocone $_ $_ $_ $_ $_) (gslt:refused "the source generators changed while reading a map" $edges))
      ($bad $bad))))

(= (event:read-input $how $diagram $tables $actions $library $work)
   (if (not (is-ground (quote ($tables $actions))))
       (gslt:refused "proof tables and positions must be ground" evidence)
       (case (Pair (ind:fields tables $tables) (ind:fields actions $actions))
         (((Pair (Ok $ts) (Ok $as))
           (case (gslt:stage-work $work)
             (((Ok $n $policy)
               (event:verify $how (ind:shape $diagram) $ts $as $library (gslt:stage-profile $n $policy)))
              ($bad $bad))))
          ($bad (gslt:refused "expected proof tables and generator actions" $bad))))))

(= (gslt:check-transform-event-cone $diagram $tables $actions $library $work)
   (event:answer (event:read-input cone $diagram $tables $actions $library $work)))

; An agreement on syntax names two different families of legs.
; An event check always concerns one selected representative.
(= (event:representative $map)
   (case $map
     (((along $_ $_ $_) True)
      ((supported $_ $_ $_) True)
      ((then-map $first $second) (and (event:representative $first) (event:representative $second)))
      ((diagram $_ $_ $_) True)
      ((fragment $_ $_ $_ $_) True)
      ($other False))))

(= (event:domain $source)
   (case $source
     (((diagram $s $a) (diagram $s $a (cone none (routes))))
      ((fragment $s $l $i) (fragment $s $l $i (cone none (routes))))
      ($other $source))))

(= (event:read-map $map $tables $actions $legs $library $work)
   (if (and (event:representative $map) (is-ground (quote $legs)))
       (case (ind:fields legs $legs)
         (((Ok $images)
           (event:read-input (Along $map $images) (event:domain (ind:domain $map))
             $tables $actions $library $work))
          ($bad $bad)))
       (gslt:refused "expected one representative and its proof positions" $map)))

; A finite positive observation keeps the actual cone. Meeting at
; equal typed endpoints is weaker than choosing the same proof.
(= (event:answer $read)
   (case $read
     (((CheckedEvents $base $tip $legs $_)
       (Ok (event-cone $base $tip (cons-atom legs (event:result $legs)))))
      ($bad $bad))))

(= (event:read-probe $probe $library $work)
   (case $probe
     (((events $diagram $tables $actions) (event:read-input cone $diagram $tables $actions $library $work))
      ((events $map $tables $actions $legs) (event:read-map $map $tables $actions $legs $library $work))
      ($bad (gslt:refused "expected an event presentation" $bad)))))

(= (gslt:check-transform-event-map $map $tables $actions $legs $library $work)
   (event:answer (event:read-map $map $tables $actions $legs $library $work)))

(= (event:point $side $proof)
   (case $proof
     (((scope $sorts $body) (scope $sorts (event:point $side $body)))
      ((prove $sort $a ~> $b $p)
       (let (Pair $in $out) (gslt:path-sorts $sort)
         (if (== $side source) (point $in $a) (point $out $b))))
      ($other
       (let (some (Binder $head $_ $body)) (gslt:binder-form $other)
         (cons-atom $head (cons-atom (event:point $side $body) ())))))))

(= (event:select $legs $rows $ref)
   (case $ref
     ((($part $vertex $i)
       (if (gslt:stage-search-natural $i)
           (case (gslt:lookup-type $legs $vertex)
             (((some $positions)
               (case (gslt:nth $positions $i)
                 (((some $j)
                   (case $part
                     ((at (some (position $j)))
                      ($side
                       (if (or (== $side source) (== $side target))
                           (let (some (Row $_ (proof-graph $_ $proof))) (gslt:nth $rows $j)
                             (some (event:point $side $proof)))
                           none)))))
                  (none none))))
              (none none)))
           none))
      ($bad none))))

(= (event:holds $legs $rows LNil) True)
(= (event:holds $legs $rows (LCons $test $rest))
   (case $test
     (((coincide $left $right)
       (case (Pair (event:select $legs $rows $left) (event:select $legs $rows $right))
         (((Pair (some $x) (some $y))
           (and (gslt:alpha-eq $x $y) (event:holds $legs $rows $rest)))
          ($bad False))))
      ($bad False))))

(= (gslt:probe-stage (events $diagram $_ $_)) (ind:tip $diagram))
(= (gslt:probe-stage (events $map $_ $_ $_)) (ind:tip $map))
(= (gslt:try-probe (event-tests $tests) $probe $library $work)
   (case (event:read-probe $probe $library $work)
     (((CheckedEvents $base $tip $legs $rows)
       (if (event:holds $legs $rows (gslt:receipt-fields together $tests))
           (let (Ok $claim) (event:answer (CheckedEvents $base $tip $legs $rows))
             (Hit (event-tests $tests) $claim))
           none))
      ($bad $bad))))

(= (event:nonempty $questions)
   (case (ind:fields together $questions)
     (((Ok (LCons $_ $_)) True) ($bad False))))

(= (gslt:search-transform-events $listing $questions $library $rounds)
   (if (and (is-ground (quote $questions)) (event:nonempty $questions))
       (gslt:stage-search $listing (event-tests $questions) $library $rounds)
       (gslt:refused "expected at least one ground event comparison" $questions)))

(: gslt:check-transform-events (-> %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-events $listing $questions $receipt $library $work)
   (case (quote $receipt)
     (((found (probe-at $i $used) (event-tests $tests) $probe $claim)
       (if (and (is-ground (quote ($questions $receipt)))
                (and (== $questions $tests) (event:nonempty $questions)))
           (case (gslt:listed-probe $listing $i $probe)
             (((Ok)
               (case (gslt:stage-replay-work $probe $used $work)
                 (((Ok $budget $_)
                   (let (Ok $_ $reading) (gslt:stage-work $used)
                     (case (gslt:try-probe (event-tests $tests) $probe $library
                             (gslt:stage-allowance $budget $reading))
                       (((Hit $_ $claim) (Ok $claim))
                        ((Hit $_ $other) (gslt:refused "the event positions changed" $other))
                        (none (gslt:refused "the supplied events do not coincide here" $i))
                        ($bad $bad)))))
                  ($bad $bad))))
              ($bad $bad)))
           (gslt:refused "the event comparisons differ" $questions)))
      ($bad (gslt:refused "expected a receipt for event comparisons" $bad)))))
