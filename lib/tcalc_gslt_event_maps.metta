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
      ($other (gslt:replay-failure event $claim "the event does not replay at its stage" $other)))))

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

(= (event:proof identity $row $program $profile) (Ok $row))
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
     (((Ok $image)
       (case (event:read $program $image $profile)
         (((Ok $graph) (Ok (Row $image $graph))) ($bad $bad))))
      ($bad $bad))))

(= (event:valid-action $action)
   (case $action
     ((identity (Ok)) ((Action $_ $_ $_) (Ok)) ((Route $_ $_ $_ $_) (Ok)) ($bad $bad))))
(= (event:check $action LNil $program $target LNil $profile) (event:valid-action $action))
(= (event:check $action (LCons $row $rows) $program $target (LCons $i $indices) $profile)
   (case (gslt:nth $target $i)
     (((some (Row $_ $expected))
       (case (event:proof $action $row $program $profile)
         (((Ok (Row $_ $image))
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

; An empty word fixes each position, even if several rows contain the
; same graph. A named arrow may specify a different action on those rows.
(= (event:route $tables $from $to $hops $indices $library $profile)
   (case $hops
     ((LNil
       (case (event:word $tables LNil $from LNil)
         (((Ok $to $indices) (Ok (Arrow $from $to $indices)))
          ((Ok $_ $_) (gslt:refused "the empty route must preserve proof positions" $from))
          ($bad $bad))))
      ($_ (case (ind:proof-route $from $hops $library)
            (((Ok $start $rest)
              (event:arrow $tables $from $to (Route $start $to $rest $library) $indices $profile))
             ($bad $bad)))))))

; A map supplies the route to a common receiving stage. Check its
; proposed positions there against the transported proofs themselves.
(= (event:images $tables $routes $tip LNil LNil $library $profile) (Ok LNil))
(= (event:images $tables $routes $tip (LCons $stage $rest) (LCons $leg $more) $library $profile)
   (case (ind:fields at $leg)
     (((Ok (LCons $stage $indices))
       (let (some (Leg $via $_)) (gslt:lookup-type $routes $stage)
         (case (event:route $tables $stage $tip (gslt:receipt-fields via $via) $indices $library $profile)
           (((Ok $_)
             (case (event:images $tables $routes $tip $rest $more $library $profile)
               (((Ok $tail) (Ok (LCons ($stage $indices) $tail))) ($bad $bad))))
            ($bad $bad)))))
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

(= (event:verify $how $shape $tables $as $library $profile)
   (case $shape
     (((Ok $scope $stages $listing $edges $tip $certificate)
       (case (event:receiver $how $shape $library $profile)
         (((Ok $kind $end $objects)
           (case (event:actions $tables $listing $as $library $profile LNil)
             (((Ok $actions) (event:cone $kind $tables $actions $scope $objects $edges $end $certificate))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (event:receiver cone $shape $library $profile)
   (case (ind:checked-shape $shape $library (gslt:route-profile $profile))
     (((Cocone $_ $tip $objects $_ $_) (Ok cone $tip $objects)) ($bad $bad))))

(= (event:receiver (Along $map $legs) $shape $library $profile)
   (case $shape
     (((Ok $_ $stages $_ $edges $_ $_)
       (case (ind:read $map $library (gslt:route-profile $profile))
         (((Cocone $_ $tip $objects $edges $via)
           (if (== $objects (gslt:receipt-fields stages $stages))
               (Ok (Images $via $legs $library $profile) $tip $objects)
               (gslt:refused "the source vertices changed while reading a map" $stages)))
          ((Cocone $_ $_ $_ $_ $_) (gslt:refused "the source generators changed while reading a map" $edges))
          ($bad $bad))))
      ($bad $bad))))

; At a representative, keep the chosen destination as well as the slot
; vector. Distinct representatives can reach different vertices of the
; receiving diagram. Only after applying the maps do we use its cone.
(= (event:local $map $tables LNil LNil $library $profile) (Ok LNil))
(= (event:local $map $tables (LCons $stage $rest) (LCons $row $more) $library $profile)
   (case (ind:fields at $row)
     (((Ok (LCons $stage $indices))
       (case (ind:representative $map $stage $library)
         (((Ok $hops)
           (case (ind:end $stage $hops $library)
             (((Ok $dest)
               (case (event:route $tables $stage $dest $hops $indices $library $profile)
                 (((Ok $arrow)
                   (case (event:local $map $tables $rest $more $library $profile)
                     (((Ok $tail) (Ok (LCons ($stage $arrow) $tail))) ($bad $bad))))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad (gslt:refused "expected the next image leg" $stage)))))

; All vectors were checked on the same tables. The middle object is
; the one selected by the first leg, even when its cone maps it on.
(= (event:chain LNil $next) (Ok LNil))
(= (event:chain (LCons ($x (Arrow $x $y $first)) $rest) $next)
   (case (gslt:lookup-type $next $y)
     (((some (Arrow $y $z $second))
       (case (event:chain $rest $next)
         (((Ok $tail)
           (Ok (LCons ($x (Arrow $x $z (event:compose $first $second))) $tail)))
          ($bad $bad))))
      (none (gslt:refused "missing proof positions at the intermediate stage" $y)))))

(= (event:continuations $tip LNil) LNil)
(= (event:continuations $tip (LCons ($stage $slots) $rest))
   (LCons ($stage (Arrow $stage $tip $slots)) (event:continuations $tip $rest)))

(= (event:units LNil) LNil)
(= (event:units (LCons ($stage $slots) $rest))
   (LCons ($stage (Arrow $stage $stage (gslt:range-from 0 (gslt:length $slots)))) (event:units $rest)))

(= (event:claims LNil) LNil)
(= (event:claims (LCons ($stage (Arrow $stage $_ $indices)) $rest))
   (LCons (cons-atom at (cons-atom $stage (gslt:list-to-tuple $indices))) (event:claims $rest)))

(= (event:finish $map $tables $as $local $target $tails $library $profile)
   (case (event:chain $local $tails)
     (((Ok $arrivals)
       (let $diagram (event:domain (ind:domain $map))
         (case (event:verify (Along $map (event:claims $arrivals)) (ind:shape $diagram)
                 $tables $as $library $profile)
           (((CheckedEvents $base $tip $legs $rows)
             (Selected $local $target $tails (CheckedEvents $base $tip $legs $rows)))
            ($bad $bad)))))
      ($bad $bad))))

(= (event:through $map $tables $as $legs $target $library $profile)
   (case (Pair (ind:fields legs $legs) (ind:fields actions $target))
     (((Pair (Ok $images) (Ok $next))
       (case (event:verify cone (ind:shape (ind:codomain $map)) $tables $next $library $profile)
         (((CheckedEvents $_ $tip $legsAtTip $_)
           (let $shape (ind:shape (event:domain (ind:domain $map)))
             (case (event:receiver (Along $map $images) $shape $library $profile)
               (((Ok $_ $tip $objects)
                 (if (== (gslt:length $objects) (gslt:length $images))
                     (case (event:local $map $tables $objects $images $library $profile)
                       (((Ok $chosen)
                         (event:finish $map $tables $as $chosen $next
                           (event:continuations $tip $legsAtTip) $library $profile))
                        ($bad $bad)))
                     (gslt:refused "each source vertex needs a leg of proof positions" $objects)))
                ($bad $bad)))))
          ($bad $bad))))
      ($bad (gslt:refused "expected representative legs and receiving actions" $bad)))))

; Verify each factor before composing. A later merger cannot justify
; an earlier broken square. The same intermediate actions serve both.
(= (event:selection $map $tables $as $plan $library $profile)
   (case (Pair $map $plan)
     (((Pair (then-map $f $g) (then-legs $left $right))
       (case (event:selection $f $tables $as $left $library $profile)
         (((Selected $first $middle $_ $_)
           (case (event:selection $g $tables $middle $right $library $profile)
             (((Selected $second $target $tails $_)
               (case (event:chain $first $second)
                 (((Ok $chosen) (event:finish $map $tables $as $chosen $target $tails $library $profile))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ((Pair (along $_ $_ $_) (through $legs $target))
       (event:through $map $tables $as $legs $target $library $profile))
      ((Pair (supported $_ $_ $_) (through $legs $target))
       (event:through $map $tables $as $legs $target $library $profile))
      ((Pair $_ identity)
       (case (event:verify cone (ind:shape $map) $tables $as $library $profile)
         (((CheckedEvents $base $tip $legs $rows)
           (Selected (event:units $legs) $as (event:continuations $tip $legs)
             (CheckedEvents $base $tip $legs $rows)))
          ($bad $bad))))
      ($bad (gslt:refused "the proof positions must follow the given map" $plan)))))

; Read both families against one source and the same receiving diagram.
; The two target action lists are indexed by generator, so their order
; is irrelevant. Leg vectors remain ordered by the source occurrences.
(= (event:compare $f $g $left $right $tables $as $library $profile)
   (case (event:selection $f $tables $as $left $library $profile)
     (((Selected $_ $u $_ (CheckedEvents $base $tip $xs $rows))
       (case (event:selection $g $tables $as $right $library $profile)
         (((Selected $_ $v $_ (CheckedEvents $base $tip $ys $_))
           (if (and (gslt:all-member $u $v) (gslt:all-member $v $u))
               (if (== $xs $ys) (CheckedEvents $base $tip $xs $rows)
                   (gslt:refused "the maps choose different proof positions at this stage" $tip))
               (gslt:refused "the receiving generator actions differ" $tip)))
          ((Selected $_ $_ $_ $_) (gslt:refused "the receiving stages differ" $tip))
          ($bad $bad))))
      ($bad $bad))))

(= (event:check-input $how $diagram $tables $as $library $profile)
   (case $how
     (((Compare $f $g $left $right)
       (event:compare $f $g $left $right $tables $as $library $profile))
      ((Plan $map $plan)
       (case (event:selection $map $tables $as $plan $library $profile)
         (((Selected $_ $_ $_ $checked) $checked) ($bad $bad))))
      ($other (event:verify $how (ind:shape $diagram) $tables $as $library $profile)))))

(= (event:read-input $how $diagram $tables $actions $library $work)
   (if (not (is-ground (quote ($tables $actions))))
       (gslt:refused "proof tables and positions must be ground" evidence)
       (case (Pair (ind:fields tables $tables) (ind:fields actions $actions))
         (((Pair (Ok $ts) (Ok $as))
           (case (gslt:stage-work $work)
             (((Ok $n $policy)
               (let $profile (gslt:stage-profile $n $policy)
                 (case (event:tables $ts $library $profile LNil)
                   (((Ok $data) (event:check-input $how $diagram $data $as $library $profile))
                    ($bad $bad)))))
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
           (if (== (ind:domain $map) $map)
               (case (event:read-input cone $map $tables $actions $library $work)
                 (((CheckedEvents $base $tip $actual $rows)
                   (if (== (gslt:list-to-tuple $images) (event:result $actual))
                       (CheckedEvents $base $tip $actual $rows)
                       (gslt:refused "the identity must follow the cone on proof positions" $legs)))
                  ($bad $bad)))
               (event:read-input (Along $map $images) (event:domain (ind:domain $map))
                 $tables $actions $library $work)))
          ($_ (event:read-input (Plan $map $legs) $map $tables $actions $library $work))))
       (gslt:refused "expected one representative and its proof positions" $map)))

; A finite positive observation keeps the actual cone. Meeting at
; equal typed endpoints is weaker than choosing the same proof.
(= (event:answer $read)
   (case $read
     (((CheckedEvents $base $tip $legs $_)
       (Ok (event-cone $base $tip (cons-atom legs (event:result $legs)))))
      ($bad $bad))))

(= (event:agreement $f $g $tables $actions $left $right $library $work)
   (if (and (is-ground (quote ($f $g $left $right)))
            (and (and (event:representative $f) (event:representative $g))
                 (and (== (ind:presentation (ind:domain $f)) (ind:presentation (ind:domain $g)))
                      (== (ind:codomain $f) (ind:codomain $g)))))
       (event:read-input (Compare $f $g $left $right) (ind:domain $f) $tables $actions $library $work)
       (gslt:refused "proof maps must use the same source and receiving cone" ($f $g))))

(= (gslt:compare-transform-event-maps $f $g $tables $actions $left $right $library $work)
   (event:answer (event:agreement $f $g $tables $actions $left $right $library $work)))

(= (event:read-probe $tests $probe $library $work)
   (case (Pair $tests $probe)
     (((Pair same-positions (compare-events $f $g $tables $actions $left $right))
       (event:agreement $f $g $tables $actions $left $right $library $work))
      ((Pair same-positions $_) (gslt:refused "expected a comparison of proof maps" $probe))
      ((Pair $_ (events $diagram $tables $actions)) (event:read-input cone $diagram $tables $actions $library $work))
      ((Pair $_ (events $map $tables $actions $legs)) (event:read-map $map $tables $actions $legs $library $work))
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
(= (gslt:probe-stage (compare-events $f $_ $_ $_ $_ $_)) (ind:tip $f))
(= (gslt:try-probe (event-tests $tests) $probe $library $work)
   (case (event:read-probe $tests $probe $library $work)
     (((CheckedEvents $base $tip $legs $rows)
       (if (if (== $tests same-positions) True (event:holds $legs $rows (gslt:receipt-fields together $tests)))
           (let (Ok $claim) (event:answer (CheckedEvents $base $tip $legs $rows))
             (Hit (event-tests $tests) $claim))
           none))
      ($bad $bad))))

(= (event:nonempty $questions)
   (if (== $questions same-positions) True
       (case (ind:fields together $questions)
         (((Ok (LCons $_ $_)) True) ($bad False)))))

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

; Each column pairs a pattern position (its index) with a subject
; position. Source columns carry one proof. A receiving column lists
; its nonempty fibre of source pairs. Two such columns may cite the
; same source pair, and a source pair may disappear.
(= (event:columns LNil) (Ok LNil))
(= (event:columns (LCons $slot $slots))
   (case (ind:fields slot $slot)
     (((Ok (LCons $j (LCons $first $rest)))
       (case (event:columns $slots)
         (((Ok $more) (Ok (LCons ($j (LCons $first $rest)) $more)))
          ($bad $bad))))
      ($_ (gslt:refused "a match needs nonempty slots" $slot)))))

(= (event:permutation $slots)
   (case (event:columns $slots)
     (((Ok $columns)
       (let $order (gslt:match-targets $columns)
         (if (and (ind:naturals $order) (gslt:permutation (gslt:range-from 0 (gslt:length $order)) $order))
             (Ok $columns)
             (gslt:refused "the match does not permute the subject" $order))))
      ($bad $bad))))

; Check even the entries that the first hop erases.
(= (event:read-match $program LNil $profile) (Ok LNil))
(= (event:read-match $program (LCons ($j $claims) $rest) $profile)
   (case $claims
     (((LCons $claim LNil)
       (case (event:read $program $claim $profile)
         (((Ok $graph)
           (case (event:read-match $program $rest $profile)
             (((Ok $tail) (Ok (LCons ($j (Row $claim $graph)) $tail))) ($bad $bad))))
          ($bad $bad))))
      ($_ (gslt:refused "a source slot needs exactly one proof" $j)))))

(= (event:at-pair $rows $pair)
   (case $pair
     ((($i $j)
       (if (and (gslt:stage-search-natural $i) (gslt:stage-search-natural $j))
           (case (gslt:nth $rows $i)
             (((some ($j $row)) (Ok $row))
              ($_ (gslt:refused "the source pair is absent" $pair))))
           (gslt:refused "expected two source positions" $pair)))
      ($_ (gslt:refused "expected two source positions" $pair)))))

; Compare the replayed graphs, including every child proof. Keep the
; submitted claim with its graph for replay at the next hop.
(= (event:fibre $action $program $rows LNil $profile (some $picked)) (Ok $picked))
(= (event:fibre $action $program $rows (LCons $pair $rest) $profile $chosen)
   (case (event:at-pair $rows $pair)
     (((Ok $row)
       (case (event:proof $action $row $program $profile)
         (((Ok (Row $claim $image))
           (case $chosen
             ((none (event:fibre $action $program $rows $rest $profile (some (Row $claim $image))))
              ((some (Row $_ $expected))
               (if (gslt:alpha-eq $image $expected)
                   (event:fibre $action $program $rows $rest $profile $chosen)
                   (gslt:refused "the selected proof images disagree at a shared slot" $pair))))))
          ($bad $bad))))
      ($bad $bad))))

(= (event:place $action $program $rows LNil $profile) (Ok LNil))
(= (event:place $action $program $rows (LCons ($j $pairs) $rest) $profile)
   (case (event:fibre $action $program $rows $pairs $profile none)
     (((Ok $row)
       (case (event:place $action $program $rows $rest $profile)
         (((Ok $tail) (Ok (LCons ($j $row) $tail))) ($bad $bad))))
      ($bad $bad))))

(= (event:write-match LNil) ())
(= (event:write-match (LCons ($j (Row $claim $_)) $rest))
   (cons-atom (slot $j $claim) (event:write-match $rest)))

; Probe declared operators on distinct formal arguments with their
; ordinary binder depths. Work on the syntax before taking a collection
; quotient. An internal binder contributes no argument of its own.
(= (event:origins $arity $depth $term)
   (case (gslt:binder-form $term)
     (((some (Binder $_ $_ $body)) (event:origins $arity (+ 1 $depth) $body))
      (none
       (if (== (get-metatype $term) Expression)
           (event:arguments $arity $depth (gslt:tuple-list $term))
           (case (gslt:evidence-index $term)
             ((none LNil)
              ((some $i)
               (if (< $i $depth) LNil
                   (LCons (- (- $arity 1) (- $i $depth)) LNil))))))))))

(= (event:arguments $arity $depth LNil) LNil)
(= (event:arguments $arity $depth (LCons $x $xs))
   (gslt:append (event:origins $arity $depth $x) (event:arguments $arity $depth $xs)))

(= (event:formal $name $n LNil) LNil)
(= (event:formal $name $n (LCons $head $tail))
   (let $rest (event:formal $name $n $tail)
     (case $head
       (((template $n $body)
         (if (== (car-atom $body) $name) (LCons $head $rest) $rest))
        ($_ $rest)))))

(= (event:trace $name $n $declared $syntax $profile)
   (case (gslt:dedup (event:formal $name $n $declared))
     (((LCons $op LNil)
       (case (ind:operator $syntax $op $profile)
         (((Ok (template $n $body))
           (let $uses (event:origins $n 0 $body)
             (if (ind:naturals $uses) (Ok $uses) (gslt:refused "escaped template parameter" $name))))
          ($bad $bad))))
      (LNil (gslt:refused "expected a declared operator at this arity" ($name $n)))
      ($_ (TransportPending operator-reading $name)))))

; Choose a receiving subject occurrence in the required fibre, then
; remove just that occurrence. Distinct equal copies retain their rank.
(= (event:number LNil $j) LNil)
(= (event:number (LCons $x $xs) $j) (LCons ($j $x) (event:number $xs (+ 1 $j))))

(= (event:assign $rows LNil $free $placed)
   (if (== $free LNil) (gslt:reverse $placed) (empty)))
(= (event:assign $rows (LCons $i $tail) $free $placed)
   (case (gslt:nth $rows $i)
     (((some ($j $_))
       (let* (($choices (gslt:list-to-tuple $free)) (($slot $origin) (superpose $choices)))
         (if (== $origin $j)
             (event:assign $rows $tail (gslt:remove-name ($slot $origin) $free)
               (LCons ($slot (LCons ($i $j) LNil)) $placed))
             (empty))))
      (none (empty)))))

(= (event:layout (Columns $columns) $source $syntax $rows $profile) (Ok $columns))
(= (event:layout (Infer $left $right) (Presented $_ $lang $_) $syntax $rows $profile)
   (let* (($declared (ind:generators (gslt:language-terms $lang)))
          ($n (gslt:length $rows)))
     (case (Pair (event:trace $left $n $declared $syntax $profile)
                 (event:trace $right $n $declared $syntax $profile))
       (((Pair (Ok $p) (Ok $q))
         (let $plans (collapse (event:assign $rows $p (event:number $q 0) LNil))
           (if (== $plans ())
               (gslt:refused "no permutation preserves the parameter origins" ($left $right))
               (let $plan (superpose $plans) (Ok $plan)))))
        ((Pair (Ok $_) $bad) $bad)
        ((Pair $bad $_) $bad)))))

(= (event:match-route (StageProgram $stage $_ $_) $rows LNil $lib $profile)
   (Ok (cons-atom at (cons-atom $stage (event:write-match $rows)))))
(= (event:match-route $from $rows (LCons $next $rest) $lib $profile)
   (case $next
     (((infer $hop $left $right) (event:match-hop $from $rows $hop (Infer $left $right) $rest $lib $profile))
      ($_ (case (ind:fields place $next)
           (((Ok (LCons $hop $slots))
             (case (event:permutation $slots)
               (((Ok $columns) (event:match-hop $from $rows $hop (Columns $columns) $rest $lib $profile))
                ($bad $bad))))
            ($_ (gslt:refused "expected a placement along a stage map" $next))))))))

; A hop can discard every row. It still owes the map of declarations
; and the image of the supplied relation environment.
(= (event:compile-hop (StageProgram $from $source $text) $to $map $lib $profile)
   (if (ind:identity-map $from $to $map)
       (Ok (gslt:interp-stage LNil LNil LNil LNil LNil) (StageProgram $to $source $text) identity)
       (gslt:checked-probe-action (StageProgram $from $source $text) $to $map $lib $profile)))

(= (event:match-hop (StageProgram $from $source $text) $rows $hop $how $rest $lib $profile)
   (case (gslt:route-arrow $from $hop $lib)
     (((Ok $to $map)
       (let $checks (gslt:route-profile $profile)
         (case (event:compile-hop (StageProgram $from $source $text) $to $map $lib $checks)
           (((Ok $syntax (StageProgram $at $actual $program) $action)
             (case (event:layout $how $source $syntax $rows $checks)
               (((Ok $columns)
                 (case (event:place $action $program $rows $columns $profile)
                   (((Ok $out) (event:match-route (StageProgram $at $actual $program) $out $rest $lib $profile))
                    ($bad $bad))))
                ($bad $bad))))
            ($bad $bad)))))
      ($bad $bad))))

(= (event:match-source $from $slots $hops $lib $profile)
   (case (gslt:compile-probe-stage $from $lib)
     (((Ok (StageProgram $at $source $program))
       (case (event:permutation $slots)
         (((Ok $columns)
           (case (event:read-match $program $columns $profile)
             (((Ok $rows) (event:match-route (StageProgram $at $source $program) $rows $hops $lib $profile)) ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (gslt:transport-transform-match $source $route $library $work)
   (if (is-ground (quote ($source $route)))
       (case (Pair (ind:fields at $source) (ind:fields via $route))
         (((Pair (Ok (LCons $from $slots)) (Ok $hops))
           (case (gslt:stage-work $work)
             (((Ok $n $policy) (event:match-source $from $slots $hops $library (gslt:stage-profile $n $policy)))
              ($bad $bad))))
          ($_ (gslt:refused "expected an initial match and a route of placements" $source))))
       (gslt:refused "a match and its placements must be ground" evidence)))
