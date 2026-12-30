(= (ind:fields $tag $term)
   (if (and (== (get-metatype $term) Expression) (not (== $term ())))
       (let ($head $tail) (decons-atom $term)
         (if (gslt:same $tag $head) (Ok (ast:tuple->list $tail))
             (gslt:invalid "unexpected diagram field" ($tag $term))))
       (gslt:invalid "expected a diagram field" ($tag $term))))

; An abstraction slot denotes a body in a context. Probe it under
; its declared binders, applying the rigid parameter to every local
; variable in order. A bare parameter remains an ordinary rigid term.
(= (ind:formal $index $depth)
   (if (== $depth 0) (gslt:bound-index-atom $index)
       (let $body (gslt:prepend-field @apply
                     (gslt:prepend-field (gslt:bound-index-atom (+ $index $depth)) (gslt:rigid-arguments $depth)))
         (gslt:proof-lambdas $body $depth))))

(= (ind:arguments $depth LNil $n) ())
(= (ind:arguments $depth (LCons $p $ps) $n)
   (gslt:prepend-field (ind:formal (- $n 1) ($depth $p))
              (ind:arguments $depth $ps (- $n 1))))

; A bare collection has an arbitrary number of members. The collection
; sort identifies both the kind of carrier and the type of its elements.
(= (ind:generators LNil) LNil)
(= (ind:generators (LCons (grule $f $s $ps $a $r) $tail))
   (let* (($n (gslt:length $ps))
          ($op (case (gslt:bare-carrier (grule $f $s $ps $a $r))
                 ((none (template $n (gslt:prepend-field $f (ind:arguments gslt:slot-depth $ps $n))))
                  ((some ($kind $element))
                   (variadic $f (gslt:type-atom (tcoll $kind $element))))))))
     (LCons $op (ind:generators $tail))))

(= (ind:judgments (StageProgram $stage (Presented $q $lang $named) $pg))
   (gslt:judgment-names (gslt:probe-declarations $named)))
; A judgment can take a function, just as a constructor can. Inspect
; its action on the formal applied to all the locally bound arguments.
(= (ind:judgment-slots LNil) LNil)
(= (ind:judgment-slots (LCons (djudgment $j $types $inputs $obs) $rest))
   (let* (($ports (gslt:port-types $types)) ($n (gslt:length $ports)))
     (LCons (predicate $j $n (ind:arguments gslt:telescope-depth $ports $n))
            (ind:judgment-slots $rest))))

(= (ind:identity (StageProgram $stage (Presented $q $lang $named) $pg))
   (Symbols (gslt:language-types $lang) (ind:generators (gslt:language-terms $lang))
     (ind:judgment-slots (gslt:probe-declarations $named))))

(= (ind:move-judgments $map $before $named LNil $profile) (Ok LNil))
(= (ind:move-judgments $map $before $named (LCons (predicate $mode $n $args) $rest) $profile)
   (case (gslt:index-of $mode $before 0)
     (((some $i)
       (case (gslt:claim-image $map $i $mode (gslt:tuple-list $args) $named $n $profile)
         (((Ok $name $claim)
           (case (ind:move-judgments $map $before $named $rest $profile)
             (((Ok $more) (Ok (LCons (predicate $name $n (cdr-atom $claim)) $more)))
              ($bad $bad))))
          ($bad $bad))))
      (none (gslt:bad "an intermediate judgment has no declaration" $mode)))))

(= (ind:operator $map (template $arity $body) $profile)
   (let $open (gslt:stage-image $map $body LNil $arity False)
     (case (gslt:bad-in $open)
       ((none
         (case (gslt:normalize-equation-term $open $arity $profile)
           (((Ok $value) (Ok (template $arity $value))) ($bad $bad))))
        ((some $bad) $bad)))))

; A splice over a single formal stands for the entire collection.
; This compares the syntax actions uniformly at every cardinality.
(= (ind:collection-body $sort $body)
   (case $body
     ((($name (@rest ^0))
       (if (== (get-type $name) String) (Ok (variadic $name $sort))
           (Ok (packed $sort $body))))
      ($other (Ok (packed $sort $body))))))

(= (ind:operator $map (variadic $f $type) $profile)
   (let $sort (gslt:stage-sort $map $type)
     (case (gslt:bad-in $sort)
       ((none
         (case (gslt:stage-constructor $map $f)
           ((none (Ok (variadic $f $sort)))
            ((some (Ctor $g (members bare))) (Ok (variadic $g $sort)))
            ((some (Ctor $g (members (wrapped $domain))))
             (if (gslt:same $sort $domain) (Ok (packed $sort ($g ^0)))
                 (gslt:bad "the target collection differs from the mapped member sort" ($f $sort $domain))))
            ((some (MemberTemplate $kind $names $body $roles))
             (let $form (gslt:member-application $f $kind $names $body $roles (LCons (@rest ^0) LNil))
               (case (gslt:normalize-equation-term $form 1 $profile)
                 (((Ok $value) (ind:collection-body $sort $value))
                  ($bad $bad)))))
            ($other (TransportPending carrier-image $f)))))
        ((some $bad) $bad)))))

; Once wrapped, the rigid argument denotes the entire collection.
; Subsequent interpretations act on this one open term, uniformly at
; every width. Keep its domain so a change of carrier remains visible.
(= (ind:operator $map (packed $type $body) $profile)
   (case (ind:operator $map (template 1 $body) $profile)
     (((Ok (template 1 $image))
       (let $sort (gslt:stage-sort $map $type)
         (case (gslt:bad-in $sort)
           ((none (ind:collection-body $sort $image))
            ((some $bad) $bad)))))
      ($other $other))))

; Substitution into a derived operation can change the order and
; equality of members. Canonicalize in the receiving signature, with
; the same formal arguments open for the comparison at every stage.
(= (ind:order-image $carriers $op)
   (if (== $carriers LNil) $op
       (let $order (gslt:interp-stage LNil LNil LNil LNil $carriers)
         (case $op
           (((template $n $body)
             (template $n (gslt:stage-value $order $body (gslt:replicate $n lam LNil) $n)))
            ((packed $type $body)
             (packed $type (gslt:stage-value $order $body (LCons lam LNil) 1)))
            ((variadic $head $type) $op))))))

(= (ind:operators $carriers $map LNil $profile) (Ok LNil))
(= (ind:operators $carriers $map (LCons $op $ops) $profile)
   (case (ind:operator $map $op $profile)
     (((Ok $image)
       (let $value (ind:order-image $carriers $image)
         (case (gslt:bad-in $value)
           (((some $bad) $bad)
            (none (case (ind:operators $carriers $map $ops $profile)
                    (((Ok $tail) (Ok (LCons $value $tail))) ($bad $bad))))))))
      ($bad $bad))))

(= (ind:apply (Action $map $before $named $carriers) (Symbols $sorts $ops $heads) $profile)
   (case (ind:operators $carriers $map $ops $profile)
     (((Ok $images)
       (case (ind:move-judgments $map $before $named $heads $profile)
         (((Ok $names) (Ok (Symbols (gslt:stage-sorts $map $sorts) $images $names)))
          ($bad $bad))))
      ($bad $bad))))

(= (ind:route $program LNil $symbols $library $profile) (Ok $program $symbols))
(= (ind:route (StageProgram $at $source $program) (LCons $hop $rest) $symbols $library $profile)
   (case (gslt:route-arrow $at $hop $library)
     (((Ok $dest $written)
       (let $start (StageProgram $at $source $program)
         (case (gslt:checked-arrow $start $dest $written $library $profile)
           (((Ok $map (StageProgram $end (Presented $q $lang $named) $pg))
             (case (ind:apply (Action $map (ind:judgments $start) $named (gslt:stage-unordered (gslt:language-terms $lang))) $symbols $profile)
               (((Ok $next)
                 (ind:route (StageProgram $end (Presented $q $lang $named) $pg)
                   $rest $next $library $profile))
                ($bad $bad))))
            ($bad $bad)))))
      ($bad $bad))))

(= (ind:action $stage $route $library $profile)
   (case (ind:fields via $route)
     (((Ok $hops)
       (case (gslt:compile-probe-stage $stage $library)
         (((Ok $program) (ind:route $program $hops (ind:identity $program) $library $profile))
          ($bad $bad))))
      ($bad $bad))))

; A finite diagram gives all its generators. A fragment selects only the
; named generator indices of a listing. Its cone says nothing about unseen
; generators. The route words may go on to a later stage of that listing.
(= (ind:naturals LNil) True)
(= (ind:naturals (LCons $i $tail))
   (and (gslt:stage-search-natural $i) (ind:naturals $tail)))

(= (ind:entries $listing LNil) (Ok LNil))
(= (ind:entries $listing (LCons $i $rest))
   (case (collapse (gslt:arrow-at $listing $i))
     ((((some (arrow $start $hop)))
       (case (ind:entries $listing $rest)
         (((Ok $edges) (Ok (LCons (arrow $start $hop) $edges)))
          ($bad $bad))))
      ($other (gslt:invalid "a generator index must name exactly one arrow" $i)))))

(= (ind:word $listing $source $word $library)
   (case (ind:fields word $word)
     (((Ok $indices)
       (if (ind:naturals $indices)
           (case (gslt:listed-route $listing $source $indices LNil $library)
             ((none (gslt:invalid "the route word does not compose from this stage" ($source $word)))
              ((Ok $dest $route) (Ok $route))
              ($bad $bad)))
           (gslt:invalid "a route word needs natural generator indices" $word)))
      ($bad $bad))))

(= (ind:end $stage LNil $library) (Ok $stage))
(= (ind:end $stage (LCons $hop $tail) $library)
   (case (gslt:hop-target $stage $hop $library)
     (((Ok $next) (ind:end $next $tail $library)) ($bad $bad))))

; A cross-diagram leg may reach any represented receiving stage.
; Postcompose with that stage's cone map before comparing the two routes.
(= (ind:leg (Indexed $listing) $stage $word $library)
   (ind:word $listing $stage $word $library))
(= (ind:leg (Into $target) $stage $via $library)
   (case (ind:fields via $via)
     (((Ok $first)
       (case (ind:end $stage $first $library)
         (((Ok $dest)
           (case (gslt:lookup-type $target $dest)
             (((some (Leg $suffix $image))
               (Ok (gslt:tagged via (gslt:append $first (gslt:receipt-fields via $suffix)))))
              (none (gslt:invalid "a representative ends outside the receiving stages" $dest)))))
          ($bad $bad))))
      ($bad $bad))))

(= (ind:legs $kind $tip LNil LNil $library $profile) (Ok LNil))
(= (ind:legs $kind $tip (LCons $stage $more) (LCons $input $rest) $library $profile)
   (case (ind:leg $kind $stage $input $library)
     (((Ok $via)
       (case (ind:action $stage $via $library $profile)
         (((Ok (StageProgram $end $source $pg) $symbols)
           (if (gslt:same $tip $end)
               (case (ind:legs $kind $tip $more $rest $library $profile)
                 (((Ok $legs) (Ok (LCons ($stage (Leg $via $symbols)) $legs)))
                  ($bad $bad)))
               (gslt:invalid "a route misses the specified common stage" ($stage $end $tip))))
          ($bad $bad))))
      ($bad $bad))))

; Compare the action on the entire signature, including unused sorts,
; constructors and judgments. Identical checked paths need no new reading.
(= (ind:square $from $leg $route $tip $library $profile $where)
   (ind:square-for strict $from $leg $route $tip $library $profile $where))

(= (ind:square-for $use $from (Leg $direct $wanted) $route $tip $library $profile $where)
   (if (gslt:same $route $direct) (Ok)
     (case (ind:action $from $route $library $profile)
       (((Ok (StageProgram $end $_ $program) $got)
         (if (gslt:same $end $tip)
             (square:check $use $from $direct $route $program $wanted $got $library $profile $where)
             (gslt:invalid "the routes have different endpoints" $where)))
        ($bad $bad)))))

; Check all generators. Commuting with generators implies commuting with
; composites.
(= (ind:commutes $use $legs $tip LNil $library $profile) (Ok))
(= (ind:commutes $use $legs $tip (LCons $edge $rest) $library $profile)
   (case $edge
     (((arrow $from $hop)
       (case (gslt:hop-target $from $hop $library)
         (((Ok $to)
           (case (Pair (gslt:lookup-type $legs $from) (gslt:lookup-type $legs $to))
             (((Pair (some $direct) (some (Leg $tail $_)))
               (let $route (gslt:prepend-field via (gslt:prepend-field $hop (cdr-atom $tail)))
                 (case (ind:square-for $use $from $direct $route $tip $library $profile $edge)
                   (((Ok) (ind:commutes $use $legs $tip $rest $library $profile))
                    ($bad $bad)))))
              ($missing (gslt:invalid "a generating arrow needs both endpoint stages" $edge)))))
          ($bad $bad))))
      ($bad (gslt:invalid "expected a generating arrow" $edge)))))

(= (ind:verify $kind $scope $objects $edges $tip $routes $library $profile)
   (ind:verify-for strict $kind $scope $objects $edges $tip $routes $library $profile))

(= (ind:verify-for $use $kind $scope $objects $edges $tip $routes $library $profile)
   (if (and (== (gslt:length $objects) (gslt:length $routes))
            (gslt:same (gslt:dedup $objects) $objects))
       (case (ind:legs $kind $tip $objects $routes $library $profile)
         (((Ok $legs)
           (case (ind:commutes (square:purpose $use $edges) $legs $tip $edges $library $profile)
             (((Ok) (Cocone $scope $tip $objects $edges $legs)) ($bad $bad))))
          ($bad $bad)))
       (gslt:invalid "expected exactly one leg per distinct source stage" $objects)))

(= (ind:shape $input)
   (case $input
     (((diagram $stages (presented $arrows $equations) $cone)
       (index:shape $equations (diagram $stages $arrows $cone)))
      ((fragment $stages (presented $listing $equations) $sample $cone)
       (index:shape $equations (fragment $stages $listing $sample $cone)))
      ((diagram $stages $arrows (cone $tip $words))
       (case (ind:fields arrows $arrows)
         (((Ok $edges) (Ok finite $stages $arrows $edges $tip $words))
          ($bad $bad))))
      ((fragment $stages $listing $sample (cone $tip $words))
       (case (ind:fields indices $sample)
         (((Ok $indices)
           (if (ind:naturals $indices)
               (case (ind:entries $listing $indices)
                 (((Ok $edges) (Ok (fragment $sample) $stages $listing $edges $tip $words))
                  ($bad $bad)))
               (gslt:invalid "expected natural generator indices" $sample)))
          ($bad $bad))))
      ($other (gslt:invalid "expected a finite diagram or a named fragment" $other)))))

(= (ind:diagram $diagram $library $profile)
   (ind:checked-shape (ind:shape $diagram) $library $profile))

(= (ind:checked-shape $shape $library $profile)
   (ind:shape-for strict $shape $library $profile))

(= (ind:shape-for $use $shape $library $profile)
   (case $shape
     (((Ok (presented $scope $equations) $stages $listing $edges $tip $words)
       (index:verify $use $scope $equations $stages $listing $edges $tip $words $library $profile))
      ($plain (ind:plain-diagram $use $plain $library $profile)))))

(= (ind:plain-diagram $use $shape $library $profile)
   (case $shape
     (((Ok $scope $stages $listing $edges $tip $words)
       (case (Pair (ind:fields stages $stages) (ind:fields routes $words))
         (((Pair (Ok $objects) (Ok $routes))
           (if (and (not (== $objects LNil))
                    (or (not (== $scope finite)) (gslt:member $tip $objects)))
               (ind:verify-for $use (Indexed $listing) $scope $objects $edges $tip $routes $library $profile)
               (gslt:invalid "a finite diagram needs a common stage among its objects" $tip)))
          ((Pair (Ok $objects) $bad) $bad)
          ((Pair $bad $other) $bad))))
      ($bad $bad))))

; Composition verifies the first family at the intermediate diagram before
; following the second. A later identification must never hide a bad square.
(= (ind:domain $term)
   (case $term (((along $source $via $target) $source)
                ((supported $source $via $target) $source)
                ((agree-at $source $a $b $target) $source)
                ((then-map $first $second) (ind:domain $first))
                ($diagram $diagram))))
(= (ind:codomain $term)
   (case $term (((along $source $via $target) $target)
                ((supported $source $via $target) $target)
                ((agree-at $source $a $b $target) $target)
                ((then-map $first $second) (ind:codomain $second))
                ($diagram $diagram))))

; A cone witnesses agreement at one presentation. The next map can
; name a different common stage. Compose at the object chosen by
; each first leg, before its continuation.
(= (ind:presentation $shape)
   (case $shape
     (((diagram $s $a $cone) (diagram $s $a))
      ((fragment $s $a $indices $cone) (fragment $s $a $indices))
      ($bare $bare))))

(= (ind:chosen $source $via $stage)
   (let* (($diagram (ind:presentation $source))
          (($tag $fields) (decons-atom $diagram))
          ($objects (gslt:receipt-fields stages (car-atom $fields))))
     (case (gslt:index-of $stage $objects 0)
       (((some $i)
         (case (gslt:nth (gslt:receipt-fields legs $via) $i)
           (((some $leg) (Ok (gslt:receipt-fields via $leg)))
            (none (TransportPending representative $stage)))))
        (none (TransportPending representative $stage))))))

(= (ind:representative $term $stage $library)
   (case $term
     (((along $s $legs $t) (ind:chosen $s $legs $stage))
      ((supported $s $legs $t) (ind:chosen $s $legs $stage))
      ((agree-at $s $first $second $t) (ind:chosen $s $first $stage))
      ((then-map $first $second)
       (case (ind:representative $first $stage $library)
         (((Ok $hops)
           (case (ind:end $stage $hops $library)
             (((Ok $middle)
               (case (ind:representative $second $middle $library)
                 (((Ok $tail) (Ok (gslt:append $hops $tail)))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ($identity (Ok LNil)))))

(= (ind:routes $term LNil $library) (Ok LNil))
(= (ind:routes $term (LCons $stage $rest) $library)
   (case (ind:representative $term $stage $library)
     (((Ok $hops)
       (case (ind:routes $term $rest $library)
         (((Ok $more) (Ok (LCons (gslt:tagged via $hops) $more)))
          ($bad $bad))))
      ($bad $bad))))

; A representative can be given on a larger finite part of the same
; index. All the previous stages and all its requested squares must stay.
(= (ind:contains-all $ys LNil) True)
(= (ind:contains-all $ys (LCons $x $xs))
   (and (gslt:member $x $ys) (ind:contains-all $ys $xs)))

(= (ind:middle $left $right)
   (if (gslt:same $left $right) True
     (case (Pair $left $right)
       (((Pair (fragment $a $arrows $is) (fragment $b $arrows2 $js))
         (and (gslt:same $arrows $arrows2)
           (and (ind:contains-all (gslt:receipt-fields stages $b) (gslt:receipt-fields stages $a))
                (ind:contains-all (gslt:receipt-fields indices $js) (gslt:receipt-fields indices $is)))))
        ($_ False)))))

; Every represented point on a chosen word induces a square, even if
; the fragment listed no generator indices and omits the final tip.
; Accumulate the segment across unrepresented points. After comparing
; two legs, equality composes, so the next segment starts afresh.
(= (ind:segment $from $at $prefix LNil $next $tip $library $profile) (Ok))
(= (ind:segment $from $at $prefix (LCons $hop $rest) $next $tip $library $profile)
   (case (gslt:hop-target $at $hop $library)
     (((Ok $end)
       (let $path (LCons $hop $prefix)
         (case (gslt:lookup-type $next $end)
           ((none (ind:segment $from $end $path $rest $next $tip $library $profile))
            ((some (Leg $via $_))
             (case (gslt:lookup-type $next $from)
               (((some $direct)
                 (let $route (gslt:tagged via (gslt:reverse-onto $path (gslt:receipt-fields via $via)))
                   (case (ind:square $from $direct $route $tip $library $profile $from)
                     (((Ok) (ind:segment $end $end LNil $rest $next $tip $library $profile))
                      ($bad $bad)))))
                (none (TransportPending representative $from)))))))))
      ($bad $bad))))

(= (ind:middle-legs LNil $next $tip $library $profile) (Ok))
(= (ind:middle-legs (LCons ($from (Leg $via $_)) $rest) $next $tip $library $profile)
   (case (ind:segment $from $from LNil (gslt:receipt-fields via $via) $next $tip $library $profile)
     (((Ok) (ind:middle-legs $rest $next $tip $library $profile))
      ($bad $bad))))

; The two sides of a cospan can agree on each visible segment and
; still disagree at their omitted tip. Require one common extension.
; The selected route is also the route that carries old evidence.
(= (ind:middle-square $first $at $next $tip $library $profile)
   (case (ind:diagram (ind:codomain $first) $library $profile)
     (((Cocone $_ $at $_2 $_3 $legs)
       (case (ind:middle-legs $legs $next $tip $library $profile)
         (((Ok) (case (ind:proof-leg $next $at $library)
                  (((TransportPending representative $_4)
                    (ind:extend-witness (gslt:dedup (ind:continuations $next))
                      $at $legs $next $tip $library $profile))
                   ($given $given))))
          ($bad $bad))))
      ($bad $bad))))

(= (ind:composition $first $second $library $profile)
   (if (ind:middle (ind:presentation (ind:codomain $first)) (ind:presentation (ind:domain $second)))
       (case (ind:read $first $library $profile)
         (((Cocone $a $left $objects $edges $legs)
           (case (ind:read $second $library $profile)
             (((Cocone $b $right $receivers $links $next)
               (case (ind:middle-square $first $left $next $right $library $profile)
                 (((Ok $start $hops)
                   (case (ind:routes $first $objects $library)
                     (((Ok $routes)
                       (case (ind:verify (Into $next) (composite $a $b) $objects $edges $right
                               $routes $library $profile)
                         (((Cocone $scope $tip $xs $arrows $composite)
                           (Composition $start $hops (Cocone $scope $tip $xs $arrows $composite)))
                          ($bad $bad))))
                      ($bad $bad))))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad)))
       (gslt:invalid "the maps name different intermediate diagrams" (ind:codomain $first))))

(= (ind:then $first $second $library $profile)
   (case (ind:composition $first $second $library $profile)
     (((Composition $middle $next $image) $image)
      ($bad $bad))))

; A representative on a finite support needs the requested source
; arrows, even when their common source stage lies outside that support.
; Only the receiver supplies a common continuation.
(= (ind:support $shape)
   (case (ind:shape (ind:attach $shape (cone none (routes))))
     (((Ok $scope $stages $listing $edges $_ $_2)
       (case (ind:fields stages $stages)
         (((Ok $objects)
           (if (gslt:same (gslt:dedup $objects) $objects)
               (Support $scope $objects $listing $edges)
               (gslt:invalid "a support repeats a stage" $stages)))
          ($bad $bad))))
      ($bad $bad))))

(= (ind:family $scope $objects $edges $via $target $library $profile)
   (case (ind:diagram $target $library $profile)
     (((Cocone $other $tip $receivers $links $legs)
       (case (ind:fields legs $via)
         (((Ok $routes)
           (ind:verify (Into $legs) (family $scope $other)
             $objects $edges $tip $routes $library $profile))
          ($bad $bad))))
      ($bad $bad))))

; Compare two representatives only on the indicated support. Their
; destinations may differ. The receiving cone supplies one shared set
; of continuations, including for representatives landing at the same
; object. This checks equality of syntax actions after transport.
(= (ind:agreement $source $first $second $target $library $profile)
   (case (index:support $source $library $profile)
     (((Support $scope $objects $listing $edges)
       (case (ind:diagram $target $library $profile)
         (((Cocone $other $tip $receivers $links $legs)
           (case (Pair (ind:fields legs $first) (ind:fields legs $second))
             (((Pair (Ok $a) (Ok $b))
               (case (ind:verify (Into $legs) $scope $objects $edges $tip $a $library $profile)
                 (((Cocone $_ $_2 $_3 $_4 $left)
                   (case (ind:verify (Into $legs) $scope $objects $edges $tip $b $library $profile)
                     (((Cocone $_5 $_6 $_7 $_8 $right)
                       (if (gslt:alpha-eq (ind:images $left) (ind:images $right))
                           (Cocone (agrees-on $scope $other) $tip $objects $edges $left)
                           (gslt:invalid "the maps have different actions at the common stage" $tip)))
                      ($bad $bad))))
                  ($bad $bad))))
              ((Pair (Ok $_9) $bad) $bad)
              ((Pair $bad $_10) $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (ind:read $input $library $profile)
   (ind:read-for strict $input $library $profile))

(= (ind:read-for $use $input $library $profile)
   (case $input
     (((along $source $via $target)
       (case (ind:diagram $source $library $profile)
         (((Cocone $scope $s $objects $edges $points)
           (ind:family $scope $objects $edges $via $target $library $profile))
          ($bad $bad))))
      ((supported $source $via $target)
       (case (index:support $source $library $profile)
         (((Support $scope $objects $listing $edges)
           (ind:family (on-support $scope) $objects $edges $via $target $library $profile))
          ($bad $bad))))
      ((agree-at $source $first $second $target)
       (ind:agreement $source $first $second $target $library $profile))
      ((then-map $first $second) (ind:then $first $second $library $profile))
      ($single (ind:shape-for $use (ind:shape $single) $library $profile)))))

(= (ind:tip $map)
   (case (ind:codomain $map)
     (((fragment $_ $_2 $_3 (cone $tip $_4)) (some $tip))
      ((diagram $_5 $_6 (cone $tip $_7)) (some $tip))
      ($other none))))

(= (gslt:probe-stage (receiving $map)) (ind:tip $map))
(= (gslt:probe-stage (instance $i $depth $map)) (ind:tip $map))
(= (gslt:probe-stage (cone $tip $routes)) (some $tip))

(= (ind:prepare $input $library $work)
   (ind:prepare-for strict $input $library $work))

(= (ind:prepare-for $use $input $library $work)
   (if (gslt:closed-data $input)
       (ind:prepare-ground $use $input $library $work)
       (gslt:invalid "expected a ground diagram" $input)))

(= (ind:prepare-ground $use $input $library $work)
   (case (gslt:at-probe (receiving $input) $work)
     (((Ok $n $reading)
       (ind:read-for $use $input $library (gslt:route-profile (gslt:stage-profile $n $reading))))
      ($bad $bad))))

(: gslt:check-transform-cone (-> %Undefined% %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-cone $input $library $work)
   (case (ind:prepare (gslt:given-data $input) $library $work)
     (((Cocone (proved-index $scope) $tip $objects $edges $legs) (Ok (index-cone $scope $tip)))
      ((Cocone $scope $tip $objects $edges $legs) (Ok (syntax-action $scope $tip)))
      ($bad $bad))))

; Compare the images of every source signature at the receiver's common
; stage. Equality on a fragment applies just to the listed representatives.
(= (ind:images LNil) LNil)
(= (ind:images (LCons ($stage (Leg $via $action)) $rest))
   (LCons ($stage $action) (ind:images $rest)))

(= (gslt:compare-transform-maps $first $second $library $work)
   (if (and (gslt:same (ind:domain $first) (ind:domain $second))
            (gslt:same (ind:codomain $first) (ind:codomain $second)))
       (case (ind:prepare $first $library $work)
         (((Cocone $a $left $objects $edges $legs)
           (case (ind:prepare $second $library $work)
             (((Cocone $b $right $items $arrows $next)
               (if (and (gslt:same $left $right) (gslt:alpha-eq (ind:images $legs) (ind:images $next)))
                   (Ok (same-syntax-action $a $b $left))
                   (gslt:invalid "the maps have different actions at the common stage" $left)))
              ($bad $bad))))
          ($bad $bad)))
       (gslt:invalid "the maps must have the same endpoints" (ind:domain $first))))

; A cone supplies a single candidate common stage. The ordinary stage
; search and replay machinery still checks every hop and the final proof.
; A map into a larger theory can establish a new answer in that theory.
(= (ind:at-zero $sample $index) (if (== $index 0) (some $sample) none))

(= (ind:visit $stage $tip $legs)
   (case (gslt:lookup-type $legs $stage)
     (((some (Leg $route $f)) (Ok (visit $tip $route)))
      (none (gslt:invalid "the judgment stage has no representative" $stage)))))

(= (ind:probe $query $tip $legs)
   (case $query
     (((path (at $a $t $x) (at $b $u $y))
       (case (Pair (gslt:lookup-type $legs $a) (gslt:lookup-type $legs $b))
         (((Pair (some (Leg $first $f)) (some (Leg $second $g)))
           (Ok (probe $tip $first $second)))
          ($missing (gslt:invalid "a path endpoint has no representative" ($a $b))))))
      ((claim (at $stage $j)) (ind:visit $stage $tip $legs))
      ((entails $given $claim) (seq:probe $given $claim $tip $legs))
      ((region $stage) (ind:visit $stage $tip $legs))
      ($other (gslt:invalid "expected a path or a judgment at named stages" $other)))))

(= (ind:probes $diagram $query $library $work)
   (let $use (case $query (((path $x $y) (ForQuestion (between $x $y) 0)) ($_ strict)))
     (case (ind:prepare-for $use $diagram $library $work)
     (((Cocone $scope $tip $objects $edges $legs)
       (case (ind:probe $query $tip $legs)
         (((Ok $sample) (Ok (with-argument ind:at-zero $sample)))
          ($bad $bad))))
      ($bad $bad)))))

(= (gslt:search-transform-image $diagram $left $right $library (rounds $first $last $unit))
   (case (ind:probes $diagram (path $left $right) $library $unit)
     (((Ok $probes) (gslt:search-transform-stages $probes $left $right $library (rounds $first $last $unit)))
      ($bad $bad))))

(: gslt:check-transform-image
   (-> %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-image $diagram $left $right $claim $library $work)
   (case (ind:probes $diagram (path $left $right) $library $work)
     (((Ok $probes) (gslt:check-transform-stages $probes $left $right $claim $library $work))
      ($bad $bad))))

(= (gslt:derive-transform-image $diagram $point $library (rounds $first $last $unit))
   (case (ind:probes $diagram (claim $point) $library $unit)
     (((Ok $visits) (gslt:derive-transform-stages $visits $point $library (rounds $first $last $unit)))
      ($bad $bad))))

(: gslt:check-transform-image-derivation
   (-> %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-image-derivation $diagram $point $receipt $library $work)
   (case (ind:probes $diagram (claim $point) $library $work)
     (((Ok $visits) (gslt:check-transform-derivation $visits $point $receipt $library $work))
      ($bad $bad))))

; Carry a particular proof along the representative at its witness stage.
; A leg may interpret an inference by a derived proof or a step by a path.
; Supply the original provider environments on both sides of each hop.
(= (ind:program-pair $source $target $inputs $outputs)
   (case (Pair (gslt:relation-environment $source $inputs)
               (gslt:relation-environment $target $outputs))
     (((Pair (Ok $a) (Ok $b)) (Ok $a $b))
      ((Pair (Ok $_) $bad) $bad)
      ((Pair $bad $_2) $bad))))

(= (ind:proof-image $kind (CompiledRoute $map $source $target) $a $b $p $profile)
   (case (ind:program-pair $source $target $a $b)
     (((Ok $before $after)
       (gslt:transport-transform-proof (CompiledRoute $map $before $after) $p $profile))
      ($bad $bad))))

(= (ind:proof-image $kind
     (TheoryMapWitnesses (MapSource $syntax $source $rules $boundary $images) $target $observer $proofs)
     $a $b $p $profile)
   (case (ind:program-pair $source $target $a $b)
     (((Ok $before $after)
       (let $action (TheoryMapWitnesses (MapSource $syntax $before $rules $boundary $images)
                                       $after $observer $proofs)
         (case $kind
           ((path (gslt:transport-theory-path $action $p $profile))
            (equation (gslt:transport-theory-computation $action $p $profile))
            (claim (gslt:transport-theory-proof $action $p $profile))))))
      ($bad $bad))))

(= (ind:hop-action $here $there $written $library $profile)
   (ind:action tree $here $there $written $library $profile))
(= (ind:receipt-action $here $there $written $library $profile)
   (ind:action indexed $here $there $written $library $profile))

(= (ind:action $format $here $there $written $library $profile)
   (let* (((Ok $a $s $inputs) (gslt:stage-specification $here))
          ((Ok $b $t $outputs) (gslt:stage-specification $there))
          ($strength (gslt:probe-strength (gslt:receipt-fields relations $inputs)))
          ($mode (if (== $format indexed) (receipts $strength) $strength))
          ($map (gslt:probe-action ($a $s) ($b $t) $written $library (gslt:route-profile $profile) $mode)))
     (case $map
       (((CompiledRoute $_ $_2 $_3) (Action $map $inputs $outputs))
        ((TheoryMapWitnesses $_4 $_5 $_6 $_7) (Action $map $inputs $outputs))
        ($bad $bad)))))

; The receipt selects a reader, never an authority. Each receiver
; checks the sent proof at the positions of its own declarations.
(= (ind:proof-format $claim)
   (case $claim
     (((compatible $body) (ind:proof-format $body))
      ((prove $_ $_1 $_2 $_3 (recorded $_4)) tree)
      ((derivation (conclusion $_5) (by $_6)) tree)
      ($other indexed))))
(= (ind:carry-hop $kind $here $there $written $proof $library $profile)
   (if (ind:identity-map $here $there $written) (Transported $proof)
       (case (ind:action (ind:proof-format $proof) $here $there $written $library $profile)
         (((Action $map $inputs $outputs)
           (ind:proof-image $kind $map $inputs $outputs $proof $profile))
          ($bad $bad)))))

(= (ind:carry $kind $here LNil $proof $library $profile) (Arrived $here $proof))
(= (ind:carry $kind $here (LCons $hop $tail) $proof $library $profile)
   (case (gslt:route-arrow $here $hop $library)
     (((Ok $there $written)
       (case (ind:carry-hop $kind $here $there $written $proof $library $profile)
         (((Transported $image) (ind:carry $kind $there $tail $image $library $profile))
          ($bad $bad))))
      ($bad $bad))))

; A representative includes its original route for index and provider
; checks. When acting on proofs, the empty interpretation of exactly
; the same presentation carries the proof itself. Searching for another
; derivation of the endpoints could replace a selected occurrence.
; Reindexing may change the vertex even when all declarations agree.
(= (ind:identity-map $stage $next $map)
   (and (gslt:same $map (interpret (sorts) (operators) (judgments)))
        (gslt:same (gslt:stage-specification $stage) (gslt:stage-specification $next))))

(= (ind:proof-route $stage LNil $library) (Ok $stage LNil))
(= (ind:proof-route $stage (LCons $hop $tail) $library)
   (case (gslt:route-arrow $stage $hop $library)
     (((Ok $next $map)
       (case (ind:proof-route $next $tail $library)
         (((Ok $at $rest)
           ; A change of index still changes the vertex named by a
           ; modal receipt. Erase only a genuine stationary hop.
           (if (and (gslt:same $stage $next) (ind:identity-map $stage $next $map))
               (Ok $at $rest)
               (Ok $stage (LCons (to $at $map) $rest))))
          ($bad $bad))))
      ($bad $bad))))

(= (ind:proof-leg $legs $stage $library)
   (case (gslt:lookup-type $legs $stage)
     (((some (Leg $via $symbols)) (ind:proof-route $stage (gslt:receipt-fields via $via) $library))
      (none (TransportPending representative $stage)))))

; Check the goal at the actual endpoints on both sides, independently of
; the route taken by the proof. A fragment may lack a representative for
; the stage of a witness even when it contains both endpoints.
(= (ind:goal (between $a $b)) (path $a $b))
(= (ind:goal (judgment-at $point)) (claim $point))
(= (ind:replay (between $a $b) $probe $proof $library $profile)
   (gslt:check-at-probe $a $b $probe $proof $library $profile))
(= (ind:replay (judgment-at $point) $visit $proof $library $profile)
   (gslt:check-visited-judgment $point $visit $proof $library $profile))

(= (ind:move $question $source $proof (Cocone $scope $tip $objects $edges $legs) $library $work $profile)
   (let $goal (ind:goal $question)
     (case (ind:proof-leg $legs $source $library)
       (((Ok $start $hops)
         (case (ind:carry (car-atom $goal) $start $hops $proof $library $profile)
           (((Arrived $at $result)
             (if (gslt:same $at $tip)
                 (case (ind:probe $goal $tip $legs)
                   (((Ok $probe)
                     (case (ind:replay $question $probe $result $library $profile)
                       (((Ok $confirmed) (found (probe-at 0 $work) $question $probe $result))
                        ($bad $bad))))
                    ($bad $bad)))
                 (gslt:invalid "the proof missed the receiving stage" $at)))
            ($bad $bad))))
        ($bad $bad)))))

(= (ind:send $map $question $stage $probe $proof $library $work $profile)
   (case (ind:replay $question $probe $proof $library $profile)
     (((Ok $checked)
       (case (gslt:at-probe (receiving $map) $work)
         (((Ok $budget $mode)
           (let* (($pinned (gslt:stage-allowance $budget $mode))
                  ($destination (gslt:stage-profile $budget $mode)))
             (case (ind:read-for (ForQuestion $question 0) $map $library (gslt:route-profile $destination))
               (((Cocone $scope $tip $objects $edges $legs)
                 (ind:move $question $stage $proof (Cocone $scope $tip $objects $edges $legs)
                   $library $pinned $destination))
                ($bad $bad)))))
          ($bad $bad))))
      ($bad $bad))))

(: ind:local (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (ind:local $map $question $stage $probe $proof $library $work)
   (case (gslt:at-probe $probe $work)
     (((Ok $budget $mode)
       (ind:send $map $question $stage $probe (gslt:given-data $proof) $library $work (gslt:stage-profile $budget $mode)))
      ($bad $bad))))

; Source and destination can choose different internal readings.
; Only the concrete receiving reading goes in the new answer.
(: gslt:transport-transform-at (-> %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:transport-transform-at $map $question $proof $library $work)
   (case $question
     (((between (at $a $s $x) (at $b $t $y))
       (if (gslt:same $a $b)
           (ind:local $map $question $a (probe $a (via) (via)) $proof $library $work)
           (gslt:invalid "a local path needs a single source stage" ($a $b))))
      ((judgment-at (at $a $j))
       (ind:local $map $question $a (visit $a (via)) $proof $library $work))
      ($bad (gslt:invalid "expected a local judgment or path" $bad)))))

; A source answer may already involve several different origin objects.
; Its recorded probe must be the one selected by the source diagram.
(: gslt:transport-transform-image (-> %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:transport-transform-image $map $receipt $library $work)
   (case (gslt:given-data $receipt)
     (((found (probe-at 0 $used) $question $probe $proof)
       (case $question
         (((between $x $y) (ind:from-image $map $question $used $probe $proof $library $work))
          ((judgment-at $j) (ind:from-image $map $question $used $probe $proof $library $work))
          ($bad (gslt:invalid "expected a judgment or path" $bad)))))
      ($other (gslt:invalid "expected an answer of the source diagram" $other)))))

(= (ind:from-image $map $question $used $probe $proof $library $work)
   (case (ind:prepare (ind:domain $map) $library $work)
     (((Cocone $scope $source $objects $edges $legs)
       (case (ind:probe (ind:goal $question) $source $legs)
         (((Ok $expected)
           (if (gslt:same $expected $probe)
               (case (gslt:stage-replay-work $probe $used $work)
                 (((Ok $n $profile) (ind:send $map $question $source $probe $proof $library $work $profile))
                  ($bad $bad)))
               (gslt:invalid "the proof was found at a different source probe" $probe)))
          ($bad $bad))))
      ($bad $bad))))

; (representatives SOURCE SUPPLY TARGET) describes an effective family.
; SOURCE is a finite shape or a fragment, without a cone. SUPPLY takes
; an object and a rank and offers zero or more (some (via ...)) values.
; Different objects can require different ranks. TARGET names its
; generators and any additional squares to check. A receiving fragment
; includes the stages at which the selected representatives arrive.
(= (ind:representative-at $supply $stage $index)
   (case $supply
     (((with-argument $generator $data) ($generator $data $stage $index))
      ($function ($function $stage $index)))))
(= (ind:receive (diagram $stages $arrows) $objects $destinations)
   (if (gslt:same $objects (gslt:dedup (gslt:append $objects $destinations)))
       (Ok $objects (diagram $stages $arrows))
       (gslt:invalid "a representative ends outside the receiving stages" $destinations)))
(= (ind:receive (fragment $stages $listing $indices) $objects $destinations)
   (let $all (gslt:dedup (gslt:append $objects $destinations))
     (Ok $all (fragment (gslt:tagged stages $all) $listing $indices))))

; Bounded-sum shell enumeration: at rank s, emit all tuples
; (k_0, ..., k_{m-1}, joins) with k_0 + ... + k_{m-1} + joins = s.
(= (ind:draw-one $supply $stage $index $library)
   (case (ind:representative-at $supply $stage $index)
     ((none (empty))
      ((gslt:bad $why $where) (gslt:bad $why $where))
      ((some $via)
       (case (ind:fields via $via)
         (((Ok $hops)
           (case (ind:end $stage $hops $library)
             (((Ok $dest) (Picked $via $dest))
              ($bad $bad))))
          ($bad $bad))))
      ($bad (gslt:invalid "expected a stage representative" ($stage $index $bad))))))

(= (ind:draw $supply LNil $budget $library)
   (if (== $budget 0) (Selected LNil LNil) (empty)))
(= (ind:draw $supply (LCons $stage LNil) $budget $library)
   (case (ind:draw-one $supply $stage $budget $library)
     (((Picked $via $dest) (Selected (LCons $via LNil) (LCons $dest LNil)))
      ($bad $bad))))
(= (ind:draw $supply (LCons $stage (LCons $next $rest)) $budget $library)
   (let* (($choices (gslt:list-to-tuple (gslt:range-from 0 (+ $budget 1))))
          ($index (superpose $choices)))
     (case (ind:draw-one $supply $stage $index $library)
       (((Picked $via $dest)
         (case (ind:draw $supply (LCons $next $rest) (- $budget $index) $library)
           (((Selected $routes $objects) (Selected (LCons $via $routes) (LCons $dest $objects)))
            ($bad $bad))))
        ($bad $bad)))))

(= (ind:assemble-one $source $origins $supply $target $stages $scope $arrows $edges $library $images $joins)
   (case (ind:draw $supply $origins $images $library)
     (((Selected $routes $destinations)
       (case (ind:receive $target $stages $destinations)
         (((Ok $objects $shape)
           (case (ind:alternatives (Choices $scope $objects $arrows $edges $library) $joins)
             (((some $cone)
               (some (supported $source (gslt:tagged legs $routes)
                 (ind:attach $shape $cone))))
              (none (empty))
              ($other $other))))
          ($bad $bad))))
      ($bad $bad))))

(= (ind:assemble (ChoicesAt $source $origins $supply $target $stages $scope $arrows $edges $library) $rank)
   (let* (($join-choices (gslt:list-to-tuple (gslt:range-from 0 (+ $rank 1))))
          ($hits (gslt:list-to-tuple
                   (gslt:dedup
                     (gslt:tuple-list
                       (collapse
                         (let $joins (superpose $join-choices)
                           (ind:assemble-one $source $origins $supply $target $stages $scope $arrows $edges $library
                             (- $rank $joins) $joins))))))))
     (if (== $hits ()) none (superpose $hits))))

; Check fixed data before starting the search. An unreadable stage is
; an error in the shape, independent of how far the enumeration has run.
(= (ind:load LNil $library) (Ok))
(= (ind:load (LCons $stage $more) $library)
   (case (gslt:compile-probe-stage $stage $library)
     (((Ok $program) (ind:load $more $library))
      ($bad $bad))))

(= (ind:edges $objects LNil $library) (Ok))
(= (ind:edges $objects (LCons $edge $rest) $library)
   (case $edge
     (((arrow $here $hop)
       (case (gslt:route-arrow $here $hop $library)
         (((Ok $there $written)
           (if (and (gslt:member $here $objects) (gslt:member $there $objects))
               (ind:edges $objects $rest $library)
               (gslt:invalid "a generating arrow needs both endpoint stages" $edge)))
          ($bad $bad))))
      ($bad (gslt:invalid "expected a generating arrow" $edge)))))

; Postcomposition preserves the original enumeration, including all
; alternatives at one index. It does not search for a new representative.
(= (ind:postcompose (After $producer $next) $rank)
   (case (gslt:stage-probes-at $producer $rank)
     (((some $map) (some (then-map $map $next)))
      ((gslt:bad $why $where) (gslt:bad $why $where))
      ($absent none))))

(= (ind:plan $listing $library)
   (if (gslt:closed-data $listing)
       (ind:plan-ground $listing $library)
       (gslt:invalid "expected a ground listing of maps" $listing)))

(= (ind:plan-ground $listing $library)
   (case $listing
     (((fixed $map) (Ok (with-argument ind:at-zero $map)))
      ((some-stage $input) (ind:plan $input $library))
      ((refinements $shape)
       (case (ind:cone-plan $shape $library)
         (((Ok $choices) (Ok (with-argument ind:refinement (AtShape $shape $choices))))
          ($bad $bad))))
      ((postcompose $prior $next)
       (case (ind:plan $prior $library)
         (((Ok $producer) (Ok (with-argument ind:postcompose (After $producer $next))))
          ($bad $bad))))
      ((representatives $source $supply $target)
       (case (Pair (ind:support $source) (ind:support $target))
         (((Pair (Support $a LNil $_ $_2) $other)
           (gslt:invalid "a representative search needs a source stage" $source))
          ((Pair (Support $a $origins $_3 $edges) (Support $b $objects $arrows $receiving))
           (case (ind:load (gslt:dedup (gslt:append $origins $objects)) $library)
             (((Ok)
               (case (ind:edges $origins $edges $library)
                 (((Ok) (Ok (with-argument ind:assemble
                         (ChoicesAt $source $origins $supply $target $objects $b $arrows $receiving $library))))
                  ($bad $bad))))
              ($bad $bad))))
          ((Pair (Support $_4 $_5 $_6 $_7) $bad) $bad)
          ((Pair $bad $_8) $bad))))
      ($given (Ok $given)))))

; Inspect one proposed family without losing individual failures.
; A failed square at this rank excludes only this candidate.
(= (gslt:inspect-transform-family $listing $rank $library $work)
   (if (gslt:stage-search-natural $rank)
       (case (ind:plan $listing $library)
         (((Ok $producer)
           (case (gslt:stage-probes-at $producer $rank)
             (((some $map)
               (case (gslt:check-transform-cone $map $library $work)
                 (((Ok $action) (candidate $map $action))
                  ($bad $bad))))
              ($other $other))))
          ($bad $bad)))
       (gslt:invalid "expected a natural family index" $rank)))

; Effective systems can present a different finite piece at each index.
; Dovetail the index, the supply of arguments, and the work per attempt.
; An answer records the exact piece used. Lack of a result in this finite
; interval has no negative meaning for the unbounded family.
(= (ind:sample $listing $rank)
   (let (Pair $i $depth) (gslt:route-pair-at $rank 0)
     (case (gslt:stage-probes-at $listing $i)
       (((some $map) (some (instance $i $depth $map)))
        ((gslt:bad $why $where) (gslt:bad $why $where))
        ($other none)))))

(= (ind:ask (between $a $b) $depth) (between $a $b))
(= (ind:ask (judgment-at $point) $depth) (derive-at $point none $depth))

; A tuple of goals uses one representative per origin and one
; receiving stage. The depth supply is independent for each goal.
(= (ind:solve-one $question $depth $tip $legs $library $work)
   (case (ind:probe (ind:goal $question) $tip $legs)
     (((Ok $probe)
       (case (family:solve $question $depth $probe $library $work)
         (((Hit $asked $proof) (Ok (at-probe $probe $proof)))
          ($bad $bad))))
      ($bad $bad))))

(= (ind:solve-many LNil $rank $tip $legs $library $work) (Ok LNil))
(= (ind:solve-many (LCons $q $tail) $rank $tip $legs $library $work)
   (let (Pair $first $more) (ind:rank-pair $tail $rank)
     (case (ind:solve-one $q $first $tip $legs $library $work)
       (((Ok $answer)
         (case (ind:solve-many $tail $more $tip $legs $library $work)
           (((Ok $rest) (Ok (LCons $answer $rest)))
            ($bad $bad))))
        ($bad $bad)))))

(= (ind:single $request)
   (case $request
     (((between (at $a $s $x) (at $b $t $y)) True)
      ((judgment-at (at $a $j)) True)
      ((sequent-at $given $claim) (seq:question $given $claim))
      ((modal-question $frames (at $_ $_2 $_3) $sign $formula)
       (and (view:frames $frames) (and (or (== $sign yes) (== $sign no)) (modal:closed-formula $formula))))
      ((observe $frames $mode (at $a $t $x) (at $b $u $y)) (and (view:frames $frames) (view:mode $mode)))
      ((cover $frames $reading $stage $points) (and (view:frames $frames) (gslt:stage-reading $reading)))
      ($other False))))

(= (ind:valid-goals LNil) True)
(= (ind:valid-goals (LCons $q $rest)) (and (ind:single $q) (ind:valid-goals $rest)))

(= (ind:questions $request)
   (if (ind:single $request) (Ok single)
       (case (ind:fields together $request)
         (((Ok (LCons $q $rest))
           (if (ind:valid-goals (LCons $q $rest)) (Ok (LCons $q $rest))
               (gslt:invalid "expected a path or judgment, sequent, observation, modal question or closed region at each position" $request)))
          ($bad (gslt:invalid "expected a path, judgment, sequent, observation, modal question, closed region or nonempty family of goals" $request))))))

(= (ind:is-local $listing)
   (case $listing
     (((fixed $_) True)
      ((some-stage $_2) True)
      ((postcompose $prior $_3) (ind:is-local $prior))
      ($_4 False))))

(= (ind:single-needs $request)
   (case $request
     (((modal-question $_ $_2 $_3 $_4) (Needs modal False False))
      ((observe $_5 step $_6 $_7) (Needs True False False))
      ((observe $_8 behavior $_9 $_10) (Needs False True False))
      ((cover $_11 $_12 $_13 $_14) (Needs False False True))
      ($_15 (Needs False False False)))))

(= (ind:merge-needs (Needs $s1 $b1 $c1) (Needs $s2 $b2 $c2))
   (Needs (if (or (== $s1 True) (== $s2 True)) True
              (if (or (== $s1 modal) (== $s2 modal)) modal False))
          (or $b1 $b2) (or $c1 $c2)))

(= (ind:list-needs LNil) (Needs False False False))
(= (ind:list-needs (LCons $q $rest))
   (ind:merge-needs (ind:single-needs $q) (ind:list-needs $rest)))

; Only the points of the question determine support. A constructor in a
; quoted term that happens to look like a stage cannot add an origin.
(= (ind:caller-sites LNil $more) $more)
(= (ind:caller-sites (LCons $point $rest) $more)
   (let (Ok $stage $_ $_2 $_3) (seq:point $point)
     (LCons $stage (ind:caller-sites $rest $more))))

(= (ind:sites LNil) LNil)
(= (ind:sites (LCons $q $qs))
   (let $tail (ind:sites $qs)
     (case (ind:goal $q)
       (((path (at $a $_ $_2) (at $b $_3 $_4)) (LCons $a (LCons $b $tail)))
        ((claim (at $a $_5)) (LCons $a $tail))
        ((region $a) (LCons $a $tail))
        ((entails $given $claim)
         (ind:caller-sites (LCons $claim (gslt:receipt-fields assumptions $given)) $tail))))))

(= (ind:listing-for $listing $qs)
   (case $listing
     (((generated $arrows)
       (let $stages (gslt:tagged stages (gslt:dedup (ind:sites $qs)))
         (refinements (fragment $stages $arrows (indices)))))
      ((some-stage $prior) (some-stage (ind:listing-for $prior $qs)))
      ((postcompose $prior $next) (postcompose (ind:listing-for $prior $qs) $next))
      ($_ $listing))))

; Both search and replay derive the plan from the client's question.
; A submitted answer cannot choose its own stages or route supplier.
(= (ind:problem $listing $request $library)
   (case (ind:questions $request)
     (((Ok $queries)
       (let* (($qs (if (== $queries single) (LCons $request LNil) $queries))
              ($input (ind:listing-for $listing $qs)))
         (case (ind:plan $input $library)
           (((Ok $producer) (Ok $input $producer (ind:list-needs $qs)))
            ($bad $bad)))))
      ($bad $bad))))

(= (ind:step-safe-hop $stage $hop $library $profile)
   (case (gslt:route-arrow $stage $hop $library)
     (((Ok $dest $written)
       (case (gslt:compile-probe-stage $stage $library)
         (((Ok $source)
           (case (gslt:checked-probe-action-in steps $source $dest $written $library $profile)
             (((Ok $_ $_2 $_3) (Ok $dest))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (ind:step-safe-route $stage LNil $library $profile) (Ok))
(= (ind:step-safe-route $stage (LCons $hop $rest) $library $profile)
   (case (ind:step-safe-hop $stage $hop $library $profile)
     (((Ok $next) (ind:step-safe-route $next $rest $library $profile))
      ($bad $bad))))

(= (ind:step-safe-legs LNil $library $profile) (Ok))
(= (ind:step-safe-legs (LCons ($stage (Leg $via $_)) $rest) $library $profile)
   (case (ind:step-safe-route $stage (gslt:receipt-fields via $via) $library $profile)
     (((Ok) (ind:step-safe-legs $rest $library $profile))
      ($bad $bad))))

(= (ind:step-safe-edges LNil $library $profile) (Ok))
(= (ind:step-safe-edges (LCons (arrow $stage $hop) $rest) $library $profile)
   (case (ind:step-safe-hop $stage $hop $library $profile)
     (((Ok $_) (ind:step-safe-edges $rest $library $profile))
      ($bad $bad))))

(= (ind:step-safe-cocone (Cocone $_ $_2 $_3 $edges $legs) $library $profile)
   (case (ind:step-safe-legs $legs $library $profile)
     (((Ok) (ind:step-safe-edges $edges $library $profile))
      ($bad $bad))))

(= (ind:check-stage-arrows LNil $library $work) (Ok))
(= (ind:check-stage-arrows (LCons $entry $rest) $library $work)
   (case $entry
     (((arrow $from $hop)
       (case (bs:validate-stage-hop $from $hop $library $work)
         (((Ok $_) (ind:check-stage-arrows $rest $library $work))
          ($bad $bad))))
      ($bad (gslt:invalid "expected a generating arrow" $bad)))))

(= (ind:check-cover-arrows LNil $library $work) (Ok))
(= (ind:check-cover-arrows (LCons $entry $rest) $library $work)
   (case $entry
     (((arrow $from $hop)
       (case (bs:validate-cover-hop $from $hop $library $work)
         (((Ok $_) (ind:check-cover-arrows $rest $library $work))
          ($bad $bad))))
      ($bad (gslt:invalid "expected a generating arrow" $bad)))))

(= (ind:target-finite-arrows $target)
   (case $target
     (((diagram $_ (presented $arrows $_2))
       (if (gslt:finite-arrows $arrows) (Ok (gslt:receipt-fields arrows $arrows)) none))
      ((diagram $_3 $arrows)
       (if (gslt:finite-arrows $arrows) (Ok (gslt:receipt-fields arrows $arrows)) none))
      ((fragment $_4 (presented $arrows $_5) $_6)
       (if (gslt:finite-arrows $arrows) (Ok (gslt:receipt-fields arrows $arrows)) none))
      ((fragment $_7 $arrows $_8)
       (if (gslt:finite-arrows $arrows) (Ok (gslt:receipt-fields arrows $arrows)) none))
      ($_9 none))))

; A path image can split a single step. With a finite receiving
; presentation, check even the generators that the current witness
; has not crossed. This includes the case of an empty route.
(= (ind:check-declared-steps LNil $library $work) (Ok))
(= (ind:check-declared-steps (LCons $entry $rest) $library $work)
   (case $entry
     (((arrow $from $hop)
       (case (gslt:route-arrow $from $hop $library)
         (((Ok $dest $_)
           (case (gslt:at-probe (visit $dest (via)) $work)
             (((Ok $budget $reading)
               (case (ind:step-safe-hop $from $hop $library
                       (gslt:route-profile (gslt:stage-profile $budget $reading)))
                 (((Ok $_2) (ind:check-declared-steps $rest $library $work))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad (gslt:invalid "expected a generating arrow" $bad)))))

(= (ind:obligations (Needs $step $beh $cov) $arrows $library $work)
   (case (if $step (ind:check-declared-steps $arrows $library $work) (Ok))
     (((Ok)
       (case (if $cov (ind:check-cover-arrows $arrows $library $work) (Ok))
         (((Ok) (if $beh (ind:check-stage-arrows $arrows $library $work) (Ok)))
          ($bad $bad))))
      ($bad $bad))))

; The whole producer, including each earlier receiving shape, determines
; what a receipt may say. A fixed composite is one local observation.
; Only specified representatives with checked continuations support
; assertions about every choice of an open family.
(= (ind:certify-target $target (Needs $step $beh $cov) $library $work)
   (case (ind:target-finite-arrows $target)
     (((Ok $arrows)
       (case (ind:obligations (Needs $step $beh $cov) $arrows $library $work)
         (((Ok) (Ok))
          ((TransportPending $k $v) (TransportPending $k $v))
          ((gslt:invalid $why $_) (Uncertified $why))
          ($_2 (Uncertified "the declared arrows do not certify this observation")))))
      (none (if $step
                (Uncertified "a proper step requires evidence for all receiving arrows")
                (if (or $beh $cov)
                    (Uncertified "a non-monotone observation requires a fixed map or a certified preserving family")
                    (Ok)))))))

(= (ind:requirements $listing $needs $library $work)
   (case $listing
     (((refinements $shape)
       (ind:certify-target (ind:presentation (ind:codomain $shape)) $needs $library $work))
      ((postcompose $prior $next)
       (case (ind:requirements $prior $needs $library $work)
         (((Ok) (ind:certify-target (ind:presentation (ind:codomain $next)) $needs $library $work))
          ($bad $bad))))
      ($open (ind:certify-target none $needs $library $work)))))

; A closed-region question checks the actual points and successors
; along its chosen route. On a refinement the remaining obligations
; are the continuations from its receiving tip. A free supplier can
; change its legs, and a composite retains all earlier obligations.
(= (ind:certify-family $listing (Needs $step $beh $cov) $library $work)
   (case ($cov $listing)
     (((True (refinements $_))
       (case (ind:family-checks $listing (Needs $step $beh False) $library $work)
         (((Ok (FamilyChecks $strict $scope)) (Ok (FamilyChecks $strict (Region $scope))))
          ($bad $bad))))
      ($_2 (ind:family-checks $listing (Needs $step $beh $cov) $library $work)))))

; A modal question can have a proof that uses no transition at all.
; If the family cannot preserve steps, keep just that part of the logic.
(= (ind:family-checks $listing (Needs $step $beh $cov) $library $work)
   (let* (($local (ind:is-local $listing))
          ($strict (not (== $step False)))
          ($result (if (or $local (not (or $strict (or $beh $cov)))) (Ok)
                     (ind:requirements $listing (Needs $strict $beh $cov) $library $work))))
     (case $result
       (((Ok) (Ok (FamilyChecks (if $local False $step) (family:scope $listing))))
        ($bad (if (== $step modal)
                (case (ind:requirements $listing (Needs False $beh $cov) $library $work)
                  (((Ok) (Ok (FamilyChecks False paths-only))) ($other $other)))
                $bad))))))

(= (ind:step-safe-extra $map $library $profile)
   (case $map
     (((agree-at $source $first $second $target)
       (case (ind:step-safe-extra $source $library $profile)
         (((Ok)
           (case (ind:step-safe-extra $target $library $profile)
             (((Ok)
               (case (ind:agreement $source $second $first $target $library $profile)
                 (((Cocone $_ $_2 $_3 $edges $legs)
                   (ind:step-safe-cocone (Cocone agree none LNil $edges $legs) $library $profile))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ((then-map $first $second)
       (case (ind:step-safe-extra $first $library $profile)
         (((Ok) (ind:step-safe-extra $second $library $profile))
          ($bad $bad))))
      ((along $source $_4 $target)
       (case (ind:step-safe-extra $source $library $profile)
         (((Ok) (ind:step-safe-extra $target $library $profile))
          ($bad $bad))))
      ((supported $source $_5 $target)
       (case (ind:step-safe-extra $source $library $profile)
         (((Ok) (ind:step-safe-extra $target $library $profile))
          ($bad $bad))))
      ($_6 (Ok)))))

(= (ind:visit-scope $check $known $map (Cocone $s $tip $xs $edges $legs) $library $profile $work)
   (case $known
     (((Region $scope)
       (case (family:authority True $map $tip $library $work)
         ((full (ind:visit-steps $check $scope $map (Cocone $s $tip $xs $edges $legs) $library $profile))
          (covered (ind:visit-steps $check $scope $map (Cocone $s $tip $xs $edges $legs) $library $profile))
          ($_ (TransportPending coverage $tip)))))
      ($_2 (ind:visit-steps $check $known $map (Cocone $s $tip $xs $edges $legs) $library $profile)))))

; Validate the chosen legs as well as the declared generators, including
; both sides of any agree-at witness. Both search and replay use the same
; permission for this visit.
(= (ind:visit-steps $check $known $map $cocone $library $profile)
   (if (== $check False) (Ok $known)
     (case (ind:step-safe-cocone $cocone $library $profile)
       (((Ok)
         (case (ind:step-safe-extra $map $library $profile)
           (((Ok) (Ok $known))
            ($bad (if (== $check modal) (Ok paths-only) $bad)))))
        ($bad (if (== $check modal) (Ok paths-only) $bad))))))

(= (ind:run-through $question $check-steps $known (instance $i $depth $map) $library $work)
   (case (ind:prepare-for (ForQuestion $question $depth) $map $library $work)
     (((Cocone $scope $tip $objects $edges $legs)
       (case (case (gslt:at-probe (receiving $map) $work)
               (((Ok $n $reading)
                 (ind:visit-scope $check-steps $known $map (Cocone $scope $tip $objects $edges $legs)
                   $library (gslt:route-profile (gslt:stage-profile $n $reading)) $work))
                ($bad $bad)))
         (((Ok $permission)
           (case (ind:questions $question)
             (((Ok single)
               (case (ind:solve-one $question $depth $tip $legs $library (Attempt $permission $map $work))
                 (((Ok $answer) (Hit $question $answer)) ($bad $bad))))
              ((Ok $questions)
               (case (ind:solve-many $questions $depth $tip $legs $library (Attempt $permission $map $work))
                 (((Ok $answers) (Hit $question (gslt:tagged together $answers)))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (gslt:try-probe (through $question $strict $known) $probe $library $work)
   (ind:run-through $question $strict $known $probe $library $work))

; Inspect one selected map. The receiver can use
; (gslt:check-transform-family (fixed MAP) QUESTION RECEIPT LIBRARY WORK).
; A negative response here is local to this map and this reading.
(= (gslt:inspect-transform-image $map $question $library $work)
   (let $probe (instance 0 0 $map)
     (case (gslt:at-probe $probe $work)
       (((Ok $budget $reading)
         (gslt:try-at-probe (through $question False True) $probe $library 0 (Ok $budget $reading)))
        ($bad $bad)))))

; A failed route, a missing proof and an exhausted allowance say
; nothing about a later visit. Only a refusal at the question's own
; stage is independent of the listing. Successful receipts have
; already checked these points, including unused modal alternatives.
(= (ind:origin $question $library $profile)
   (case $question
     (((modal-question $_ $point $_2 $formula)
       (case (gslt:probe-point $point $library $profile)
         (((Ok (StagePoint $stage $_3 $_4)) (modal:formula $stage $profile $formula))
          ($bad $bad))))
      ((between $x $y) (ind:endpoints $x $y $library $profile))
      ((observe $_5 $_6 $x $y) (ind:endpoints $x $y $library $profile))
      ((judgment-at (at $stage $claim))
       (case (gslt:compile-probe-stage $stage $library)
         (((Ok $program)
           (if (and (== (get-metatype $claim) Expression) (not (== $claim ())))
               (gslt:form-judgment-point $program $claim $profile)
               (gslt:invalid "expected a judgment call" $claim)))
          ($bad $bad))))
      ((sequent-at $given $claim)
       (let (Ok $points) (ind:fields assumptions $given)
         (ind:origin-list caller (LCons $claim $points) $library $profile)))
      ((cover $_7 $reading $stage $points)
       (case (ind:fields points $points)
         (((Ok $values)
           (case (gslt:compile-probe-stage $stage $library)
             (((Ok $program)
               (view:points $program (gslt:stage-profile (gslt:image-rank-limit $profile) $reading) $values LNil))
              ($bad $bad))))
          ($bad $bad))))
      ($other (let (Ok $items) (ind:fields together $other)
                (ind:origin-list question $items $library $profile))))))

(= (ind:endpoints $left $right $library $profile)
   (case (gslt:probe-point $left $library $profile)
     (((gslt:invalid $why $where) (gslt:invalid $why $where))
      ($_ (gslt:probe-point $right $library $profile)))))

(= (ind:caller-origin $point $library $profile)
   (let (Ok $stage $scope $_ $claim) (seq:point $point)
     (case (gslt:compile-probe-stage $stage $library)
       (((Ok $program) (seq:form $program $scope $claim $profile))
        ($bad $bad)))))

(= (ind:origin-list $role LNil $library $profile) (Ok))
(= (ind:origin-list $role (LCons $p $ps) $library $profile)
   (case (if (== $role caller) (ind:caller-origin $p $library $profile)
             (ind:origin $p $library $profile))
     (((gslt:invalid $why $where) (gslt:invalid $why $where))
      ($_ (ind:origin-list $role $ps $library $profile)))))

(= (ind:answer $question $library $work $result)
   (case $result
     (((not-yet $next)
       (let (Ok $n $_) (gslt:stage-plan $work)
         (case (ind:origin $question $library (gslt:stage-profile $n presentation))
           (((gslt:invalid $why $where) (gslt:invalid $why $where))
            ($_2 (not-yet $next))))))
      ($_3 $result))))

(= (gslt:search-transform-family $input $question $library (rounds $first $last $unit))
   (case (ind:problem $input $question $library)
     (((Ok $listing $producer (Needs $step $beh $cov))
       (if (and (gslt:stage-search-natural $first) (gslt:stage-search-natural $last))
           (case (gslt:stage-plan $unit)
             (((Ok $n $reading)
               (let $work (gslt:stage-allowance (* $n (+ 1 $last)) $reading)
                 (ind:answer $question $library $work
                  (case (ind:certify-family $listing (Needs $step $beh $cov) $library $work)
                   (((Ok (FamilyChecks $strict $scope))
                     (let $query (through $question $strict $scope)
                       (gslt:stage-search (with-argument ind:sample $producer) $query $library (rounds $first $last $unit))))
                    ((Uncertified $_) (not-yet (+ $last 1)))
                    ((TransportPending $_2 $_3) (not-yet (+ $last 1)))
                    ($bad $bad))))))
              ($bad $bad)))
           (gslt:invalid "stage search needs natural rounds and positive work" (rounds $first $last $unit))))
      ($bad $bad))))

(: gslt:check-transform-family (-> %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-family $input $question $receipt $library $work)
   (case (ind:problem (gslt:given-data $input) $question $library)
     (((Ok $listing $producer (Needs $step $beh $cov))
       (case (ind:certify-family $listing (Needs $step $beh $cov) $library $work)
         (((Ok $checks) (ind:check-family $producer $checks $question $receipt $library $work))
          ((Uncertified $why) (gslt:invalid $why $question))
          ($bad $bad))))
      ($bad $bad))))

(: ind:check-one (-> %Undefined% Atom %Undefined% %Undefined% %Undefined% %Undefined% %Undefined%))
(= (ind:check-one $question $receipt $tip $legs $library $profile)
   (case $receipt
     (((at-probe $probe $proof)
       (case (ind:probe (ind:goal $question) $tip $legs)
         (((Ok $expected)
           (if (gslt:same $probe $expected)
               (family:replay $question $probe $proof $library $profile)
               (gslt:invalid "the route is absent from the named diagram" $probe)))
          ($bad $bad))))
      ($bad (gslt:invalid "expected a probe and its proof" $bad)))))

(: ind:check-many (-> %Undefined% Atom %Undefined% %Undefined% %Undefined% %Undefined% %Undefined%))
(= (ind:check-many $questions $records $tip $legs $library $profile)
   (case (Pair $questions $records)
     (((Pair LNil LNil) (Ok LNil))
      ((Pair (LCons $q $qs) (LCons $r $rs))
       (case (ind:check-one $q $r $tip $legs $library $profile)
         (((Ok $checked)
           (case (ind:check-many $qs $rs $tip $legs $library $profile)
             (((Ok $rest) (Ok (LCons $checked $rest)))
              ($bad $bad))))
          ($bad $bad))))
      ($bad (gslt:invalid "expected one proof per goal" $questions)))))

(: ind:check-results (-> %Undefined% Atom %Undefined% %Undefined% %Undefined% %Undefined% %Undefined%))
(= (ind:check-results $question $records $tip $legs $library $profile)
   (case (ind:questions $question)
     (((Ok single) (ind:check-one $question $records $tip $legs $library $profile))
      ((Ok $queries)
       (case (ind:fields together $records)
         (((Ok $rs)
           (case (ind:check-many $queries $rs $tip $legs $library $profile)
             (((Ok $all) (Ok (gslt:tagged together $all)))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

; Whether an answer repeats the question, up to names of bound variables. A
; formula can hold and, or and not, which are operations of HE. A part that
; holds one is taken apart and compared, not evaluated.
(: ind:repeats (-> Atom Atom Bool))
(= (ind:repeats $a $b)
   (case (gslt:given-data ("both" $a $b))
     (((gslt:invalid $_ $_2)
       (if (and (== (get-metatype $a) Expression) (== (get-metatype $b) Expression))
           (if (== (size-atom $a) (size-atom $b)) (ind:repeats-fields $a $b) False)
           False))
      ($_3 (gslt:alpha-eq $a $b)))))
(: ind:repeats-fields (-> Atom Atom Bool))
(= (ind:repeats-fields $a $b)
   (if (== (size-atom $a) 0) True
       (let* ((($x $xs) (decons-atom $a))
              (($y $ys) (decons-atom $b)))
         (if (ind:repeats $x $y) (ind:repeats-fields $xs $ys) False))))

; A family answer before its first use, with the question that was asked in
; the place of the one that it repeats.
(: ind:given-answer (-> Atom Atom %Undefined%))
(= (ind:given-answer $question $receipt)
   (case (gslt:as-data $receipt)
     (((found $at $asked $instance $records)
       (case (gslt:given-data ("parts" $at $instance $records))
         (((gslt:invalid $why $where) (gslt:invalid $why $where))
          ($_ (let $repeated (if (ind:repeats $asked $question) $question (gslt:given-data $asked))
                (found $at $repeated $instance $records))))))
      ($_2 (gslt:given-data $receipt)))))

(: ind:check-family (-> %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (ind:check-family $listing (FamilyChecks $check-steps $known) $question $receipt $library $work)
   (case (ind:given-answer $question $receipt)
     (((found (probe-at $rank $used) $asked (instance $i $depth $map) $records)
       (if (gslt:alpha-eq $asked $question)
           (case (gslt:listed-probe (with-argument ind:sample $listing) $rank (instance $i $depth $map))
             (((Ok)
               (case (gslt:stage-replay-work (receiving $map) $used $work)
                 (((Ok $budget $profile)
                   (case (ind:read-for (ForQuestion $question $depth) $map $library (gslt:route-profile $profile))
                     (((Cocone $scope $tip $objects $edges $legs)
                       (case (ind:visit-scope $check-steps $known $map (Cocone $scope $tip $objects $edges $legs)
                               $library (gslt:route-profile $profile) $work)
                         (((Ok $permission) (ind:check-results $question $records $tip $legs $library
                                  (Attempt $permission $map (ReplayAt $used $budget $profile))))
                          ($bad $bad))))
                      ($bad $bad))))
                  ($bad $bad))))
              ($bad $bad)))
           (gslt:invalid "the family answer has a different question" $asked)))
      ($bad (gslt:invalid "expected a family answer" $bad)))))

; A path image can contain any number of steps. A one-step question
; still needs exactly one. A reachability proof needs a distinguished
; first step unless its endpoints agree.
(= (ind:observed-claim conversion $sort $a $b $p)
   (equation (prove $sort $a = $b $p)))
(= (ind:observed-claim step $sort $a $b $p)
   (path (prove $sort $a ~> $b $p)))
(= (ind:observed-claim modulo $sort $a $b $p)
   (path (prove $sort $a ~>* $b $p)))
(= (ind:observed-claim reach $sort $a $b (through-step $type $middle $p $ps))
   (path (prove $sort $a ~>* $b (movement:compose $p $ps))))
(= (ind:observed-claim reach $sort $a $b (through-step $p))
   (path (prove $sort $a ~>* $b $p)))

(= (ind:observation-at $frames $mode $tip (prove $sort $a $op $b $p))
   (case $mode
     ((conversion (Arrived $tip (observed $frames conversion $sort $a $b $p)))
      (modulo (Arrived $tip (observed $frames modulo $sort $a $b $p)))
      (step (if (== $op ~>) (Arrived $tip (observed $frames step $sort $a $b $p))
                (TransportPending proper-step-image $sort)))
      (same (Arrived $tip (observed $frames same $sort $a $b reflexive)))
      (reach
       (if (movement:has-step $p)
           (Arrived $tip (observed $frames reach $sort $a $b (through-step $p)))
           (if (gslt:alpha-eq $a $b)
               (Arrived $tip (observed $frames reach $sort $a $b reflexive))
               (TransportPending first-step (prove $sort $a $op $b $p))))))))

(= (ind:hop-list-cover $stage LNil $library $work) (Ok $stage))
(= (ind:hop-list-cover $stage (LCons $hop $rest) $library $work)
   (case (bs:validate-cover-hop $stage $hop $library $work)
     (((Ok $next) (ind:hop-list-cover $next $rest $library $work))
      ($bad $bad))))

(= (ind:hop-list-behavior $frames $stage LNil $library $work) (Ok $stage))
(= (ind:hop-list-behavior $frames $stage (LCons $hop $rest) $library $work)
   (case (bs:validate-cover-hop $stage $hop $library $work)
     (((Ok $next) (ind:hop-list-behavior $frames $next $rest $library $work))
      ($_ (if (== $frames declared)
              (case (bs:validate-stage-hop $stage $hop $library $work)
                (((Ok $next) (ind:hop-list-behavior $frames $next $rest $library $work))
                 ($bad $bad)))
              (gslt:invalid "compatible behavior transport requires covering hops" $hop))))))

(= (ind:map-behavior-pairs $moves $profile LNil) (Ok LNil))
(= (ind:map-behavior-pairs $moves $profile (LCons (pair $x $y) $rest))
   (case (Pair (modal:point $moves $x $profile) (modal:point $moves $y $profile))
     (((Pair (Ok $tx) (Ok $ty))
       (case (ind:map-behavior-pairs $moves $profile $rest)
         (((Ok $more)
           (if (gslt:same $tx $ty) (Ok $more) (Ok (LCons (pair $tx $ty) $more))))
          ($bad $bad))))
      ((Pair (Ok $_) $bad) $bad)
      ((Pair $bad $_2) $bad))))

(= (ind:carry-head-step $lang $map $head)
   (case (bs:head-images (gslt:language-terms $lang) $map (LCons $head LNil))
     (((Ok (LCons ($_ $img) LNil) $_2) (Ok $img))
      ($bad $bad))))

(= (ind:carry-head-route $cur-lang LNil $head) (Ok $head))
(= (ind:carry-head-route $cur-lang (LCons (Move $map (StageProgram $_ (Presented $_2 $next-lang $_3) $_4) $_5) $rest) $head)
   (case (ind:carry-head-step $cur-lang $map $head)
     (((Ok $next-head) (ind:carry-head-route $next-lang $rest $next-head))
      ($bad $bad))))

(= (ind:carry-head-list $cur-lang $moves LNil) (Ok LNil))
(= (ind:carry-head-list $cur-lang $moves (LCons $h $rest))
   (case (ind:carry-head-route $cur-lang $moves $h)
     (((Ok $h2)
       (case (ind:carry-head-list $cur-lang $moves $rest)
         (((Ok $more) (Ok (LCons $h2 $more)))
          ($bad $bad))))
      ($bad $bad))))

(= (ind:carry-blocks $cur-lang $moves LNil) (Ok LNil))
(= (ind:carry-blocks $cur-lang $moves (LCons $block $rest))
   (if (== (get-metatype $block) Expression)
       (case (ind:carry-head-list $cur-lang $moves (gslt:tuple-list $block))
         (((Ok $mapped)
           (let $uniq (gslt:dedup $mapped)
             (case (ind:carry-blocks $cur-lang $moves $rest)
               (((Ok $more)
                 (if (> (gslt:length $uniq) 1)
                     (Ok (LCons (gslt:list-to-tuple $uniq) $more))
                     (Ok $more)))
                ($bad $bad)))))
          ($bad $bad)))
       (gslt:invalid "expected a block of constructors" $block)))

; Transport the submitted pairs or head blocks and verify the result
; at the target. A fresh proof would answer a different question.
(= (ind:behavior-image $frames $src-lang $lang $pg $profile $moves $tsort $ta $tb $p)
   (case $p
     (((bisimulation $pairs)
       (case (ind:map-behavior-pairs $moves $profile (gslt:tuple-list $pairs))
         (((Ok $mapped)
           (let $cert (bisimulation (gslt:list-to-tuple (gslt:dedup $mapped)))
             (case (view:verify $frames behavior $lang $pg $profile $tsort $ta $tb $cert)
               (((Ok) (Ok $cert)) ($_ none)))))
          ($_2 none))))
      ((by-head $blocks)
       (case (ind:carry-blocks $src-lang $moves (gslt:tuple-list $blocks))
         (((Ok $carried)
           (let $cert (by-head (gslt:list-to-tuple $carried))
             (case (view:verify $frames behavior $lang $pg $profile $tsort $ta $tb $cert)
               (((Ok) (Ok $cert)) ($_3 none)))))
          ($_4 none))))
      ($_5 none))))

(= (ind:carry-behavior $source $hops (observed $frames behavior $sort $a $b $p) $library $profile $reading)
   (let* (($budget (gslt:image-rank-limit $profile))
          ($work (gslt:stage-allowance $budget $reading)))
     (case (ind:hop-list-behavior $frames $source $hops $library $work)
       (((Ok $_)
         (case (gslt:compile-probe-stage $source $library)
           (((Ok (StageProgram $st (Presented $sq $src-lang $sn) $spg))
             (case (modal:route (StageProgram $st (Presented $sq $src-lang $sn) $spg) $hops $library (gslt:route-profile $profile))
               (((Ok (StageProgram $at (Presented $_2 $lang $_3) $pg) $moves)
                 (let (Pair $in $out) (gslt:path-sorts $sort)
                   (case (Pair (modal:point $moves (point $in $a) $profile)
                               (modal:point $moves (point $out $b) $profile))
                     (((Pair (Ok (point $tin $ta)) (Ok (point $tout $tb)))
                       (let $tsort (gslt:probe-path-sort $tin $tout)
                         (case (ind:behavior-image $frames $src-lang $lang $pg $profile $moves $tsort $ta $tb $p)
                           (((Ok $cert) (Arrived $at (observed $frames behavior $tsort $ta $tb $cert)))
                            ($_4 (TransportPending behavior-image $source))))))
                      ($_5 (TransportPending behavior-image $source))))))
                ($_6 (TransportPending behavior-image $source)))))
            ($_7 (TransportPending behavior-image $source)))))
        ($_8 (TransportPending behavior-image $source))))))

(= (ind:carry-point-list $moves $profile LNil) (Ok LNil))
(= (ind:carry-point-list $moves $profile (LCons $pt $rest))
   (case (modal:point $moves $pt $profile)
     (((Ok $mapped)
       (case (ind:carry-point-list $moves $profile $rest)
         (((Ok $more) (Ok (LCons $mapped $more)))
          ($bad $bad))))
      ($bad $bad))))

(= (ind:same-point-list $a $b)
   (case (Pair $a $b)
     (((Pair LNil LNil) True)
      ((Pair (LCons (point $s1 $t1) $r1) (LCons (point $s2 $t2) $r2))
       (and (and (gslt:same $s1 $s2) (gslt:alpha-eq $t1 $t2))
            (ind:same-point-list $r1 $r2)))
      ($_ False))))

; Carry each submitted row along the route. Verify its image against
; the actual outgoing moves at the target.
(= (ind:carry-cover-rows $theory $moves $profile LNil) (Ok LNil))
(= (ind:carry-cover-rows $theory $moves $profile
     (LCons (at-image $x $y (successors $xs) (images $im) (successors $ys)) $rest))
   (case (modal:point $moves $y $profile)
     (((Ok $y2)
       (case (Pair (ind:carry-point-list $moves $profile (gslt:tuple-list $im))
                   (ind:carry-point-list $moves $profile (gslt:tuple-list $ys)))
         (((Pair (Ok $im2) (Ok $ys2))
           (case (bs:moves $theory $profile $y2)
             (((Ok $actual)
               (if (and (ind:same-point-list $ys2 $actual)
                        (and (gslt:all-member $im2 $actual) (gslt:all-member $actual $im2)))
                   (case (ind:carry-cover-rows $theory $moves $profile $rest)
                     (((Ok $more)
                       (Ok (LCons (at-image $x $y2 (successors $xs)
                                    (images (gslt:list-to-tuple $im2))
                                    (successors (gslt:list-to-tuple $ys2))) $more)))
                      ($bad $bad)))
                   (TransportPending observation-image $y2)))
              ($_ (TransportPending observation-image $y2)))))
          ($_2 (TransportPending observation-image $y2)))))
      ($_3 (TransportPending observation-image $y)))))

(= (ind:carry-cover (cover $frames $cov-reading $origin $points) $proof $source $hops $tip $library $profile $reading)
   (case $proof
     (((closed-region $pframes $preading $prior $table)
       (let* (($budget (gslt:image-rank-limit $profile))
              ($work (gslt:stage-allowance $budget $reading)))
         (case (ind:hop-list-cover $source $hops $library $work)
           (((Ok $at)
             (if (and (gslt:same $at $tip) (and (gslt:same $pframes $frames) (gslt:same $preading $cov-reading)))
                 (case (gslt:compile-probe-stage $source $library)
                   (((Ok $start)
                     (case (modal:route $start $hops $library (gslt:route-profile $profile))
                       (((Ok (StageProgram $end $_ $after) $moves)
                         (if (gslt:same $end $tip)
                             (case (ind:carry-cover-rows (view:theory $frames $after) $moves $profile (gslt:tuple-list $table))
                               (((Ok $rows)
                                 (Arrived $tip (closed-region $frames $cov-reading $tip (gslt:list-to-tuple $rows))))
                                ($_2 (TransportPending observation-image (cover $frames $cov-reading $origin $points)))))
                             (TransportPending observation-image (cover $frames $cov-reading $origin $points))))
                        ($_3 (TransportPending observation-image (cover $frames $cov-reading $origin $points))))))
                    ($_4 (TransportPending observation-image (cover $frames $cov-reading $origin $points)))))
                 (TransportPending observation-image (cover $frames $cov-reading $origin $points))))
            ($_5 (TransportPending observation-image (cover $frames $cov-reading $origin $points)))))))
      ($_6 (TransportPending observation-image (cover $frames $cov-reading $origin $points))))))

(= (movement:trivial $source $library $s $x $y)
   (let* (((Ok (StageProgram $_ $_1 $program)) (gslt:compile-probe-stage $source $library))
          ($word (movement:emit (movement:prefix $program) ~>* LNil)))
     (path (prove $s $x ~>* $y (recorded (gslt:tagged steps $word))))))

(= (ind:carry-observation $source $hops (observed $frames $mode $sort $a $b $p) $library $profile $reading)
   (if (== $mode behavior)
       (ind:carry-behavior $source $hops (observed $frames $mode $sort $a $b $p) $library $profile $reading)
       (let* ((($kind $body) (if (== $p reflexive) (movement:trivial $source $library $sort $a $b)
                            (ind:observed-claim $mode $sort $a $b $p)))
              ($claim (if (== $kind equation) $body (view:send $frames $body))))
         (case (ind:carry $kind $source $hops $claim $library $profile)
           (((Arrived $tip $image)
             (let (Pair $_ $result) (view:unframe $image)
               (ind:observation-at $frames $mode $tip $result)))
            ($bad $bad))))))

; A representative may send the original endpoints along shorter legs.
; The proof itself has to travel from the stage where it was obtained.
(= (ind:forward-proof $question $source $old $hops $proof $tip $legs $reading $library $profile)
   (if (== $hops LNil)
       (case $proof
         (((closed-region $frames $profile0 $prior $table)
           (Arrived $source (closed-region $frames $profile0 $source $table)))
          ($original (Arrived $source $original))))
       (case $question
         (((between $x $y) (ind:carry path $source $hops $proof $library $profile))
          ((judgment-at $point) (ind:carry claim $source $hops $proof $library $profile))
          ((sequent-at $given $claim)
           (seq:carry-proof $question $source $old $hops $proof $library $profile))
          ((observe $frames $mode $left $right)
           (ind:carry-observation $source $hops $proof $library $profile $reading))
          ((cover $frames $cov-reading $origin $points)
           (ind:carry-cover (cover $frames $cov-reading $origin $points)
             $proof $source $hops $tip $library $profile $reading))
          ($other (TransportPending observation-image $question))))))

(= (ind:forwarded $question $proof $at $tip $legs)
   (if (gslt:same $at $tip)
       (case (ind:probe (ind:goal $question) $tip $legs)
         (((Ok $probe) (Ok $question (at-probe $probe $proof))) ($bad $bad)))
       (gslt:invalid "the proof missed the receiving stage" $at)))

(= (ind:forward-one $question (at-probe $old $proof) (Transfer $source $hops $tip $legs $reading)
     $library $profile)
   (case (case $question
           (((modal-question $_ $_2 $_3 $_4) (family:push $source $hops $proof $library $profile $reading))
            ($other (ind:forward-proof $question $source $old $hops $proof $tip $legs $reading $library $profile))))
     (((Arrived $at $result) (ind:forwarded $question $result $at $tip $legs))
      ((ArrivedSequent $at $image $result) (ind:forwarded $image $result $at $tip $legs))
      ($bad $bad))))

(= (ind:forward-many LNil LNil $route $library $profile) (Ok LNil LNil))
(= (ind:forward-many (LCons $q $qs) (LCons $r $rs) $route $library $profile)
   (case (ind:forward-one $q $r $route $library $profile)
     (((Ok $goal $image)
       (case (ind:forward-many $qs $rs $route $library $profile)
         (((Ok $goals $rest) (Ok (LCons $goal $goals) (LCons $image $rest))) ($bad $bad))))
      ($bad $bad))))

(= (ind:forward $question $records $route $library $profile)
   (case (ind:questions $question)
     (((Ok single) (ind:forward-one $question $records $route $library $profile))
      ((Ok $queries)
       (case (ind:forward-many $queries (gslt:receipt-fields together $records) $route $library $profile)
         (((Ok $goals $all)
           (Ok (gslt:tagged together $goals)
               (gslt:tagged together $all)))
          ($bad $bad))))
      ($bad $bad))))

; A finite question can get its proof at a later stage that is absent
; from the original support. A written leg at that stage takes priority.
; Otherwise try suffixes of the supplied routes. Each suffix has to type
; check at the new origin and agree on every generator of every old origin.
(= (ind:tails LNil $more) $more)
(= (ind:tails (LCons $x $xs) $more)
   (LCons (LCons $x $xs) (ind:tails $xs $more)))

(= (ind:continuations LNil) (LCons LNil LNil))
(= (ind:continuations (LCons ($_ (Leg $via $_2)) $rest))
   (ind:tails (gslt:receipt-fields via $via) (ind:continuations $rest)))

(= (ind:agrees-through LNil $next $tail $tip $library $profile) (Ok))
(= (ind:agrees-through (LCons ($stage (Leg $via $_)) $rest) $next $tail $tip $library $profile)
   (case (gslt:lookup-type $next $stage)
     (((some $direct)
       (let* (($path (gslt:append (gslt:receipt-fields via $via) $tail))
              ($route (gslt:tagged via $path)))
         (case (ind:square $stage $direct $route $tip $library $profile $stage)
           (((Ok) (ind:agrees-through $rest $next $tail $tip $library $profile))
            ($bad $bad)))))
      (none (TransportPending representative $stage)))))

(= (ind:extend-witness LNil $from $legs $next $tip $library $profile)
   (TransportPending representative $from))
(= (ind:extend-witness (LCons $path $rest) $from $legs $next $tip $library $profile)
   (let $via (gslt:tagged via $path)
     (case (ind:action $from $via $library $profile)
       (((Ok (StageProgram $end $_ $_2) $_3)
         (if (and (gslt:same $end $tip) (gslt:same (ind:agrees-through $legs $next $path $tip $library $profile) (Ok)))
             (ind:proof-route $from $path $library)
             (ind:extend-witness $rest $from $legs $next $tip $library $profile)))
        ($_4 (ind:extend-witness $rest $from $legs $next $tip $library $profile))))))

(= (ind:transfer-once $first $second $question $records $library $profile $reading)
   (case (ind:composition $first $second $library (gslt:route-profile $profile))
     (((Composition $start $hops (Cocone $scope $tip $objects $edges $legs))
       (ind:forward $question $records (Transfer $start $hops $tip $legs $reading) $library $profile))
      ($bad $bad))))

; Agreement identifies the syntax actions. The proof of a later
; action can distinguish the citations chosen by an earlier action.
; Check every combination, including simultaneous changes of legs.
(= (ind:then-each $_ LNil) LNil)
(= (ind:then-each $m (LCons $n $ns))
   (LCons (then-map $m $n) (ind:then-each $m $ns)))

(= (ind:composites LNil $_) LNil)
(= (ind:composites (LCons $m $ms) $ns)
   (gslt:append (ind:then-each $m $ns) (ind:composites $ms $ns)))

(= (ind:orders $map)
   (case $map
     (((agree-at $s $a $b $t)
       (if (gslt:same $a $b) (LCons $map LNil)
           (LCons $map (LCons (agree-at $s $b $a $t) LNil))))
      ((then-map $m $n) (ind:composites (ind:orders $m) (ind:orders $n)))
      ($_ (LCons $map LNil)))))

(= (ind:agree-variants $map)
   (let (LCons $_ $rest) (ind:orders $map) $rest))

(= (ind:transfer-variants LNil $first $question $records $library $profile $reading) (Ok))
(= (ind:transfer-variants (LCons $alt $rest) $first $question $records $library $profile $reading)
   (case (ind:transfer-once $first $alt $question $records $library $profile $reading)
     (((Ok $_ $_2) (ind:transfer-variants $rest $first $question $records $library $profile $reading))
      ($bad $bad))))

(= (ind:transfer $first $second $question $records $library $profile $reading)
   (case (ind:transfer-once $first $second $question $records $library $profile $reading)
     (((Ok $receiving $images)
       (case (ind:transfer-variants (ind:agree-variants $second) $first $question $records $library $profile $reading)
         (((Ok) (Ok $receiving $images))
          ($bad $bad))))
      ($bad $bad))))

; Check membership, the question and all original citations before
; transport. Check the result using the postcomposed listing, so a change
; of endpoint or an invalid cited occurrence cannot become a new answer.
(: gslt:transport-transform-family (-> %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined% %Undefined%))
(= (gslt:transport-transform-family $listing $question $receipt $next $library $work)
   (case (gslt:check-transform-family $listing $question $receipt $library $work)
     (((Ok $checked)
       (let* (((found (probe-at $rank $used) $asked (instance $i $depth $first) $records) $receipt)
              ($instance (instance $i $depth (then-map $first $next))))
         (case (gslt:at-probe $instance $work)
           (((Ok $n $mode)
             (case (ind:transfer $first $next $question $records $library (gslt:stage-profile $n $mode) $mode)
               (((Ok $receiving $images)
                 (let $result (found (probe-at $rank (gslt:stage-allowance $n $mode)) $receiving $instance $images)
                   (case (gslt:check-transform-family (postcompose $listing $next) $receiving $result $library $work)
                     (((Ok $_) $result) ($bad $bad)))))
                ($bad $bad))))
            ($bad $bad)))))
      ($bad $bad))))

; A rank lists one route word per object. Only composable words reaching
; one common stage become candidates. The existing stage search dovetails
; ranks and work, then the same cone checker handles each candidate.
(= (ind:rank-pair LNil $rank) (Pair $rank 0))
(= (ind:rank-pair (LCons $head $tail) $rank) (gslt:route-pair-at $rank 0))

(= (ind:candidate $listing LNil $rank (some $tip) $words $library)
   (some (cone $tip (gslt:tagged routes (gslt:reverse $words)))))
(= (ind:candidate $listing (LCons $stage $rest) $rank $seen $words $library)
   (let* (((Pair $code $more) (ind:rank-pair $rest $rank))
          ($word (gslt:route-word-at $code)))
     (case (gslt:listed-route $listing $stage $word LNil $library)
       (((Ok $tip $route)
         (if (or (== $seen none) (gslt:same $seen (some $tip)))
             (ind:candidate $listing $rest $more (some $tip)
               (LCons (gslt:tagged word $word) $words) $library)
             none))
        ($other none)))))

; A finite set of origins needs a joint family of paths. At rank n
; take words of length at most n from the first n generators. Emit
; only the outer layer. The largest length or successor of an index
; in any finite family gives a rank for that family. Two paths to
; the same stage may have different actions, so keep both.
(= (ind:outgoing $listing $i $limit $library)
   (if (== $i $limit) (Ok LNil)
       (case (ind:outgoing $listing (+ 1 $i) $limit $library)
         (((Ok $tail)
           (case (collapse (gslt:arrow-at $listing $i))
             ((((some (arrow $from $hop)))
               (case (gslt:hop-target $from $hop $library)
                 (((Ok $to) (Ok (LCons (edge $from $i $to (== (+ 1 $i) $limit)) $tail)))
                  ($_ (Ok $tail)))))
              (((gslt:bad $why $where)) (gslt:bad $why $where))
              ($_2 (Ok $tail)))))
          ($bad $bad)))))

(= (ind:walk $edges $here $want $left $used $word)
   (let $stop (superpose (True False))
     (if $stop
       (if (or (== $want none) (gslt:same $want (some $here)))
           (arrive $here (gslt:tagged word (gslt:reverse $word))
                   (or $used (== $left 0)))
           (empty))
       (if (> $left 0)
           (let (edge $from $i $to $last) (superpose $edges)
             (if (gslt:same $from $here)
                 (ind:walk $edges $to $want (- $left 1) (or $used $last) (LCons $i $word))
                 (empty)))
           (empty)))))

(= (ind:joint $edges LNil $rank (some $tip) $used $words)
   (if $used
       (some (cone $tip (gslt:tagged routes (gslt:reverse $words))))
       (empty)))
(= (ind:joint $edges (LCons $stage $rest) $rank $want $used $words)
   (let (arrive $tip $word $at-rank) (ind:walk $edges $stage $want $rank $used LNil)
     (ind:joint $edges $rest $rank (some $tip) $at-rank (LCons $word $words))))

; The finite support determines which squares must commute. It does
; not bound the words that can be used to find the receiving stage.
(= (ind:word-families $stages $listing $library $rank)
   (case (ind:outgoing $listing 0 $rank $library)
     (((Ok $open)
       (let $edges (gslt:list-to-tuple $open)
         (ind:joint $edges $stages $rank none False LNil)))
      ($bad $bad))))

; Split the rank between all words and the equation proofs. With no
; squares or no equations only the empty proof list at each edge is
; possible. The cone checker still has to verify every triangle.
(= (ind:edit-rank $laws $edges $rank)
   (if (or (== $edges LNil) (gslt:same $laws (equations))) 0
       (let $ranks (gslt:list-to-tuple (gslt:range-from 0 (+ 1 $rank)))
         (superpose $ranks))))

(= (ind:alternatives (Choices $scope $stages $listing $edges $library) $rank)
   (case $scope
     (((fragment $_) (ind:word-families $stages $listing $library $rank))
      ((presented (fragment $_2) $laws)
       (let $edits (ind:edit-rank $laws $edges $rank)
         (case (ind:word-families $stages $listing $library (- $rank $edits))
           (((some (cone $tip $routes))
             (let $proofs (gslt:tagged proofs (index:proofs $edges $edits))
               (some (cone $tip (proved $routes $proofs)))))
            ($bad $bad)))))
      ($_3 (index:propose $scope $stages $listing $edges $rank $library)))))

(= (ind:refinement (AtShape $shape $choices) $rank)
   (case (ind:alternatives $choices $rank)
     (((some $cone) (some (ind:attach $shape $cone)))
      ($other $other))))

(= (ind:attach $shape $cone)
   (case $shape
     (((diagram $stages $arrows) (diagram $stages $arrows $cone))
      ((fragment $stages $listing $indices) (fragment $stages $listing $indices $cone))
      ((along $source $legs $target) (along $source $legs (ind:attach $target $cone)))
      ((supported $source $legs $target) (supported $source $legs (ind:attach $target $cone)))
      ((agree-at $source $a $b $target) (agree-at $source $a $b (ind:attach $target $cone)))
      ((then-map $first $second) (then-map $first (ind:attach $second $cone)))
      ($bad (invalid-shape $bad)))))

(= (gslt:try-probe (cone-for $shape) $cone $library $work)
   (case (gslt:check-transform-cone (ind:attach $shape $cone) $library $work)
     (((Ok $value) (Hit (cone-for $shape) $value))
      ($bad $bad))))

; With a map, omit the cone of its receiving diagram. The same search
; finds receiving routes on which the supplied representatives agree.
(= (gslt:search-transform-cone $shape $library $rounds)
   (case (ind:search-cones $shape (cone-for $shape) $library $rounds)
     (((found $at $question $cone $proof) (found $cone))
      ($other $other))))

; Ordinary cone search and joint questions check the same support.
(= (ind:cone-plan $shape $library)
   (case (ind:support (ind:codomain $shape))
     (((Support $scope LNil $listing $edges)
       (gslt:invalid "a cone search needs at least one source stage" $shape))
      ((Support $scope $objects $listing $edges)
       (case (ind:load $objects $library)
         (((Ok)
           (case (ind:edges $objects $edges $library)
             (((Ok) (Ok (Choices $scope $objects $listing $edges $library)))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

; The action requested of a cone may require more than a commuting
; signature. Keep enumerating when that particular action fails.
(= (ind:search-cones $shape $query $library (rounds $first $last $unit))
   (case (gslt:stage-plan $unit)
     (((Ok $_ $_2)
       (case (ind:cone-plan $shape $library)
         (((Ok $choices)
           (gslt:stage-search (with-argument ind:alternatives $choices)
                              $query $library (rounds $first $last $unit)))
          ($bad $bad))))
      ($bad $bad))))

; Replay receives the shape independently of the proposed routes.
(: gslt:check-transform-cone (-> %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-cone $shape $receipt $library $work)
   (case (gslt:given-data $receipt)
     (((found $cone) (gslt:check-transform-cone (ind:attach $shape $cone) $library $work))
      ($bad (gslt:invalid "expected a cone witness" $bad)))))
