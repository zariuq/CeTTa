; Observations at a common stage, including different presentations of
; the same term. A positive image claim concerns exactly the reached stage.
;
;   (observe declared step LEFT RIGHT)
;   (observe compatible reach LEFT RIGHT)
;   (cover declared presentation ORIGIN (points (point SORT TERM) ...))
;
; LEFT and RIGHT are (at STAGE SORT TERM). The observer can request
; same, conversion, step, reach, modulo or behavior. Reach is a finite
; sequence of primitive moves, with equality of endpoints as the empty
; case. Modulo also permits a final change of representative.
!(import! &self "tcalc_gslt_behavior.metta")

(= (view:frames $frames)
   (or (== $frames declared) (== $frames compatible)))

(= (view:mode $mode)
   (gslt:member $mode (gslt:tuple-list (same conversion step reach modulo behavior))))

(= (view:theory declared $program) $program)
(= (view:theory compatible $program) (AllPlaces $program))

(= (view:prove $frames $program $profile $direction $sort $a $b)
   (let* (($body (prove $sort $a $direction $b))
          ($goal (view:wrap $frames $direction $body))
          ($done (view:status $frames $direction)))
     (case (gslt:run-stage-goal $program $goal $profile)
       ((($witness ($done proved (work $_))) (Ok $witness))
        ((($done refused (work $_))) absent)
        ((($done unfinished (work $_))) (TransportPending observation $goal))
        ((($done undecided (work $_))) (TransportPending observation (undecided $goal)))
        ($other (TransportPending outcome $other))))))

(: view:read (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (view:read $frames $program $profile $direction $sort $a $b $witness)
   (let* (($body (prove $sort $a $direction $b $witness))
          ($goal (view:wrap $frames $direction $body))
          ($done (view:status $frames $direction)))
     (case (gslt:run-stage-goal $program (check-proof $goal) $profile)
       (((($done checked (work $_))) (Ok))
        ($other (gslt:replay-failure observation $goal "the evidence does not establish this observation" $other))))))

; A nonempty run is one proper step followed by a path modulo equations.
; The last conversion is absorbed by the last proper step.
(= (view:after-step $frames $program $profile $out $last $edges $miss)
   (case $edges
     (((LCons (outgoing complete (work $_)) LNil) $miss)
      ((LCons (outgoing unfinished (work $_)) LNil) (TransportPending outgoing $last))
      ((LCons (edge (prove $sort $first ~> $mid $step)) $rest)
       (let* (($type (gslt:reached-sort $sort))
              ($pair (gslt:probe-path-sort $type $out)))
         (case (view:prove $frames $program $profile ~>* $pair $mid $last)
           (((Ok $tail) (Ok (through-step $type $mid $step $tail)))
            (absent (view:after-step $frames $program $profile $out $last $rest $miss))
            ($pending (view:after-step $frames $program $profile $out $last $rest $pending))))))
      ($bad (TransportPending outgoing $bad)))))

(= (view:observe $frames $mode $lang $program $profile $budget $sort $a $b)
   (let* (((Pair $in $out) (gslt:path-sorts $sort))
          ($same (and (== $in $out) (gslt:alpha-eq $a $b))))
     (case $mode
       ((same (if $same (Ok reflexive) absent))
        (conversion (if (== $in $out) (view:prove $frames $program $profile = $in $a $b) absent))
        (step (view:prove $frames $program $profile ~> $sort $a $b))
        (modulo (view:prove $frames $program $profile ~>* $sort $a $b))
        (reach
         (if $same (Ok reflexive)
             (view:after-step $frames $program $profile $out $b
               (bs:outgoing (view:theory $frames $program) $profile (point $in $a)) absent)))
        (behavior
         (let* (($root (pair (point $in $a) (point $out $b)))
                ($proof (if (== $frames declared) (bs:compare $lang $program $profile $budget $root)
                       (bs:concrete (AllPlaces $program) $profile $budget $root))))
           (case $proof
             ((distinct absent)
              (none (TransportPending behavior $root))
              ($relation (Ok $relation))))))))))

(: view:verify (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (view:verify $frames $mode $lang $program $profile $sort $a $b $proof)
   (let* (((Pair $in $out) (gslt:path-sorts $sort))
          ($bad (gslt:refused "the evidence has a different observation" $mode)))
     (case $mode
       ((same (if (and (and (== $in $out) (== $proof reflexive)) (gslt:alpha-eq $a $b)) (Ok) $bad))
        (conversion (if (== $in $out) (view:read $frames $program $profile = $in $a $b $proof) $bad))
        (step (view:read $frames $program $profile ~> $sort $a $b $proof))
        (modulo (view:read $frames $program $profile ~>* $sort $a $b $proof))
        (reach
         (case $proof
           ((reflexive (if (and (== $in $out) (gslt:alpha-eq $a $b)) (Ok) $bad))
            ((through-step $type $mid $step $tail)
             (let* (($first (gslt:probe-path-sort $in $type))
                    ($last (gslt:probe-path-sort $type $out)))
               (case (view:read $frames $program $profile ~> $first $a $mid $step)
                 (((Ok) (view:read $frames $program $profile ~>* $last $mid $b $tail))
                  ($other $other)))))
            ($other $bad))))
        (behavior
         (let $root (pair (point $in $a) (point $out $b))
           (if (== $frames declared) (bs:read $lang $program $profile $root $proof)
               (case $proof
                 (((bisimulation $pairs)
                   (bs:replay (AllPlaces $program) $root $profile (gslt:tuple-list $pairs)))
                  ($other $bad))))))))))


; A cover is a statement on an explicitly named closed region. The
; source graph must contain every successor of every named point. For
; each point the complete set of target successors must be exactly the
; image of the source successors. Identification of points is allowed.
(= (view:points $program $profile LNil $seen)
   (if (== $seen LNil) (gslt:refused "a covering region needs a point" $seen)
       (Ok (gslt:reverse $seen))))
(= (view:points $program $profile (LCons $point $rest) $seen)
   (case $point
     (((point $sort $term)
       (case (bs:form $program $profile $point)
         (((Ok $value)
           (if (gslt:member $value $seen) (gslt:refused "a region repeats a point" $value)
               (view:points $program $profile $rest (LCons $value $seen))))
          ($bad $bad))))
      ($bad (gslt:refused "a region needs typed points" $bad)))))

(= (view:advance $map $destination $profile LNil) (Ok LNil))
(= (view:advance $map $destination $profile (LCons (point $sort $x) $rest))
   (case (gslt:carry-probe-point $map $sort $x $destination $profile)
     (((Ok (StagePoint $_ (Object $type) $y))
       (case (view:advance $map $destination $profile $rest)
         (((Ok $more) (Ok (LCons (point $type $y) $more)))
          ($bad $bad))))
      ($bad $bad))))

; Use the same typed operation images and provider checks as a single point.
(= (view:region (StageProgram $stage (Presented $_ $lang $_) $text) LNil $points $library $profile)
   (Ok $stage $lang $text $points))
(= (view:region (StageProgram $stage $origin $text) (LCons $hop $tail) $points $library $profile)
   (case (gslt:route-arrow $stage $hop $library)
     (((Ok $dest $written)
       (case (gslt:checked-arrow (StageProgram $stage $origin $text) $dest $written $library $profile)
         (((Ok $map $destination)
           (case (view:advance $map $destination $profile $points)
             (((Ok $images) (view:region $destination $tail $images $library $profile))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (view:zip LNil LNil) LNil)
(= (view:zip (LCons $x $xs) (LCons $y $ys))
   (LCons ($x $y) (view:zip $xs $ys)))

(= (view:related $map LNil) LNil)
(= (view:related $map (LCons $x $xs))
   (let (some $y) (gslt:lookup-type $map $x)
     (LCons $y (view:related $map $xs))))

(= (view:cover-check $program $eq-free $profile $x $y $images $ys)
   (if (gslt:all-member $images $ys)
       (if (gslt:all-member $ys $images)
           (Ok)
           (if $eq-free
               (gslt:refused "a target successor at this image has no source lift" $y)
               (bs:eq-all-member $program $profile $ys $images
                 "a target successor at this image has no source lift" $y)))
       (if $eq-free
           (gslt:refused "a source step does not map to a single target step" $x)
           (case (bs:eq-all-member $program $profile $images $ys
                   "a source step does not map to a single target step" $x)
             (((Ok) (bs:eq-all-member $program $profile $ys $images
                      "a target successor at this image has no source lift" $y))
              ($bad $bad))))))

(= (view:cover $program $eq-free $profile $map LNil) (Ok LNil))
(= (view:cover $program $eq-free $profile $map (LCons ($x $xs) $rest))
   (let* (((some $y) (gslt:lookup-type $map $x))
          ($images (view:related $map $xs)))
     (case (bs:moves $program $profile $y)
       (((Ok $ys)
         (case (view:cover-check $program $eq-free $profile $x $y $images $ys)
           (((Ok)
             (case (view:cover $program $eq-free $profile $map $rest)
               (((Ok $more)
                 (Ok (LCons (at-image $x $y
                   (successors (gslt:list-to-tuple $xs)) (images (gslt:list-to-tuple $images))
                   (successors (gslt:list-to-tuple $ys))) $more)))
                ($bad $bad))))
            ($bad $bad))))
        (pending (TransportPending outgoing $y))
        ($bad (gslt:refused "the target successor listing failed" $y))))))

(= (view:pointwise $frames (StageProgram $origin $data $text) $from $to $scope $tip $route $library $profile)
   (let $program (StageProgram $origin $data $text)
     (case (view:points $program $from $scope LNil)
       (((Ok $domain)
         (case (bs:graph (view:theory $frames $text) $from $domain $domain LNil)
           (((Ok $source)
             (case (view:region $program $route $domain $library (gslt:route-profile $to))
               (((Ok $stage $after-lang $after $targets)
                 (if (== $stage $tip)
                     (case (view:cover (view:theory $frames $after) (bs:equation-free $after-lang)
                             $to (view:zip $domain $targets) (gslt:reverse $source))
                       (((Ok $table) (Ok (closed-region $frames $profile $tip (gslt:list-to-tuple $table))))
                        ($bad $bad)))
                     (gslt:refused "the covering route has a different destination" $stage)))
                ($bad $bad))))
            ($bad $bad))))
        ($bad $bad)))))

(= (view:closed $frames $reading $origin $points (visit $tip $via) $library $work $profile)
   (case (Pair (ind:fields points $points) (gslt:stage-work (work $work (internal $reading))))
     (((Pair (Ok $scope) (Ok $n $policy))
       (case (gslt:compile-probe-stage $origin $library)
         (((Ok $program)
           (view:pointwise $frames $program (gslt:stage-profile $n $policy) $profile $scope $tip
             (gslt:receipt-fields via $via) $library $reading))
          ($bad $bad))))
      ((Pair (Ok $_) $bad) $bad)
      ((Pair $bad $_) $bad))))


(= (ind:goal (observe $frames $mode $left $right)) (path $left $right))
(= (ind:goal (cover $frames $reading $origin $points)) (region $origin))
(= (ind:ask (observe $frames $mode $left $right) $depth) (observe $frames $mode $left $right))
(= (ind:ask (cover $frames $reading $origin $points) $depth) (cover $frames $reading $origin $points))

(= (gslt:try-probe (observe $frames $mode $left $right) $probe $library $work)
   (let* (((Ok $n $policy) (gslt:stage-work $work))
          ($profile (gslt:stage-profile $n $policy))
          ($question (observe $frames $mode $left $right)))
     (case (gslt:prepare-stage-probe $left $right $probe $library $profile)
       (((Ok $lang (StageGoal $program (prove $type $a ~>* $b)))
         (case (view:observe $frames $mode $lang $program $profile $n $type $a $b)
           (((Ok $proof)
             (case (view:verify $frames $mode $lang $program $profile $type $a $b $proof)
               (((Ok) (Hit $question (observed $frames $mode $type $a $b $proof)))
                ($bad $bad))))
            (absent (absent-at $probe $question))
            ($bad $bad))))
        ($bad $bad)))))

(= (gslt:try-probe (cover $frames $reading $origin $points) $probe $library $work)
   (let (Ok $n $policy) (gslt:stage-work $work)
     (case (view:closed $frames $reading $origin $points $probe $library $n (gslt:stage-profile $n $policy))
       (((Ok $proof) (Hit (cover $frames $reading $origin $points) $proof))
        ($bad $bad)))))

(: view:replay (-> %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (view:replay $question $probe $certificate $library (ReadingAt $n $profile))
   (case $question
     (((observe $frames $mode $left $right)
       (case (gslt:prepare-stage-probe $left $right $probe $library $profile)
         (((Ok $lang (StageGoal $program (prove $type $a ~>* $b)))
           (case $certificate
             (((observed $cframes $cmode $ctype $ca $cb $proof)
               (if (and (and (== ($cframes $cmode $ctype) ($frames $mode $type))
                             (gslt:alpha-eq $ca $a))
                        (gslt:alpha-eq $cb $b))
                   (case (view:verify $frames $mode $lang $program $profile $type $ca $cb $proof)
                     (((Ok) (Ok $certificate)) ($bad $bad)))
                   (gslt:refused "the evidence changes the position policy, observation or endpoints" $question)))
              ($other (gslt:refused "the evidence changes the position policy, observation or endpoints" $question)))))
          ($bad $bad))))
      ((cover $frames $reading $origin $points)
       (case (view:closed $frames $reading $origin $points $probe $library $n $profile)
         (((Ok $graph)
           (if (gslt:alpha-eq $graph $certificate) (Ok $graph)
               (gslt:refused "the coverage evidence has different successors" $origin)))
          ($bad $bad))))
      ($ordinary (ind:replay $question $probe $certificate $library $profile)))))
