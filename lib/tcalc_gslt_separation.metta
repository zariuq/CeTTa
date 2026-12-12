; A finite presentation of routes can generate arbitrarily long words.
; One region follows the input by both moves and arrows. The other
; follows the target by arrows alone. A path at any common stage would
; put a point in both regions.
!(import! &self "tcalc_gslt_stage_search.metta")

(= (sep:add (StageProgram $stage (Presented $q $lang $named) $pg) $stages)
   (case (gslt:lookup-type $stages $stage)
     ((none (LCons ($stage $lang) $stages))
      ((some $old) $stages))))

(= (sep:compile LNil $stages $edges $library $profile) (Ok (Family $stages $edges)))
(= (sep:compile (LCons $decl $rest) $stages $edges $library $profile)
   (case $decl
     (((arrow $stage $hop)
       (case (gslt:route-arrow $stage $hop $library)
         (((Ok $dest $written)
           (case (gslt:compile-probe-stage $stage $library)
             (((Ok $source)
               (case (gslt:checked-arrow $source $dest $written $library $profile)
                 (((Ok $map $judgments $target)
                   (sep:compile $rest (sep:add $target (sep:add $source $stages))
                     (LCons (Bridge $stage $dest $map) $edges) $library $profile))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad (gslt:refused "expected a generating arrow" $bad)))))

; Inspect the outer constructor of an operation template under all
; its abstracted parameters. A formal or a redex at the root cannot
; be assigned a constructor by this observation.
(= (sep:template $n $body)
   (if (== $n 0) (heads:outer (point none $body))
       (case $body
         ((($binder $inner)
           (if (gslt:stage-binder-head $binder) (sep:template (- $n 1) $inner) none))
          ($other none)))))

(= (sep:image $map (head $f $n))
   (case (gslt:stage-constructor $map $f)
     ((none (head $f $n))
      ((some (Ctor $g (byname $before $after)))
       (if (== $n (gslt:length $before)) (heads:key $g $after) none))
      ((some (DerivedTemplate $arity $body))
       (if (== $n $arity) (sep:template $n $body) none))
      ($other none))))

(= (sep:carry LNil $stage $key $todo) (Ok $todo))
(= (sep:carry (LCons (Bridge $from $to $map) $rest) $stage $key $todo)
   (if (== $from $stage)
       (case (sep:image $map $key)
         (((head $g $arity)
           (sep:carry $rest $stage $key (LCons (at $to (head $g $arity)) $todo)))
          ($other none)))
       (sep:carry $rest $stage $key $todo)))

(= (sep:place $stage LNil $rest) $rest)
(= (sep:place $stage (LCons $key $keys) $rest)
   (LCons (at $stage $key) (sep:place $stage $keys $rest)))

(= (sep:neighbors (Family $stages $edges) $side (at $stage (head $f $n)))
   (case (gslt:lookup-type $stages $stage)
     (((some (language $name $types $terms $equations $rules))
       (case (gslt:rule-of $f $terms)
         (((some (grule $label $sort $params $a $r))
           (if (and (== $n (gslt:length $params)) (heads:signature $terms LNil))
               (case (if (== $side from) (heads:neighbors upper $rules $equations (head $f $n)) (Ok LNil))
                 (((Ok $may) (sep:carry $edges $stage (head $f $n) (sep:place $stage $may LNil)))
                  ($unknown none)))
               none))
          ($unknown none))))
      ($unknown none))))

(= (sep:close $family $side LNil $seen) (Ok (gslt:reverse $seen)))
(= (sep:close $family $side (LCons $point $todo) $seen)
   (if (gslt:member $point $seen) (sep:close $family $side $todo $seen)
       (case (sep:neighbors $family $side $point)
         (((Ok $next) (sep:close $family $side (gslt:append $todo $next) (LCons $point $seen)))
          ($unknown none)))))

(= (sep:apart LNil $targets) True)
(= (sep:apart (LCons $x $rest) $targets)
   (if (gslt:member $x $targets) False (sep:apart $rest $targets)))

; Replay checks the submitted sets directly. Neither their order nor
; a particular search history is required.
(= (sep:closed $family $side LNil $points) True)
(= (sep:closed $family $side (LCons $x $rest) $points)
   (case $x
     (((at $s (head $f $n))
       (case (sep:neighbors $family $side $x)
         (((Ok $next) (and (gslt:all-member $next $points) (sep:closed $family $side $rest $points)))
          ($unknown False))))
      ($other False))))

(= (sep:valid $family $x $y $inputs $targets)
   (and (and (gslt:member $x $inputs) (gslt:member $y $targets))
        (and (sep:apart $inputs $targets)
             (and (sep:closed $family from $inputs $inputs)
                  (sep:closed $family to $targets $targets)))))

(= (sep:inspect $family $x $y discover)
   (case (Pair (sep:close $family from (LCons $x LNil) LNil)
               (sep:close $family to (LCons $y LNil) LNil))
     (((Pair (Ok $inputs) (Ok $targets))
       (if (sep:valid $family $x $y $inputs $targets)
           (separation (cons-atom from (gslt:list-to-tuple $inputs))
                       (cons-atom to (gslt:list-to-tuple $targets)))
           none))
      ($other none))))

(= (sep:inspect $family $x $y (verify $proof))
   (case $proof
     (((separation $forward $images)
       (if (and (and (== (car-atom $forward) from) (== (car-atom $images) to))
                (sep:valid $family $x $y (gslt:receipt-fields from $forward) (gslt:receipt-fields to $images)))
           (paths absent)
           (gslt:refused "the proposed regions do not separate the diagram" $proof)))
      ($other (gslt:refused "expected two regions of the diagram" $other)))))

(= (sep:endpoint (StagePoint (StageProgram $s $src $pg) (Object $sort) $term))
   (at $s (heads:outer (point $sort $term))))

(= (sep:prepare $arrows $left $right $library $profile $operation)
   (case (Pair (gslt:probe-point $left $library $profile) (gslt:probe-point $right $library $profile))
     (((Pair (Ok (StagePoint $before $a $x)) (Ok (StagePoint $after $b $y)))
       (case (sep:compile $arrows (sep:add $before (sep:add $after LNil)) LNil $library $profile)
         (((Ok $family)
           (sep:inspect $family (sep:endpoint (StagePoint $before $a $x))
                        (sep:endpoint (StagePoint $after $b $y)) $operation))
          ($bad $bad))))
      ((Pair (Ok $point) $bad) $bad)
      ((Pair $bad $other) $bad))))

; A prefix of an arbitrary generator is insufficient. Supply the whole
; finite list independently at both construction and replay.
(= (gslt:finite-arrows $arrows)
   (if (and (== (get-metatype $arrows) Expression) (not (== $arrows ())))
       (== (car-atom $arrows) arrows) False))

(= (sep:query $arrows $left $right $library $work $operation)
   (if (gslt:finite-arrows $arrows)
       (case (gslt:stage-work $work)
         (((Ok $n $reading)
           (sep:prepare (gslt:receipt-fields arrows $arrows) $left $right $library
             (gslt:route-profile (gslt:stage-profile $n $reading)) $operation))
          ($bad $bad)))
       (gslt:refused "a separation needs a finite list of generators" $arrows)))

(= (gslt:separate-transform-diagram $arrows $left $right $library $work)
   (sep:query $arrows $left $right $library $work discover))

(: gslt:check-transform-diagram-separation (-> %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-diagram-separation $arrows $left $right $receipt $library $work)
   (sep:query $arrows $left $right $library $work (verify $receipt)))
