; Presented arrows in the index category of a diagram.
;
;   (diagram (stages A B)
;     (presented (arrows (arrow A F) (arrow A G))
;                (equations (parallel A B (word 0) (word 1))))
;     (cone B (proved (routes (word 0) (word))
;                     (proofs (edits) (edits (use 0 (word) (word)))))))
;
; The two words of each declared equation must be parallel and have
; the same action. To show a square commutes in the index category,
; explicitly replace a declared subword in either direction. A use names
; its equation, the prefix before the occurrence and the remaining suffix.
; An effective fragment can use (listed FAMILY) in place of (equations ...)
; with FAMILY n yielding (some (parallel ...)) or none.

(= (index:shape $equations $bare)
   (case (ind:shape $bare)
     (((Ok (presented $_ $_2) $_3 $_4 $_5 $_6 $_7) (gslt:invalid "a shape has one family of path equations" $bare))
      ((Ok $scope $stages $listing $edges $tip $words)
       (Ok (presented $scope $equations) $stages $listing $edges $tip $words))
      ($bad $bad))))

(= (index:read-word $listing $start $word $library $profile)
   (case (ind:word $listing $start $word $library)
     (((Ok $via)
       (case (ind:action $start $via $library $profile)
         (((Ok (StageProgram $end $_ $pg) $action) (Ok $end $action $via $pg))
          ($bad $bad))))
      ($bad $bad))))

(= (index:interpret $use $listing $law $library $profile)
   (case $law
     (((parallel $start $end $first $second)
       (case (Pair (index:read-word $listing $start $first $library $profile)
                   (index:read-word $listing $start $second $library $profile))
         (((Pair (Ok $a $left $u $pg) (Ok $b $right $v $text))
           (if (and (gslt:same $a $end) (gslt:same $b $end))
               (case (square:check $use $start $u $v $end $left $right $library $profile $law)
                 (((Ok) (Ok (Parallel $start $end (gslt:receipt-fields word $first) (gslt:receipt-fields word $second))))
                  ((TransportPending $why $where) (TransportPending $why $where))
                  ($_ (gslt:invalid "the actions disagree on a declared path equation" $law))))
               (gslt:invalid "both sides must reach the declared endpoint" $law)))
          ((Pair (Ok $_4 $_5 $_6 $_7) $bad) $bad)
          ((Pair $bad $_3) $bad))))
      ($other (gslt:invalid "expected a pair of parallel paths" $law)))))

(= (index:declarations $use $listing LNil $library $profile) (Ok LNil))
(= (index:declarations $use $listing (LCons $law $rest) $library $profile)
   (case (index:interpret $use $listing $law $library $profile)
     (((Ok $pair)
       (case (index:declarations $use $listing $rest $library $profile)
         (((Ok $tail) (Ok (LCons $pair $tail))) ($bad $bad))))
      ($bad $bad))))

; A representative out of a fragment only needs the selected legs.
; Its source equations still have to be valid on their interpretations.
(= (index:support $shape $library $profile)
   (let $support (ind:support $shape)
     (case $support
       (((Support (presented $scope $equations) $objects $listing $edges)
         (case (index:read strict $scope $objects $listing $equations $library $profile)
           (((Ok $_) $support) ($bad $bad))))
        ($plain $plain)))))

(= (index:within $scope $objects LNil) True)
(= (index:within $scope $objects (LCons (Parallel $start $end $_ $_2) $rest))
   (and (or (not (== $scope finite)) (and (gslt:member $start $objects) (gslt:member $end $objects)))
        (index:within $scope $objects $rest)))

(= (index:fixed $use $scope $objects $listing $decls $library $profile)
   (case (index:declarations $use $listing $decls $library $profile)
     (((Ok $pairs)
       (if (index:within $scope $objects $pairs)
           (Ok $pairs)
           (gslt:invalid "a path equation mentions a stage outside the finite diagram" $decls)))
      ($bad $bad))))

(= (index:read $use $scope $objects $listing $equations $library $profile)
   (case (Pair $scope $equations)
     (((Pair (fragment $_) (listed $supply)) (Ok (Offered $supply $profile $use)))
      ($other
       (case (ind:fields equations $equations)
         (((Ok $decls) (index:fixed $use $scope $objects $listing $decls $library $profile))
          ($bad $bad)))))))

(= (index:relation $listing $laws $n $library)
   (case $laws
     (((Offered $supply $profile $use)
       (case (collapse (gslt:stage-probes-at $supply $n))
         ((((some $law)) (index:interpret $use $listing $law $library $profile))
          ($other (gslt:invalid "an equation number must identify a single declared pair" $n)))))
      ($fixed
       (case (gslt:nth $fixed $n)
         (((some $pair) (Ok $pair))
          (none (gslt:invalid "the indicated path equation is undeclared" $n))))))))

; A textual subword match alone is insufficient for insertions. An
; identity word at one object may also be empty at every other object.
(= (index:replace $listing $origin $word $pre $post (Parallel $src $dst $l $r) $library)
   (case (Pair (gslt:listed-route $listing $origin $pre LNil $library)
               (gslt:listed-route $listing $dst $post LNil $library))
     (((Pair (Ok $middle $_) (Ok $end $_2))
       (if (gslt:same $middle $src)
           (let* (($left (gslt:append $pre (gslt:append $l $post)))
                  ($right (gslt:append $pre (gslt:append $r $post))))
             (if (gslt:same $word $left) (Ok $right)
                 (if (gslt:same $word $right) (Ok $left)
                     (gslt:invalid "the given path has no such occurrence" $word))))
           (gslt:invalid "the selected occurrence starts at a different stage" $middle)))
      ($other (gslt:invalid "the context of the path equation does not compose" ($pre $post))))))

(= (index:change $listing $laws $origin $word $use $library)
   (case $use
     (((use $n $prefix $suffix)
       (case (Pair (ind:fields word $prefix) (ind:fields word $suffix))
         (((Pair (Ok $pre) (Ok $post))
           (if (and (gslt:stage-search-natural $n) (and (ind:naturals $pre) (ind:naturals $post)))
               (case (index:relation $listing $laws $n $library)
                 (((Ok $pair) (index:replace $listing $origin $word $pre $post $pair $library))
                  ($bad $bad)))
               (gslt:invalid "path proofs use natural indices" $use)))
          ($other (gslt:invalid "expected a prefix and suffix" $use)))))
      ($other (gslt:invalid "expected a path equation and its occurrence" $use)))))

(= (index:edits $listing $laws $origin $word LNil $end $library)
   (if (gslt:same $word $end) (Ok)
       (gslt:invalid "the equations do not establish the required route" ($word $end))))
(= (index:edits $listing $laws $origin $word (LCons $use $tail) $end $library)
   (case (index:change $listing $laws $origin $word $use $library)
     (((Ok $next) (index:edits $listing $laws $origin $next $tail $end $library))
      ($bad $bad))))

(= (index:pairs LNil LNil) LNil)
(= (index:pairs (LCons $stage $rest) (LCons $word $more))
   (LCons ($stage (gslt:receipt-fields word $word)) (index:pairs $rest $more)))

(= (index:indices finite $edges) (gslt:range-from 0 (gslt:length $edges)))
(= (index:indices (fragment $indices) $edges) (gslt:receipt-fields indices $indices))

(= (index:squares $listing $laws $routes LNil LNil LNil $library) (Ok))
(= (index:squares $listing $laws $routes (LCons $n $ns)
     (LCons (arrow $from $hop) $rest) (LCons $proof $proofs) $library)
   (case (gslt:hop-target $from $hop $library)
     (((Ok $to)
       (let* (((some $direct) (gslt:lookup-type $routes $from))
              ((some $through) (gslt:lookup-type $routes $to)))
         (case (ind:fields edits $proof)
           (((Ok $uses)
             (case (index:edits $listing $laws $from (LCons $n $through) $uses $direct $library)
               (((Ok) (index:squares $listing $laws $routes $ns $rest $proofs $library))
                ($bad $bad))))
            ($bad $bad)))))
      ($bad $bad))))

(= (index:verify $use $scope $equations $stages $listing $edges $tip $certificate $library $profile)
   (case $certificate
     (((proved $words $witnesses)
       (case (ind:fields proofs $witnesses)
         (((Ok $proofs)
           (if (== (gslt:length $edges) (gslt:length $proofs))
               (case (ind:plain-diagram $use (Ok $scope $stages $listing $edges $tip $words) $library $profile)
                 (((Cocone $_ $_2 $objects $_3 $legs)
                   (case (index:read (square:purpose $use $edges) $scope $objects $listing $equations $library $profile)
                     (((Ok $laws)
                       (let* (($routes (index:pairs $objects (gslt:receipt-fields routes $words)))
                              ($indices (index:indices $scope $edges)))
                         (case (index:squares $listing $laws $routes $indices $edges $proofs $library)
                           (((Ok) (Cocone (proved-index $scope) $tip $objects $edges $legs))
                            ($bad $bad)))))
                      ($bad $bad))))
                  ($bad $bad)))
               (gslt:invalid "the cone needs one route equality per generator" $witnesses)))
          ($bad $bad))))
      ($other (gslt:invalid "the cone needs explicit equations for its routes" $certificate)))))

; Enumerate all finite lists of edits, independently for each generator.
; The diagonal stage search increases both candidate size and replay work.
(= (index:word $code)
   (gslt:tagged word (gslt:route-word-at $code)))
(= (index:uses LNil) LNil)
(= (index:uses (LCons $code $rest))
   (let* (((Pair $n $context) (gslt:route-pair-at $code 0))
          ((Pair $pre $post) (gslt:route-pair-at $context 0)))
     (LCons (use $n (index:word $pre) (index:word $post)) (index:uses $rest))))
(= (index:proofs LNil $rank) LNil)
(= (index:proofs (LCons $edge $rest) $rank)
   (let* (((Pair $first $tail) (ind:rank-pair $rest $rank))
          ($edits (index:uses (gslt:route-word-at $first))))
     (LCons (gslt:tagged edits $edits) (index:proofs $rest $tail))))

(= (index:propose $scope $objects $listing $edges $rank $library)
   (case $scope
     (((presented $_ $_2)
       (let (Pair $words $edits) (gslt:route-pair-at $rank 0)
         (case (ind:candidate $listing $objects $words none LNil $library)
           (((some (cone $tip $routes))
             (let $proofs (gslt:tagged proofs (index:proofs $edges $edits))
               (some (cone $tip (proved $routes $proofs)))))
            ($bad $bad)))))
      ($plain (ind:candidate $listing $objects $rank none LNil $library)))))
