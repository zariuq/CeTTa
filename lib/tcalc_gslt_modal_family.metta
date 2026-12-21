; A signed question about the receiving stage of a family. The stage
; and every point mentioned in the formula are acted on by one route.
; Replay reconstructs that route, its coverage and its internal reading.
!(import! &self "tcalc_gslt_modal_route.metta")

(: modal-at (-> %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (modal-at $frames $point $sign $formula)
   (modal-question $frames $point $sign (quote $formula)))
(= (ind:goal (modal-question $frames (at $origin $sort $term) $sign $formula)) (region $origin))

; A fixed map specifies one reading. Refinements hold the representatives
; fixed and vary the receiving cone. An arbitrary supplier can vary both
; the receiver and the images at the same receiver, even at a single rank.
; A finite target alone cannot certify all those choices.
(= (family:scope $listing)
   (case $listing
     (((fixed $_) True)
      ((some-stage $_) stage-local)
      ((refinements $_) True)
      ((postcompose $prior $_)
       (if (ind:is-local $prior) (family:scope $prior) (Prior (family:scope $prior))))
      ($_ False))))

; A complete list of generators can certify that a visit has no
; further moves in the index. A self-loop counts as an outgoing
; arrow, even if its domain and codomain have the same declarations.
(= (family:sink $tip LNil) True)
(= (family:sink $tip (LCons $entry $rest))
   (case $entry
     (((arrow $from $_) (if (== $tip $from) False (family:sink $tip $rest)))
      ($other False))))

; Only arrows reachable from the current visit tip can appear in any
; continuation out of that tip.
(= (family:expand-reach $visited LNil $library $added) (Ok $visited $added))
(= (family:expand-reach $visited (LCons $entry $rest) $library $added)
   (case $entry
     (((arrow $from $hop)
       (if (gslt:member $from $visited)
           (case (gslt:hop-target $from $hop $library)
             (((Ok $to)
               (if (gslt:member $to $visited)
                   (family:expand-reach $visited $rest $library $added)
                   (family:expand-reach (LCons $to $visited) $rest $library True)))
              ($bad $bad)))
           (family:expand-reach $visited $rest $library $added)))
      ($other (gslt:refused "expected a generating arrow" $other)))))

(= (family:reach-closure $visited $arrows $library)
   (case (family:expand-reach $visited $arrows $library False)
     (((Ok $next True) (family:reach-closure $next $arrows $library))
      ((Ok $next False) (Ok $next))
      ($bad $bad))))

(= (family:filter-from $visited LNil) LNil)
(= (family:filter-from $visited (LCons $entry $rest))
   (case $entry
     (((arrow $from $hop)
       (if (gslt:member $from $visited)
           (LCons (arrow $from $hop) (family:filter-from $visited $rest))
           (family:filter-from $visited $rest)))
      ($_ (family:filter-from $visited $rest)))))

(= (family:reachable-arrows $tip $arrows $library)
   (case (family:reach-closure (LCons $tip LNil) $arrows $library)
     (((Ok $visited) (Ok (family:filter-from $visited $arrows)))
      ($bad $bad))))

; A later sink cannot repair missing coverage at an earlier stage.
; Take the weaker permission at each join, retaining positive branches.
(= (family:meet $before $after)
   (if (or (== $before positive) (== $after positive)) positive
       (if (and (== $before full) (== $after full)) full covered)))
(= (family:authority (Prior $prior) (then-map $first $next) $tip $library $work)
   (case (ind:tip $first)
     (((some $middle)
       (family:meet (family:authority $prior $first $middle $library $work)
                    (family:authority True $next $tip $library $work)))
      ($_ positive))))
(= (family:authority stage-local $map $tip $library $work) full)
(= (family:authority paths-only $map $tip $library $work) paths-only)
(= (family:authority False $map $tip $library $work) positive)
(= (family:authority True $map $tip $library $work)
   (case (ind:target-finite-arrows (ind:presentation (ind:codomain $map)))
     (((Ok $arrows)
       (if (family:sink $tip $arrows) full
           (case (family:reachable-arrows $tip $arrows $library)
             (((Ok $reachable)
               (case (ind:check-cover-arrows $reachable $library $work)
                 (((Ok) covered)
                  ($unproved positive))))
              ($_ positive)))))
      ($open positive))))

; A partial frontier can give a witness or counterexample. An open
; interpretation can also identify points that differ at this stage.
; Only the affected alternatives remain pending.
(= (modal:equal (Future $authority $access) $x $y)
   (case (modal:equal $access $x $y)
     (((Decision no $why) (TransportPending comparison $x))
      ($hit $hit))))
(= (modal:next (Future $authority (Access $frames $program $profile)) $point $stop $sub)
   (if (== $authority paths-only) (TransportPending proper-step-image $point)
     (let $wait (if (== $authority covered) clear (TransportPending frontier $point))
       (modal:scan (Future $authority (Access $frames $program $profile)) $stop $sub
          (bs:outgoing (view:theory $frames $program) $profile $point) LNil $wait))))

; Check the support of the proof actually submitted. A disjunction can
; have an unneeded branch that asks for a complete frontier.
(= (family:rows $authority LNil) True)
(= (family:rows $authority (LCons (at-edge $_ $p) $rest))
   (and (family:stable $authority $p) (family:rows $authority $rest)))

(: family:stable (-> %Undefined% Atom %Undefined%))
(= (family:stable $authority $evidence)
   (if (== $authority full) True
     (case (quote $evidence)
       ((top True) (bot True) (same True) ((conversion $_) True)
        ((from-both $p $q) (and (family:stable $authority $p) (family:stable $authority $q)))
        ((from-left $p) (family:stable $authority $p))
        ((from-right $p) (family:stable $authority $p))
        ((negated $p) (family:stable $authority $p))
        ((witness $_ $p) (and (not (== $authority paths-only)) (family:stable $authority $p)))
        ((counterexample $_ $p) (and (not (== $authority paths-only)) (family:stable $authority $p)))
        ((coverage $rows) (and (== $authority covered) (family:rows $authority $rows)))
        ($other False)))))

(= (family:conclude $authority $target $ctx $point $code $header $sign ask)
   (let $access (if (== $authority full) $ctx (Future $authority $ctx))
     (case (modal:answer $target $access $point $code $header ask)
       (((modal $sign $header $proof) (Ok (modal $sign $header $proof)))
        ((modal $_ $_ $_) (TransportPending sign $point))
        ($bad $bad)))))
(= (family:conclude $authority $target $ctx $point $code $header $sign (replay $receipt))
   (case (modal:answer $target $ctx $point $code $header (replay $receipt))
     (((CheckedModal $_ $sign $_ $proof)
       (if (family:stable $authority $proof)
           (Ok $receipt)
           (if (== $authority paths-only)
               (gslt:refused "the family cannot certify this modal observation" $point)
               (TransportPending modal-support $point))))
      ((CheckedModal $_ $_ $_ $_) (gslt:refused "the modal answer has the opposite sign" $sign))
      ($bad $bad))))

(= (family:arrive $basis $frames $sign $stage $path $subject $code $tip $library $profile $how)
   (case (modal:route $stage $path $library (gslt:route-profile $profile))
     (((Ok (StageProgram $tip $source $program) $moves)
       (case (Pair (modal:point $moves $subject $profile) (modal:code $moves $code $profile))
         (((Pair (Ok (point $s $x)) (Ok $formula))
           (let* (((Basis $known $map $reading $work) $basis)
                  ($authority (family:authority $known $map $tip $library $work))
                  ($header (question $frames (at $tip $s $x) $reading $formula)))
             (family:conclude $authority (StageProgram $tip $source $program)
               (Access $frames $program $profile) (point $s $x) $formula $header $sign $how)))
          ((Pair (Ok $_) $bad) $bad)
          ((Pair $bad $_) $bad))))
      ((Ok $_ $_) (gslt:refused "the modal route missed the named receiving stage" $tip))
      ($bad $bad))))

(: family:modal (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (family:modal $basis (modal-question $frames $endpoint $sign $formula) (visit $tip $via) $library $profile $how)
   (case (gslt:probe-point $endpoint $library $profile)
     (((Ok (StagePoint $stage (Object $sort) $x))
       (case (modal:formula $stage $profile $formula)
         (((Ok $code) (family:arrive $basis $frames $sign $stage (gslt:receipt-fields via $via)
                         (point $sort $x) $code $tip $library $profile $how))
          ($bad $bad))))
      ($bad $bad))))

(= (family:solve $question $depth $probe $library (Attempt $known $map $work))
   (case $question
     (((modal-question $_ $_ $_ $_)
       (let (Ok $n $reading) (gslt:stage-work $work)
         (case (family:modal (Basis $known $map $reading $work) $question $probe $library
                 (gslt:stage-profile $n $reading) ask)
           (((Ok $answer) (Hit $question $answer)) ($bad $bad)))))
      ($other (gslt:try-probe (ind:ask $question $depth) $probe $library $work)))))

(: family:replay (-> %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (family:replay $question $probe $proof $library (Attempt $known $map (ReplayAt $used $n $profile)))
   (case $question
     (((modal-question $_ $_ $_ $_)
       (if (is-ground (quote $proof))
           (let (Ok $_ $reading) (gslt:stage-work $used)
             (family:modal (Basis $known $map $reading (gslt:stage-allowance $n $reading))
                $question $probe $library $profile (replay $proof)))
           (gslt:refused "expected closed modal evidence" $question)))
      ($other (view:replay $question $probe $proof $library (ReadingAt $n $profile))))))

(= (family:push $source $hops (modal $sign (question $frames (at $source $s $x) $_ $code) $proof)
                $library $profile $reading)
   (case (gslt:compile-probe-stage $source $library)
     (((Ok $stage)
       (case (modal:route $stage $hops $library (gslt:route-profile $profile))
         (((Ok (StageProgram $tip $scope $program) $moves)
           (case (modal:deliver (StageProgram $tip $scope $program) $moves $frames $sign
                    (point $s $x) $code $proof $profile $reading)
             (((modal $sign $header $p) (Arrived $tip (modal $sign $header $p)))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))
