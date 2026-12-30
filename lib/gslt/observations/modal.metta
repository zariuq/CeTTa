; Read formulas as syntax. In particular and, or and not are data.
; Validate the entire formula, including unused branches of a proof.
(: modal:formula (-> %Undefined% %Undefined% Atom %Undefined%))
(= (modal:formula $stage $profile $f)
   (case (gslt:as-data $f)
     (((quote $held) (modal:formula $stage $profile $held))
      (top (Ok MTop))
      (bot (Ok MBot))
      (($op $x)
       (case (gslt:as-data $op)
         ((is (modal:literal $stage $profile $x))
          (not (modal:unary MNeg (modal:formula $stage $profile $x)))
          (dia (modal:unary MDia (modal:formula $stage $profile $x)))
          (box (modal:unary MBox (modal:formula $stage $profile $x)))
          ($bad (gslt:invalid "unknown unary modality" (repr $bad))))))
      (($op $x $y)
       (case (gslt:as-data $op)
         ((and (modal:binary no (modal:formula $stage $profile $x) (modal:formula $stage $profile $y)))
          (or (modal:binary yes (modal:formula $stage $profile $x) (modal:formula $stage $profile $y)))
          ($bad (gslt:invalid "unknown binary connective" (repr $bad))))))
      ($bad (gslt:invalid "malformed modal formula" (repr $bad))))))

; A formula is checked before it is read. Its connectives and, or and not
; are operations of HE, so the check follows them, and no other part of
; the formula may hold a call.
(: modal:closed-formula (-> Atom Bool))
(= (modal:closed-formula $f)
   (if (gslt:closed-fields $f) (modal:without-calls $f) False))
(: modal:without-calls (-> Atom Bool))
(= (modal:without-calls $f)
   (case (gslt:as-data $f)
     (((quote $held) (modal:without-calls $held))
      (($op $x)
       (case (gslt:as-data $op)
         ((not (modal:without-calls $x))
          (dia (modal:without-calls $x))
          (box (modal:without-calls $x))
          ($_ (gslt:closed-data $f)))))
      (($op $x $y)
       (case (gslt:as-data $op)
         ((and (and (modal:without-calls $x) (modal:without-calls $y)))
          (or (and (modal:without-calls $x) (modal:without-calls $y)))
          ($_ (gslt:closed-data $f)))))
      ($_ (gslt:closed-data $f)))))

(: modal:literal (-> %Undefined% %Undefined% Atom %Undefined%))
(= (modal:literal $stage $profile $x)
   (case (gslt:as-data $x)
     (((point $sort $term)
       (case (gslt:form-probe-point $stage (gslt:as-data $sort) (gslt:as-data $term) $profile)
         (((Ok (StagePoint $_ (Object $s) $v)) (Ok (MIs (point $s $v))))
          ($bad $bad))))
      ($bad (gslt:invalid "is expects a typed point" (repr $bad))))))
(= (modal:unary $tag $parsed)
   (case $parsed (((Ok $p) (Ok ($tag $p))) ($bad $bad))))
(= (modal:binary $stop $a $b)
   (case (Pair $a $b)
     (((Pair (Ok $p) (Ok $q)) (Ok (MBinary $stop $p $q)))
      ((Pair (gslt:invalid $why $where) $_) (gslt:invalid $why $where))
      ((Pair $_2 (gslt:invalid $why $where)) (gslt:invalid $why $where))
      ((Pair (Ok $_3) $bad) $bad)
      ((Pair $bad $_4) $bad))))

(= (modal:flip yes) no)
(= (modal:flip no) yes)
(= (modal:choice yes) witness)
(= (modal:choice no) counterexample)

; Both endpoints have been formed. A syntactic hit needs no search.
(= (modal:equal (Access $frames $program $profile) (point $s $x) (point $t $y))
   (if (gslt:same $s $t)
       (if (gslt:alpha-eq $x $y) (Decision yes same)
           (case (view:prove $frames $program $profile = $s $x $y)
             (((Ok $proof) (Decision yes (conversion $proof)))
              (absent (Decision no separated))
              ($bad $bad))))
       (Decision no different-sort)))

(= (modal:decide $ctx $point MTop) (Decision yes top))
(= (modal:decide $ctx $point MBot) (Decision no bot))
(= (modal:decide $ctx $point (MIs $target)) (modal:equal $ctx $point $target))
(= (modal:decide $ctx $point (MNeg $sub))
   (case (modal:decide $ctx $point $sub)
     (((Decision $s $proof) (Decision (modal:flip $s) (negated $proof)))
      ($bad $bad))))
(= (modal:decide $ctx $point (MBinary $stop $a $b))
   (case (modal:decide $ctx $point $a)
     (((Decision $stop $p) (Decision $stop (from-left $p)))
      ((gslt:invalid $why $where) (gslt:invalid $why $where))
      ($left
       (case (modal:decide $ctx $point $b)
         (((Decision $stop $q) (Decision $stop (from-right $q)))
          ((Decision $s $q)
           (case $left (((Decision $s $p) (Decision $s (from-both $p $q))) ($bad $bad))))
          ($bad $bad)))))))
(= (modal:decide $ctx $point (MDia $sub)) (modal:next $ctx $point yes $sub))
(= (modal:decide $ctx $point (MBox $sub)) (modal:next $ctx $point no $sub))

; A literal test can supply the missing endpoint to a premise call.
; Success gives a witness or a counterexample. Every other outcome
; leaves the full search available, including equivalent endpoints.
(= (modal:target $sign $code)
   (case $code
     (((MIs $point) (if (== $sign yes) (Target $point same) none))
      ((MNeg $sub)
       (case (modal:target (modal:flip $sign) $sub)
         (((Target $point $proof) (Target $point (negated $proof)))
          (none none))))
      ($other none))))

(= (modal:next (Access $frames $program $profile) (point $s $x) $stop $sub)
   (let $found
     (case (modal:target $stop $sub)
       (((Target (point $t $y) $child)
         (let $types (gslt:probe-path-sort $s $t)
           (case (view:prove $frames $program $profile ~> $types $x $y)
             (((Ok $w) (let $tag (modal:choice $stop)
                         (Decision $stop ($tag (prove $types $x ~> $y $w) $child))))
              ($other none)))))
        (none none)))
     (if (== $found none)
         (modal:scan (Access $frames $program $profile) $stop $sub
           (bs:outgoing (view:theory $frames $program) $profile (point $s $x)) LNil clear)
         $found)))

; Preserve the original witness, including sort change, conversions
; and premise uses. A pending child must not hide a later decisive edge.
(= (modal:scan $ctx $stop $sub $edges $seen $wait)
   (case $edges
     (((LCons (edge (prove $types $x ~> $y $w)) $rest)
       (let $claim (prove $types $x ~> $y $w)
         (case (modal:decide $ctx (point (gslt:reached-sort $types) $y) $sub)
           (((Decision $stop $p) (let $tag (modal:choice $stop) (Decision $stop ($tag $claim $p))))
            ((Decision $_ $p) (modal:scan $ctx $stop $sub $rest (LCons (at-edge $claim $p) $seen) $wait))
            ((TransportPending $why $at)
             (modal:scan $ctx $stop $sub $rest $seen (TransportPending $why $at)))
            ($bad $bad)))))
      ((LCons (outgoing complete (work $_2)) LNil)
       (if (== $wait clear)
           (Decision (modal:flip $stop) (coverage (gslt:reverse $seen))) $wait))
      ((LCons (outgoing unfinished (work $n)) LNil) (TransportPending outgoing (work $n)))
      ((LCons (outgoing undecided (work $n)) LNil) (TransportPending outgoing (undecided (work $n))))
      ($bad (gslt:invalid "invalid outgoing frontier" $bad)))))

; Replay the supplied branch. No successful edge or counterexample needs
; to be rediscovered by exhaustively enumerating the state.
(= (modal:invalid) (gslt:invalid "invalid modal evidence" proof))
(: modal:edge (-> %Undefined% %Undefined% Atom %Undefined%))
(= (modal:edge (Access $frames $program $profile) (point $sort $source) $claim)
   (case (gslt:as-data $claim)
     (((prove $types $x ~> $y $w)
       (let (Pair $in $out) (gslt:path-sorts $types)
         (if (and (gslt:same $sort $in) (gslt:alpha-eq $source $x))
             (case (view:read $frames $program $profile ~> $types $x $y $w)
               (((Ok) (Ok (point $out $y)))
                ($bad $bad)))
             (modal:invalid))))
      ($bad (modal:invalid)))))

; A modal continuation is invariant under the stage equations. A
; different spelling can use a checked row only through typed conversion.
; One undecided comparison need not hide a later successful conversion.
(= (modal:representative $ctx $target LNil $miss) $miss)
(= (modal:representative $ctx $target (LCons $point $rest) $miss)
   (case (modal:equal $ctx $target $point)
     (((Decision yes $_) (Ok))
      ((Decision no $_2) (modal:representative $ctx $target $rest $miss))
      ((TransportPending $why $where)
       (modal:representative $ctx $target $rest (TransportPending $why $where)))
      ($bad $bad))))

(= (modal:remaining $ctx LNil $checked) (Ok))
(= (modal:remaining $ctx (LCons $target $tail) $checked)
   (case (modal:representative $ctx $target $checked (modal:invalid))
     (((Ok) (modal:remaining $ctx $tail $checked))
      ($bad $bad))))

; Consume each named target once. Only after every submitted edge
; and child has replayed may the other targets use those representatives.
(: modal:cover (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined%))
(= (modal:cover $ctx $point $sub $sign $targets $rows $checked)
   (case (gslt:as-data $rows)
     ((LNil (modal:remaining $ctx $targets $checked))
      ((LCons (at-edge $claim $proof) $rest)
       (case (modal:edge $ctx $point $claim)
         (((Ok $next)
           (let $key (gslt:alpha-canon LNil $next)
             (if (gslt:member $key $targets)
                 (case (modal:verify $ctx $next $sub $sign $proof)
                   (((Ok) (modal:cover $ctx $point $sub $sign (gslt:remove-name $key $targets) $rest
                                       (LCons $next $checked)))
                    ($bad $bad)))
                 (modal:invalid))))
          ($bad $bad))))
      ($bad (modal:invalid)))))

(: modal:verify-next (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (modal:verify-next (Access $frames $program $profile) $point $stop $sub $sign $proof)
   (let $ctx (Access $frames $program $profile)
     (if (gslt:same $stop $sign)
         (let $tag (modal:choice $stop)
           (case (gslt:as-data $proof)
             ((($tag $claim $child)
               (case (modal:edge $ctx $point $claim)
                 (((Ok $next) (modal:verify $ctx $next $sub $sign $child))
                  ($bad $bad))))
              ($bad (modal:invalid)))))
         (case (gslt:as-data $proof)
           (((coverage $rows)
             (case (bs:moves (view:theory $frames $program) $profile $point)
               (((Ok $targets) (modal:cover $ctx $point $sub $sign
                                 (gslt:alpha-canon-list LNil $targets) $rows LNil))
                (pending (TransportPending coverage $point))
                ($bad (modal:invalid)))))
            ($bad (modal:invalid)))))))

(: modal:verify-atom (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (modal:verify-atom (Access $frames $program $profile) (point $s $x) $code $sign $proof)
   (case (gslt:as-data $proof)
     (((conversion $w)
       (case $code
         (((MIs (point $s $y))
           (if (and (== $sign yes) (not (gslt:alpha-eq $x $y)))
               (view:read $frames $program $profile = $s $x $y $w)
               (modal:invalid)))
          ($bad (modal:invalid)))))
      ($other
       (case (modal:decide (Access $frames $program $profile) (point $s $x) $code)
         (((Decision $s1 $p)
           (if (and (gslt:same $s1 $sign) (gslt:same $p (gslt:as-data $proof))) (Ok) (modal:invalid)))
          ($bad $bad)))))))

(: modal:verify (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (modal:verify $ctx $point $code $sign $proof)
   (case $code
     (((MDia $sub) (modal:verify-next $ctx $point yes $sub $sign $proof))
      ((MBox $sub) (modal:verify-next $ctx $point no $sub $sign $proof))
      ((MNeg $sub)
       (case (gslt:as-data $proof)
         (((negated $p) (modal:verify $ctx $point $sub (modal:flip $sign) $p))
          ($bad (modal:invalid)))))
      ((MBinary $stop $a $b)
       (if (gslt:same $sign $stop)
           (case (gslt:as-data $proof)
             (((from-left $p) (modal:verify $ctx $point $a $sign $p))
              ((from-right $p) (modal:verify $ctx $point $b $sign $p))
              ($bad (modal:invalid))))
           (case (gslt:as-data $proof)
             (((from-both $p $q)
               (case (modal:verify $ctx $point $a $sign $p)
                 (((Ok) (modal:verify $ctx $point $b $sign $q))
                  ($bad $bad))))
              ($bad (modal:invalid))))))
      ($atom (modal:verify-atom $ctx $point $atom $sign $proof)))))

; The receiver chooses the point, formula, frame policy, relation
; environment and internal reading again. The work bound can change.
; The choice of stage, provider environment, reading and sort is exact.
; The two terms in a literal may use different local binder names.
(: modal:matches (-> Atom %Undefined% %Undefined%))
(= (modal:matches $original (question $frames (at $stage $sort $x) $reading $code))
   (case (gslt:as-data $original)
     (((question $frames (at $stage $sort $y) $reading $old)
       (and (gslt:alpha-eq $x (gslt:as-data $y)) (gslt:alpha-eq $code (gslt:as-data $old))))
      ($bad False))))

(: modal:answer (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (modal:answer $visited $ctx $point $code $header $mode)
   (case (gslt:as-data $mode)
     (((weighted $limit $policy $op) (mass:start $visited $ctx $point $code $header $limit $policy $op))
      (ask
       (case (modal:decide $ctx $point $code)
         (((Decision $sign $p) (modal $sign $header $p))
          ($bad $bad))))
      ((replay (modal $sign $original $p))
       (if (and (modal:matches $original $header) (or (== (gslt:as-data $sign) yes) (== (gslt:as-data $sign) no)))
           (case (modal:verify $ctx $point $code $sign $p)
             (((Ok) (CheckedModal $visited $sign $header $p))
              ($bad $bad)))
           (modal:invalid)))
      ($bad (modal:invalid)))))

(: modal:start (-> %Undefined% Atom Atom %Undefined% %Undefined% Atom %Undefined%))
(= (modal:start $policy $endpoint $formula $library $work $mode)
   (case $policy
     (((receipts $f) (modal:start-in indexed $f $endpoint $formula $library $work $mode))
      ($f (modal:start-in points $f $endpoint $formula $library $work $mode)))))

; The caller selects the reader. A supplied receipt cannot change it.
(: modal:start-in (-> %Undefined% %Undefined% Atom Atom %Undefined% %Undefined% Atom %Undefined%))
(= (modal:start-in $reader $frames $endpoint $formula $library $work $mode)
   (if (not (view:frames $frames)) (gslt:invalid "unknown frame policy" $frames)
       (if (not (and (modal:closed-formula $formula) (gslt:closed-data $mode)))
           (gslt:invalid "expected a closed modal query and receipt" ground)
           (case (gslt:stage-work $work)
             (((Ok $n $reading)
               ; Counting needs every derivation, including two proofs
               ; of the same edge. Select that reader on replay too.
               (let* (($profile (gslt:stage-profile $n $reading))
                      ($format (case (gslt:as-data $mode) (((weighted $_ $_1 $_2) indexed) ($other $reader)))))
                 (case (gslt:probe-point-in $format (gslt:given-data $endpoint) $library $profile)
                   (((Ok (StagePoint (StageProgram $stage $source $program) (Object $s) $x))
                     (case (modal:formula (StageProgram $stage $source $program) $profile $formula)
                       (((Ok $code)
                         (modal:answer (StageProgram $stage $source $program)
                           (Access $frames $program $profile) (point $s $x) $code
                           (question $frames (at $stage $s $x) $reading $code) $mode))
                        ($bad $bad))))
                    ($bad $bad)))))
              ($bad $bad))))))

(= (modal:result $answer)
   (case $answer
     (((TransportPending $why $detail) (modal pending $why $detail))
      ((modal $s $question $p) (modal $s $question $p))
      ((CheckedModal $_ $s $_2 $_3) (modal-checked $s))
      ((gslt:invalid $why $where) (gslt:invalid $why $where))
      ($bad (gslt:invalid "unexpected modal outcome" (repr $bad))))))

; Both deciding and replaying a closed query must give an outcome.
; A missing case in the service cannot certify a negative observation.
(= (modal:outcomes $operation $answers)
   (case $answers
     ((() (modal pending internal-gap $operation))
      (($one) $one)
      ($many (superpose $many)))))

(: gslt:observe-transform-modal (-> %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:observe-transform-modal $frames $endpoint $formula $library $work)
   (modal:outcomes observe (collapse (modal:result (modal:start $frames $endpoint $formula $library $work ask)))))

(: gslt:check-transform-modal (-> %Undefined% %Undefined% Atom Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-modal $frames $endpoint $formula $certificate $library $work)
   (modal:outcomes replay (collapse
     (modal:result (modal:start $frames $endpoint $formula $library $work (replay $certificate))))))

; Natural weights on actual derivations. The observation is anchored at
; the supplied point. The child predicate is an ordinary modal formula.
; An equation between two sources need not preserve derivation counts.
; The proof key keeps the whole claim, including the redex address,
; conversion choices and ordered premise proofs, up to binder names.

(= (mass:valid LNil $seen) True)
(= (mass:valid (LCons $entry $rest) $seen)
   (case $entry
     ((($name $w)
       (if (and (== (get-type $name) String) (gslt:stage-search-natural $w))
           (if (gslt:member $name $seen) False (mass:valid $rest (LCons $name $seen)))
           False))
      ($_ False))))

(= (mass:policy $policy)
   (case $policy
     ((unit (Ok unit))
      ($table
       (if (if (== (get-metatype $table) Expression) (not (== $table ())) False)
           (case (decons-atom $table)
             (((weights $rest)
               (let $pairs (gslt:tuple-list $rest)
                 (if (mass:valid $pairs LNil) (Ok $pairs) invalid)))
              ($_ invalid)))
           invalid)))))

(= (mass:rule LNil) none)
(= (mass:rule (LCons $part $rest))
   (case $part
     (((rewrite $name $_ $_2) (some $name))
      ((rewrite $name $_3 $_4 $_5) (some $name))
      ($_6 (mass:rule $rest)))))

(= (mass:amount $policy (prove $_ $_2 ~> $_3 $witness))
   (if (== $policy unit) (Ok 1)
       (case (mass:rule (gslt:receipt-fields witness $witness))
         (((some $label) (Ok (gslt:get-or (gslt:lookup-type $policy $label) 0)))
          (none (TransportPending rule-label $witness))))))

; A finite selection can settle a lower bound before the list closes.
; An explicit zero amount never requires a test of the destination.
(= (mass:collect $policy $stream $seen $out)
   (case $stream
     (((LCons (edge $raw) $rest)
       (let $claim (case $raw (((compatible $proof) $proof) ($plain $plain)))
         (case (mass:amount $policy $claim)
           (((Ok $w)
             (let $key (gslt:alpha-canon LNil $claim)
               (if (or (== $w 0) (gslt:member $key $seen))
                   (mass:collect $policy $rest $seen $out)
                   (mass:collect $policy $rest (LCons $key $seen) (LCons (credit $claim $w) $out)))))
            ($bad $bad)))))
      ((LCons (derivations $status $_) LNil) (mass:close $status $out))
      ((LCons (compatible-derivations $status $_2) LNil) (mass:close $status $out))
      ($_3 (TransportPending derivations $stream)))))

(= (mass:close $status $out)
   (case $status
     ((complete (Bank complete (gslt:reverse $out)))
      (unfinished (Bank open (gslt:reverse $out)))
      (undecided (Bank open (gslt:reverse $out)))
      ($_ (gslt:invalid "a weighted query needs a formed source" $status)))))

(= (mass:bank (Access $frames $program $profile) (point $sort $source) $policy)
   (let $question (view:wrap $frames ~> (derivations $sort $source))
     (mass:collect $policy (gslt:tuple-list (gslt:run-stage-goal $program $question $profile)) LNil LNil)))

; Subtract from the outstanding amount, stopping before a subtraction
; would go negative. This also avoids summing beyond the threshold.
(= (mass:owe $need $w yes) (if (>= $w $need) 0 (- $need $w)))
(= (mass:owe $need $w no) $need)

(= (mass:decide $ctx $code $need $status $rows $out)
   (if (== $need 0) (Decision yes (selection (gslt:reverse $out)))
       (case $rows
         ((LNil (if (== $status complete) (Decision no (selection (gslt:reverse $out)))
                    (TransportPending weight $need)))
          ((LCons (credit (prove $types $x ~> $y $witness) $w) $rest)
           (case (modal:decide $ctx (point (gslt:reached-sort $types) $y) $code)
             (((Decision $sign $proof)
               (let $claim (prove $types $x ~> $y $witness)
                 (mass:decide $ctx $code (mass:owe $need $w $sign) $status $rest
                   (LCons (use $claim $sign $proof) $out))))
              ((TransportPending $_ $_2) (mass:decide $ctx $code $need open $rest $out))
              ($bad $bad))))))))

; A receipt cannot set its own weights or use the same proof twice.
; Consume the native entry and replay its proof and the signed child.
(= (mass:take $key LNil $prefix) none)
(= (mass:take $key (LCons (credit $claim $w) $rest) $prefix)
   (if (gslt:same $key (gslt:alpha-canon LNil $claim))
       (Taken $claim $w (gslt:append $prefix $rest))
       (mass:take $key $rest (LCons (credit $claim $w) $prefix))))

(: mass:verify (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined%))
(= (mass:verify $ctx $point $code $need $status $rows $answer $proofs $used)
   (case (gslt:as-data $proofs)
     ((LNil
       (if (== $answer yes) (if (== $need 0) (Ok) (modal:invalid))
           (if (or (== $need 0) (not (== $rows LNil))) (modal:invalid)
               (if (== $status complete) (Ok) (TransportPending coverage $point)))))
      ((LCons (use $claim $sign $proof) $rest)
       (let $key (gslt:alpha-canon LNil (gslt:as-data $claim))
         (if (or (gslt:member $key $used) (not (or (== (gslt:as-data $sign) yes) (== (gslt:as-data $sign) no))))
             (modal:invalid)
             (case (mass:take $key $rows LNil)
               (((Taken $actual $w $remaining)
                 (case (modal:edge $ctx $point $actual)
                   (((Ok $next)
                     (case (modal:verify $ctx $next $code $sign $proof)
                       (((Ok) (mass:verify $ctx $point $code (mass:owe $need $w $sign)
                                $status $remaining $answer $rest (LCons $key $used)))
                        ($bad $bad))))
                    ($bad $bad))))
                (none (if (== $status complete) (modal:invalid) (TransportPending coverage $point))))))))
      ($_ (modal:invalid)))))

(: mass:answer (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (mass:answer $visited $ctx $point $code $header $limit $bank $mode)
   (case $bank
     (((Bank $status $rows)
       (case (gslt:as-data $mode)
         ((ask
           (case (mass:decide $ctx $code $limit $status $rows LNil)
             (((Decision $s $p) (modal $s $header $p)) ($bad $bad))))
          ((replay (modal $s $question (selection $items)))
           (if (and (modal:matches $question $header) (or (== (gslt:as-data $s) yes) (== (gslt:as-data $s) no)))
               (case (mass:verify $ctx $point $code $limit $status $rows $s $items LNil)
                 (((Ok) (CheckedModal $visited $s $header (selection $items)))
                  ($bad $bad)))
               (modal:invalid)))
          ($_ (modal:invalid)))))
      ($bad $bad))))

(: mass:start (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom Atom Atom %Undefined%))
(= (mass:start $visited $ctx $point $code (question $frames $at $reading $_) $limit $policy $mode)
   (case (mass:policy (gslt:as-data $policy))
     (((Ok $table)
       (if (gslt:stage-search-natural (gslt:as-data $limit))
           (mass:answer $visited $ctx $point $code (question $frames $at $reading (at-least $limit $policy $code))
             $limit (if (== (gslt:as-data $limit) 0) (Bank open LNil) (mass:bank $ctx $point $table)) $mode)
           (gslt:invalid "expected a natural threshold" (repr $limit))))
      ($_2 (gslt:invalid "expected unit or distinct rule names with natural weights" (repr $policy))))))

(: gslt:observe-transform-weight (-> %Undefined% %Undefined% Atom Atom Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:observe-transform-weight $frames $endpoint $limit $policy $formula $library $work)
   (modal:outcomes weight (collapse (modal:result
     (modal:start $frames $endpoint $formula $library $work (weighted $limit $policy ask))))))

(: gslt:check-transform-weight (-> %Undefined% %Undefined% Atom Atom Atom Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-weight $frames $endpoint $limit $policy $formula $receipt $library $work)
   (modal:outcomes weight (collapse (modal:result
     (modal:start $frames $endpoint $formula $library $work (weighted $limit $policy (replay $receipt)))))))
