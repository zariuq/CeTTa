; Checked future modalities of one compiled Transform stage.
; gslt:observe-transform-modal FRAMES ENDPOINT FORMULA LIBRARY WORK
; gslt:check-transform-modal FRAMES ENDPOINT FORMULA RECEIPT LIBRARY WORK
;
; ENDPOINT is (at STAGE SORT TERM), FRAMES is declared or compatible.
; WORK has the stage-search format, with one allowance per native call.
; FORMULA is top, bot, (is (point SORT TERM)), (not F), (and F G),
; (or F G), (dia F) or (box F). A decisive receipt is (modal SIGN
; QUESTION EVIDENCE). Replay checks the supplied claim in this stage.
; box is universal over outgoing edges, vacuous at a terminal. It is
; distinct from the universal predecessor box and eventual success.
; is compares formed, equally sorted points modulo declared conversion.
;
; A single witness (dia yes) or counterexample (box no) survives an
; unfinished enumeration. The other answers need every typed target.
!(import! &self "tcalc_gslt_stage_observations.metta")

; Read formulas as syntax. In particular and, or and not are data.
; Validate the entire formula, including unused branches of a proof.
(: modal:formula (-> %Undefined% %Undefined% Atom %Undefined%))
(= (modal:formula $stage $profile $f)
   (case (quote $f)
     ((top (Ok MTop))
      (bot (Ok MBot))
      (($op $x)
       (case (quote $op)
         ((is (modal:literal $stage $profile $x))
          (not (modal:unary MNeg (modal:formula $stage $profile $x)))
          (dia (modal:unary MDia (modal:formula $stage $profile $x)))
          (box (modal:unary MBox (modal:formula $stage $profile $x)))
          ($bad (gslt:refused "unknown unary modality" (repr $bad))))))
      (($op $x $y)
       (case (quote $op)
         ((and (modal:binary no (modal:formula $stage $profile $x) (modal:formula $stage $profile $y)))
          (or (modal:binary yes (modal:formula $stage $profile $x) (modal:formula $stage $profile $y)))
          ($bad (gslt:refused "unknown binary connective" (repr $bad))))))
      ($bad (gslt:refused "malformed modal formula" (repr $bad))))))

(: modal:literal (-> %Undefined% %Undefined% Atom %Undefined%))
(= (modal:literal $stage $profile $x)
   (case (quote $x)
     (((point $sort $term)
       (case (gslt:form-probe-point $stage (quote $sort) (quote $term) $profile)
         (((Ok (StagePoint $_ (Object $s) $v)) (Ok (MIs (point $s $v))))
          ($bad $bad))))
      ($bad (gslt:refused "is expects a typed point" (repr $bad))))))
(= (modal:unary $tag $parsed)
   (case $parsed (((Ok $p) (Ok ($tag $p))) ($bad $bad))))
(= (modal:binary $stop $a $b)
   (case (Pair $a $b)
     (((Pair (Ok $p) (Ok $q)) (Ok (MBinary $stop $p $q)))
      ((Pair (gslt:refused $why $where) $_) (gslt:refused $why $where))
      ((Pair $_ (gslt:refused $why $where)) (gslt:refused $why $where))
      ((Pair (Ok $_) $bad) $bad)
      ((Pair $bad $_) $bad))))

(= (modal:flip yes) no)
(= (modal:flip no) yes)
(= (modal:choice yes) witness)
(= (modal:choice no) counterexample)

; Both endpoints have been formed. A syntactic hit needs no search.
(= (modal:equal (Access $frames $program $profile) (point $s $x) (point $t $y))
   (if (== $s $t)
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
      ((gslt:refused $why $where) (gslt:refused $why $where))
      ($left
       (case (modal:decide $ctx $point $b)
         (((Decision $stop $q) (Decision $stop (from-right $q)))
          ((Decision $s $q)
           (case $left (((Decision $s $p) (Decision $s (from-both $p $q))) ($bad $bad))))
          ($bad $bad)))))))
(= (modal:decide $ctx $point (MDia $sub)) (modal:next $ctx $point yes $sub))
(= (modal:decide $ctx $point (MBox $sub)) (modal:next $ctx $point no $sub))

(= (modal:next (Access $frames $program $profile) $point $stop $sub)
   (modal:scan (Access $frames $program $profile) $stop $sub
     (bs:outgoing (view:theory $frames $program) $profile $point) LNil clear))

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
      ((LCons (outgoing complete (work $_)) LNil)
       (if (== $wait clear)
           (Decision (modal:flip $stop) (coverage (gslt:reverse $seen))) $wait))
      ((LCons (outgoing unfinished (work $n)) LNil) (TransportPending outgoing (work $n)))
      ((LCons (outgoing undecided (work $n)) LNil) (TransportPending outgoing (undecided (work $n))))
      ($bad (gslt:refused "invalid outgoing frontier" $bad)))))

; Replay the supplied branch. No successful edge or counterexample needs
; to be rediscovered by exhaustively enumerating the state.
(= (modal:invalid) (gslt:refused "invalid modal evidence" proof))
(: modal:edge (-> %Undefined% %Undefined% Atom %Undefined%))
(= (modal:edge (Access $frames $program $profile) (point $sort $source) $claim)
   (case (quote $claim)
     (((prove $types $x ~> $y $w)
       (let (Pair $in $out) (gslt:path-sorts $types)
         (if (and (== $sort $in) (gslt:alpha-eq $source $x))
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
      ((Decision no $_) (modal:representative $ctx $target $rest $miss))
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
   (case (quote $rows)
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
     (if (== $stop $sign)
         (let $tag (modal:choice $stop)
           (case (quote $proof)
             ((($tag $claim $child)
               (case (modal:edge $ctx $point $claim)
                 (((Ok $next) (modal:verify $ctx $next $sub $sign $child))
                  ($bad $bad))))
              ($bad (modal:invalid)))))
         (case (quote $proof)
           (((coverage $rows)
             (case (bs:moves (view:theory $frames $program) $profile $point)
               (((Ok $targets) (modal:cover $ctx $point $sub $sign
                                 (gslt:alpha-canon-list LNil $targets) $rows LNil))
                (pending (TransportPending coverage $point))
                ($bad (modal:invalid)))))
            ($bad (modal:invalid)))))))

(: modal:verify-atom (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (modal:verify-atom (Access $frames $program $profile) (point $s $x) $code $sign $proof)
   (case (quote $proof)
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
           (if (and (== $s1 $sign) (== $p (quote $proof))) (Ok) (modal:invalid)))
          ($bad $bad)))))))

(: modal:verify (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (modal:verify $ctx $point $code $sign $proof)
   (case $code
     (((MDia $sub) (modal:verify-next $ctx $point yes $sub $sign $proof))
      ((MBox $sub) (modal:verify-next $ctx $point no $sub $sign $proof))
      ((MNeg $sub)
       (case (quote $proof)
         (((negated $p) (modal:verify $ctx $point $sub (modal:flip $sign) $p))
          ($bad (modal:invalid)))))
      ((MBinary $stop $a $b)
       (if (== $sign $stop)
           (case (quote $proof)
             (((from-left $p) (modal:verify $ctx $point $a $sign $p))
              ((from-right $p) (modal:verify $ctx $point $b $sign $p))
              ($bad (modal:invalid))))
           (case (quote $proof)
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
   (case (quote $original)
     (((question $frames (at $stage $sort $y) $reading $old)
       (and (gslt:alpha-eq $x (quote $y)) (gslt:alpha-eq $code (quote $old))))
      ($bad False))))

(: modal:answer (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (modal:answer $visited $ctx $point $code $header $mode)
   (case (quote $mode)
     ((ask
       (case (modal:decide $ctx $point $code)
         (((Decision $sign $p) (modal $sign $header $p))
          ($bad $bad))))
      ((replay (modal $sign $original $p))
       (if (and (modal:matches $original $header) (or (== (quote $sign) yes) (== (quote $sign) no)))
           (case (modal:verify $ctx $point $code $sign $p)
             (((Ok) (CheckedModal $visited $sign $header $p))
              ($bad $bad)))
           (modal:invalid)))
      ($bad (modal:invalid)))))

(: modal:start (-> %Undefined% %Undefined% Atom %Undefined% %Undefined% Atom %Undefined%))
(= (modal:start $frames $endpoint $formula $library $work $mode)
   (if (not (view:frames $frames)) (gslt:refused "unknown frame policy" $frames)
       (if (not (and (is-ground (quote $formula)) (is-ground (quote $mode))))
           (gslt:refused "expected a closed modal query and receipt" ground)
           (case (gslt:stage-work $work)
             (((Ok $n $reading)
               (let $profile (gslt:stage-profile $n $reading)
                 (case (gslt:probe-point $endpoint $library $profile)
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
      ((CheckedModal $_ $s $_ $_) (modal-checked $s))
      ((gslt:refused $why $where) (gslt:refused $why $where))
      ($bad (gslt:refused "unexpected modal outcome" (repr $bad))))))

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
