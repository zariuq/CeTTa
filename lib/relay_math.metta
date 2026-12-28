; A read-only mathematical module has its own basis. Only mathematical
; declarations cross this boundary, never equations, grants or registries.
(= (math:document $tail)
   (let $defs (filter-atom (cdr-atom (type:declarations)) (: $label $body) (not (== $label Nat)))
     (cons-atom Source
       (if (== $tail ())
          (map-atom $defs $e (quote (Record $e)))
          (let $rev (foldl-atom $defs () $acc $e (cons-atom (quote (Record $e)) $acc))
             (foldl-atom $rev $tail $a $r (cons-atom $r $a)))))))

(= (math:freeze) (module:install (math:document ())))

; Save a judgment against an immutable mathematical module. The key
; names the scoped signature including the basis and the rules version.
; This is a replay request, not a certificate validated by another kernel.
(= (math:stamp $module)
   (case (module:query $module (quote (type:declarations)))
     (((Answers ($declarations))
       (case (source:write atoms (Source (Record
               (RelayMath 1 $declarations (module:inspect $module)))))
         (((Unreadable $why) (NotRecorded $why))
          ($canonical (Signature (sha256 $canonical))))))
      ($bad (NotRecorded $bad)))))

(= (math:question $q)
   (case $q
     (((type:infer $x) True) ((type:normal $x) True)
      ((type:check $x $t) True) ((type:uses $x $t) True) ((type:equal $a $x $y) True)
      ((type:levels $x $t) True) ((type:check $x $t (Levels $i $j $k)) True)
      ((type:equal $a $x $y (Levels $i $j $k)) True)
      ((type:uses $x $t (Without $names)) True)
      ((type:induction $family) True) ((type:elaborate $x) True)
      ((type:specialize $x) True) ((type:spine $x $args) True)
      ($other False))))

; The installed module is immutable. Capture its signature with that
; module, not a result or a mutable registry. Calling the function
; still checks the scope and submits each question separately.
(= (math:reviewer $module)
   (let $stamp (math:stamp $module)
     (fn question
       (case (scope:generalize question)
         (((Contextual 0 $q)
           (if (math:question $q)
             (case $stamp
               (((Signature $key)
                 (case (module:query $module $q)
                   (((Answers ($answer)) (Judged $key $q $answer))
                    ($other (NotRecorded $other)))))
                ($bad $bad)))
             NotAJudgment))
          ($open OpenQuery))))))

(= (math:review $module $question)
   (App (math:reviewer $module) $question))

; Comparing two descriptions cannot by itself establish replay.
(= (math:compare-records $record $fresh)
   (case ($record $fresh)
     ((((Judged $key $q $old) (Judged $next $request $new))
        (if (== $q $request)
          (if (== $key $next)
             (if (== $old $new) SameRecord ChangedAnswer)
             ChangedSignature)
          ChangedQuestion))
      (($prior (NotRecorded $why)) (NotRecorded $why))
      (($prior OpenQuery) OpenQuery)
      (($prior NotAJudgment) NotAJudgment)
      ($bad InvalidRecord))))

(= (math:recheck $module $record)
   (case $record
     (((Judged $key $q $old)
       (case (math:compare-records $record (math:review $module $q))
         ((SameRecord Replayed) ($why $why))))
      ($bad InvalidRecord))))

; Observe gives the input domain, two type families and a readout.
; Check the functions at their declared family even if the readout
; discards part of a result. The input variable is shared by both sides.
(= (math:pointwise (Observe $input $value $result $read) $left $right)
   (let* (($function (quote (Pi x $input (App $value x))))
          ($view (quote (Ann (Pi x $input (Pi y (App $value x) (App $result x))) $read))))
     (quote (Pi x $input
       (Id (App $result x)
         (App (App $view x) (App (Ann $function $left) x))
         (App (App $view x) (App (Ann $function $right) x)))))))

(= (math:agreement $m $obs $left $right $proof $levels)
   (case $obs
     (((Observe $input $value $result $read)
       (let $claim (math:pointwise $obs $left $right)
         (math:review $m (quote (type:check $proof $claim $levels)))))
      ($other (Outside observation)))))

; A successful check travels with its exact question. Reconstruct the
; requested comparison before replay, including the readout and both
; functions. A different question needs a fresh check.
(= (math:replay-agreement $m $obs $left $right $record)
   (case (scope:generalize (quote ($obs $left $right $record)))
     (((Contextual 0 ((Observe $a $b $c $read) $f $g
         (Judged $key (type:check $p $statement (Levels $i $j $k)) (Checked $answer))))
       (if (== $statement (math:pointwise $obs $left $right))
           (math:recheck $m $record) ChangedQuestion))
      ((Contextual 0 $other) NotAnAgreement)
      ($open OpenQuery))))

; A signature change invalidates a stamp, not necessarily its result.
; Replay at the origin first. The destination judges the old equation
; at the old interface, interpreting its references in the new module.
; A positive answer is a fresh judgment, not a transfer of authority.
(= (math:carry $origin $target $record)
   (car-atom (math:carry-all $origin $target (cons-atom $record ()))))

(= (math:carry-all $origin $target $records)
   (delay $before (math:reviewer $origin)
     (delay $after (math:reviewer $target)
       (map-atom $records $record
         (case (scope:generalize $record)
           (((Contextual 0 (Judged $key (type:normal $term) (Normal $T $value)))
             (let $fresh (App (force $before) (quote (type:normal $term)))
               (case (math:compare-records $record $fresh)
                 ((SameRecord (App (force $after) (quote (type:equal $T $term $value))))
                  ($why (SourceRefused $why))))))
            ((Contextual 0 $other) NotANormalResult)
            ($open OpenRecord)))))))
