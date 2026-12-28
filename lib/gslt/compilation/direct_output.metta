; Direct declarations are consumed one at a time. Frames are also
; queried by interpretation and scheduling, before any text is needed.
; In HE a formatting tuple is data. Evaluate its fields as ordinary
; arguments before assembling that tuple, also for PeTTa.
(= (gslt:format $fmt $a) (format-args $fmt ($a)))
(= (gslt:format $fmt $a $b) (format-args $fmt ($a $b)))
(= (gslt:format $fmt $a $b $c) (format-args $fmt ($a $b $c)))
(= (gslt:format $fmt $a $b $c $d) (format-args $fmt ($a $b $c $d)))
(= (gslt:format $fmt $a $b $c $d $e) (format-args $fmt ($a $b $c $d $e)))
(= (gslt:format $fmt $a $b $c $d $e $f) (format-args $fmt ($a $b $c $d $e $f)))
(= (gslt:format $fmt $a $b $c $d $e $f $g) (format-args $fmt ($a $b $c $d $e $f $g)))
(= (gslt:format $fmt $a $b $c $d $e $f $g $h) (format-args $fmt ($a $b $c $d $e $f $g $h)))
(= (gslt:format $fmt $a $b $c $d $e $f $g $h $i) (format-args $fmt ($a $b $c $d $e $f $g $h $i)))
(= (gslt:format $fmt $a $b $c $d $e $f $g $h $i $j $k) (format-args $fmt ($a $b $c $d $e $f $g $h $i $j $k)))

(= (gslt:emit $body $declaration)
   (str:concat $body (gslt:declaration-line $declaration)))

(= (gslt:declaration-line (CongruencePort $head $port $parameter $type))
   (gslt:format "(congruence {} {} {}{})\n"
       (repr $head) $port (gslt:transform-type $type) (gslt:congruence-body $parameter $type)))
; The focus tag and constructor telescope fix the sort before matching.
; A flattened singleton has no carrier head from which to infer it again.
(= (gslt:declaration-line (CollectionSort $head $kind $element $flatten $unit))
   (gslt:format "(collection {} {} (rest {}){}{})\n"
       (repr $head) $kind (gslt:transform-type (tcoll $kind $element))
       (if $flatten " flatten" "") (gslt:unit-suffix $unit)))
(= (gslt:unit-suffix none) "")
(= (gslt:unit-suffix (some $label)) (gslt:format " (unit ({}))" (repr $label)))
(= (gslt:declaration-line (ScopedLaw $name $instances))
   (gslt:format "(equation {}{})\n" (repr $name) (gslt:instances-text $instances)))

(= (gslt:instances-text LNil) "")
(= (gslt:instances-text (LCons (EquationInstance $type $views $from $to $goals $schema) $rest))
   (gslt:instance-text (gslt:transform-type $type) "=" $from $to $goals $rest))
(= (gslt:instance-text $sort $relation $from $to $goals $rest)
   (gslt:format " (at {} {} {} {}{}){}"
       $sort (gslt:transform-text $from) $relation (gslt:transform-text $to)
       (gslt:premise-suffix $goals) (gslt:instances-text $rest)))

(= (gslt:premise-suffix LNil) "")
(= (gslt:premise-suffix (LCons $goal $rest))
   (gslt:format " {}"
       (gslt:transform-text (form (LCons (token "when") (LCons $goal $rest))))))

(= (gslt:congruence-body $parameter $argument)
   (case $parameter
     (((psimple $name $type) "")
      ($binder (let (tarrow $domain $codomain) $argument
                 (gslt:format " (body {})" (gslt:transform-type $domain)))))))

(= (gslt:inference-text LNil) "")
(= (gslt:inference-text (LCons $form $rest))
   (gslt:format "{}\n{}"
       (gslt:transform-text $form) (gslt:inference-text $rest)))

; Constructor folds share the same structural remainder and the same
; proper-part check as member contexts. A scoped field is a function of
; the ambient frame. A closed field is the value itself.
(= (gslt:fold-value $scoped $head)
   (if $scoped (gslt:format "(e. ({}))" $head) (gslt:format "({})" $head)))
(= (gslt:proper-cut $scoped $type $part $tail $law)
   (case $law
     (((algebra True $unit)
       (gslt:format " (check (/= {} {}){})" $tail (gslt:fold-value $scoped $type)
         (case $unit
           (((some $zero) (gslt:format " (/= {} {})" $part (gslt:fold-value $scoped (repr $zero))))
            (none "")))))
      ($_ ""))))
(= (gslt:fold-rules $fixed $collection $scoped LNil) LNil)
(= (gslt:fold-rules $fixed $collection $scoped (LCons (grule $label $cat $params $law $notation) $rest))
   (let* (($more (gslt:fold-rules $fixed $collection $scoped $rest))
          ($head (repr $label))
          ($carrier (gslt:bare-carrier (grule $label $cat $params $law $notation))))
     (case $carrier
       ((none (LCons ((str:concat "read." $head) ($fixed $head (gslt:length $params))) $more))
        ((some ($kind $element))
         (let* (($type (gslt:transform-type (tcoll $kind $element)))
                ($guard (gslt:proper-cut $scoped $type "$part" "$tail" $law))
                ($empty (case $law (((algebra $_ (some $_1)) False) ($_ True)))))
           (gslt:append ($collection $head (str:concat "constructor." $head) $guard $empty)
             (gslt:append ($collection $type (str:concat "structural." $type) "" True) $more))))))))
