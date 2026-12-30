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
(= (gslt:format $fmt $a $b $c $d $e $f $g $h $i) (format-args $fmt ($a $b $c $d $e $f $g $h $i)))
(= (gslt:format $fmt $a $b $c $d $e $f $g $h $i $j $k) (format-args $fmt ($a $b $c $d $e $f $g $h $i $j $k)))

(= (gslt:emit $body $declaration)
   (str:concat $body (gslt:declaration-line $declaration)))

(= (gslt:declaration-line (ContextPort $head $position none))
   (format-args "(context {} {})\n" ($head $position)))
(= (gslt:declaration-line (ContextPort $head $position (some $domain)))
   (gslt:format "(context {} {} (body {}))\n" $head $position (gslt:transform-type $domain)))
(= (gslt:declaration-line (CongruencePort $head $port $parameter $type))
   (gslt:format "(congruence {} {} {}{})\n"
       (repr $head) $port (gslt:transform-type $type) (gslt:congruence-body $parameter $type)))
(= (gslt:declaration-line (ResultSort $head $category))
   (gslt:format "(result-sort {} {})\n" (repr $head) (repr $category)))
(= (gslt:declaration-line (ConstructorTelescope $head $type))
   (gslt:format "(telescope {} {})\n" (repr $head) $type))
(= (gslt:declaration-line (CollectionSort $head $kind $element $category $flatten $unit))
   (gslt:format "(collection {} {} (rest {}) (sort {}){}{})\n"
       (repr $head) $kind (gslt:transform-type (tcoll $kind $element)) (repr $category)
       (if $flatten " flatten" "") (gslt:unit-suffix $unit)))
(= (gslt:unit-suffix none) "")
(= (gslt:unit-suffix (some $label)) (gslt:format " (unit ({}))" (repr $label)))
(= (gslt:declaration-line (Cancellation $name $left $right))
   (gslt:format "(equation {} {} = {})\n"
       (repr $name) (gslt:transform-text $left) (gslt:transform-text $right)))
(= (gslt:declaration-line (ScopedRule $name $instances))
   (gslt:format "(rewrite {}{})\n" (repr $name) (gslt:instances-text $instances)))
(= (gslt:declaration-line (ScopedLaw $name $instances))
   (gslt:format "(equation {}{})\n" (repr $name) (gslt:instances-text $instances)))

(= (gslt:instances-text LNil) "")
(= (gslt:instances-text (LCons (Instance $sort $from $to $goals $schema) $rest))
   (gslt:instance-text $sort "~>" $from $to $goals $rest))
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

(= (gslt:frame-text $body LNil) $body)
(= (gslt:frame-text $body (LCons $frame $rest))
   (gslt:frame-text (gslt:emit $body $frame) $rest))

(= (gslt:inference-text LNil) "")
(= (gslt:inference-text (LCons $form $rest))
   ; Every declaration ends in a newline. Assemble the page once,
   ; without retaining the entire remaining text for each line.
   (str:concat (str:join "\n" (gslt:render-children (LCons $form $rest))) "\n"))
