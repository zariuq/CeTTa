; A schematic check adds exactly the typed obligations of one rule to
; the receiving program. The local rules are scoped to this question.
; A path can provide a walk, never a single directed contraction.
; A relation supplies its actual row, including its type parameters.

(= (suppose:term $names $value)
   (gslt:transform-text (gslt:under $names (token (repr $value)))))
(= (suppose:transition $op $type $left $right $names)
   (let* (($x (suppose:term $names $left))
          ($y (suppose:term $names $right))
          ((Pair $a $b) (gslt:path-sorts $type))
          ($head (if (== $op step) (gslt:format "focus {}" (repr $type))
                     (gslt:format "walk {} {}" (repr $a) (repr $b)))))
     (gslt:format "(take ({} {} $k)) (make (* (@apply $k {})))" $head $x $y)))
(= (suppose:row $head $types $args $names)
   (let $body (suppose:term $names (cons-atom tuple $args))
     (let* (($raw (form (LCons (token $head) (suppose:operands (gslt:tuple-list $args)))))
            ($goal (gslt:step-call (gslt:premise-call $raw)))
            ($call (gslt:transform-text (gslt:under $names $goal))))
       (RowViews
         (gslt:format "(take (lookup-row (row {} {} {}) $k)) (make (* $k))" (repr $head) (repr $types) $body)
         (gslt:format "(take (under {} $k)) (make (* $k))" $call)))))
(= (suppose:operands LNil) LNil)
(= (suppose:operands (LCons $v $rest))
   (LCons (token (repr $v)) (suppose:operands $rest)))
(= (suppose:condition $names $premise)
   (case $premise
     (((step $s $x $y) (suppose:transition step $s $x $y $names))
      ((path $s $x $y) (suppose:transition path $s $x $y $names))
      ((fresh $_ ((Free $_1) $name) $term)
       (gslt:format "(take (without {} {} $k)) (make (* $k))" (repr $name) (repr $term)))
      ((scope $_ $body) (suppose:condition $names $body))
      ($other (case (gslt:binder-form $premise)
        (((some (Binder $_ (some $x) $body))
          (suppose:condition (LCons $x $names) $body))
         ($plain
          (case (gslt:tuple-list $premise)
            (((LCons relation (LCons $name (LCons $types $args)))
              (suppose:row $name $types (gslt:list-to-tuple $args) $names))
             ($rest none))))))))))
(= (suppose:lines $env $n LNil) LNil)
(= (suppose:lines $env $n (LCons $one $rest))
   (let $tail (suppose:lines $env (+ $n 1) $rest)
     (case (suppose:condition (LCons $env LNil) $one)
       ((none $tail)
        ((RowViews $direct $goal)
         (LCons ((repr $n) $direct) (LCons ((gslt:format "row.{}" $n) $goal) $tail)))
        ($body (LCons ((repr $n) $body) $tail))))))
; Only a reachability question can appeal to a path hypothesis at
; the root. Give the boundary its own recorded position. Substitution
; can then replace that position by zero, one or several moves.
(= (suppose:paths LNil $n) LNil)
(= (suppose:paths (LCons $p $ps) $n)
   (let $tail (suppose:paths $ps (+ $n 1))
     (case $p
       (((path $s $x $y)
         (let* (((Pair $a $b) (gslt:path-sorts $s))
                ($line (gslt:format
                  "(take (stage.here walk {} (e. {}) $end $cuts $log)) (make (stage.visit walk {} (e. {}) $end $cuts $log))"
                  (repr $a) (repr $x) (repr $b) (repr $y))))
           (LCons ((gslt:format "use.{}" $n) $line) $tail)))
        ($_ $tail)))))
; A formal stands for every admissible substitution. Its support is
; unknown, even when the rigid representatives have different spellings.
(= (suppose:parameters LNil) "")
(= (suppose:parameters (LCons $name $rest))
   (gslt:format "(support-parameter {})\n{}" (repr $name) (suppose:parameters $rest)))

; The selector observes a singleton answer. Discharge the local support
; assumptions after a proof succeeds, never during its search.
(= (suppose:scope $program $params $prefix)
   (if (== $params LNil) ""
       (case (str:find $program "(support-parameter ")
         (((TextNotFound $_) "")
          ($present
           (gslt:format "{}(transform {} (take (answer $value)) (take (support-parameter $name)) (make (answer $value)))\n"
             (suppose:parameters $params) (gslt:written (str:concat $prefix "close"))))))))

(= (suppose:program $program (schematic $params $premises))
   (let* (($prefix (image:unused $program "given."))
          ($env (image:unused (repr $premises) "environment"))
          ($given (gslt:receipt-fields premises $premises))
          ($lines (suppose:lines $env 0 $given))
          ($added (gslt:step-lines $prefix $lines LNil))
          ($parameters (suppose:scope $program (gslt:receipt-fields parameters $params) $prefix))
          ($code (gslt:format "{}\n{}{}" $program $parameters (gslt:inference-text $added))))
     (UnderProgram $code (suppose:paths $given 0))))

; A written path specifies rule uses, guards and intermediate
; endpoints. Resolve these constraints on the ordinary program. The
; returned word is checked by the same reader as a discovered word.
(= (cited:uses LNil) LNil)
(= (cited:uses (LCons $child $more))
   (case $child
     (((hypothesis $i)
       (if (and (stage:index $i) (> $i 0))
           (LCons (- $i 1) (cited:uses $more))
           (gslt:bad "a premise position starts at one" $child)))
      ($_ (gslt:bad "a premise position is required" $child)))))

(= (cited:contraction $sort $a $b $edge)
   (case $edge
     (((rewrite $rule (at) $to)
       (cited:contraction $sort $a $b (rewrite $rule (at) $to (premises))))
      ((rewrite $rule (at) $to $ps)
       (if (and (gslt:alpha-eq $to $b) (gslt:map-section premises $ps))
           (let $uses (cited:uses (gslt:receipt-fields premises $ps))
             (case (gslt:bad-in $uses)
               ((none (Citations (LCons (AtRule $rule $uses) LNil) (LCons ($sort $b) LNil)))
                ((some $bad) $bad))))
           (gslt:bad "a named contraction needs its recorded result and premises" $edge)))
      ($other (TransportPending cited-action $edge)))))

(= (cited:parts $sort $here $final LNil)
   (if (gslt:alpha-eq $here $final) (Citations LNil LNil)
       (gslt:bad "the cited path has the wrong endpoint" ($here $final))))
(= (cited:parts $sort $here $final (LCons $part $more))
   (case $part
     (((prove $s $x $op $y $evidence)
       (if (gslt:alpha-eq ($s $x) ($sort $here))
           (case (cited:plan $s $x $op $y $evidence)
             (((Citations $front $points)
               (case (cited:parts $sort $y $final $more)
                 (((Citations $tail $rest)
                   (Citations (gslt:append $front $tail) (gslt:append $points $rest)))
                  ($bad $bad))))
              ($bad $bad)))
           (gslt:bad "the cited path has a disconnected segment" $part)))
      ($other (TransportPending cited-segment $other)))))

(= (cited:plan $s $x $op $y $evidence)
   (case (gslt:receipt-fields witness $evidence)
     ((LNil
       (if (and (not (== $op ~>)) (gslt:alpha-eq $x $y))
           (Citations LNil LNil)
           (gslt:bad "the empty path requires equal endpoints and a reflexive judgment" $s)))
      ((LCons $first $tail)
       (if (and (== $op ~>) (== $tail LNil))
           (cited:contraction $s $x $y $first)
           (if (== $op ~>*) (cited:parts $s $x $y (LCons $first $tail))
               (TransportPending cited-relation $op)))))))

(= (classes:phase $prefix $policy (Boundary $claims) $label)
   (if (== $label (str:concat $prefix "enter")) (Choose $claims) none))
(= (classes:phase $prefix $policy (Choose LNil) $label)
   (if (== $label (str:concat $prefix "accept")) final none))
(= (classes:phase $prefix (Written $hyp $cmd $points) (Choose (LCons $rule $more)) $label)
   (if (== $label (str:concat $prefix $cmd)) (Require $rule $more) none))
(= (classes:phase $prefix $policy (Require (AtRule $site $uses) $more) $label)
   (if (== $label $site) (Guards $uses $more) none))
(= (classes:phase $prefix (Written $hyp $cmd $points) (Guards $uses $more) $label)
   (if (== $label (str:concat $prefix "enter"))
       (if (== $uses LNil) (Choose $more) none)
       (if (str:starts-with $label $hyp)
           (case $uses
             ((LNil none)
              ((LCons $pos $tail)
               (if (== (event:coordinate $hyp $label) $pos) (Guards $tail $more) none))))
           (Guards $uses $more))))
(= (classes:result (Written $_ $_1 $points) $past $path)
   (if (gslt:alpha-eq $points (movement:vertices $path LNil))
       (Matched (recorded (walk:word $past))) no))

(= (cited:resolve $raw $open (prove $s $x $op $y) $witness $profile)
   (case (cited:plan $s $x $op $y $witness)
     (((Citations $uses $vertices)
       (let* (((UnderProgram $text $extra) (suppose:program $raw $open))
              ($trace (stage:target (UnderProgram $text $extra) "" (prove $s $x $op $y) "nil" trace))
              ($entry (image:unused $text "stage."))
              ($prefix (image:unused $raw "given."))
              ($method (if (== $op ~>) "once" "move"))
              ($policy (Written $prefix $method (LCons ($s $x) $vertices))))
         (classes:visit $trace $entry $policy (LCons ((Boundary $uses) LNil) LNil)
                        LNil (gslt:image-rank-limit $profile) True)))
      ($bad $bad))))
