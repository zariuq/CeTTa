; A reading changes how a recursive request sees its operands. The
; source rule and its continuation stay the same. A comparison uses
; ordinary conversion, a finite reading chooses one of its listed
; values, and a literal use matches the incoming value directly.

(= (reading:conversion $mode)
   (case $mode ((equational "convert") ((Views $_ $_2) "present") ($_ none))))
(= (reading:fields $op $facts $e $names $slot LNil LNil $k) (Fields LNil $k))
(= (reading:fields $op $facts $e $names $slot (LCons $s $ss) (LCons $p $ps) $k)
   (let* (((Fields $more $next) (reading:fields $op $facts $e $names $slot $ss $ps $k))
          ($id (gslt:format "{}field{}" $slot (gslt:length $ps)))
          ($param (token (str:concat "$" $id)))
          ($from (gslt:binder-form $e (gslt:focus-term $e $param)))
          ($reply (gslt:binder-form $id (obligation:reply $e $id $names $p $next)))
          ($action (if (== $op none)
                     (gslt:binary-form "@apply" $reply $from)
                     (gslt:unary-form "@" (obligation:call $op $facts (LCons $s (LCons $from (LCons $reply LNil))))))))
     (Fields (LCons (gslt:focus-term $e $param) $more) $action)))

; Read the whole row once. Projecting each column by a separate read
; would let a proof use parts of different facts as a single fact.
(= (reading:row $layer $ambient $e $names $slot $j (form (LCons (token "sorts") $types)) $args $next)
   (let* (($op (reading:conversion (obligation:reading $layer)))
          ($sorts (form (LCons (token "sorts") $types))))
     (if (or (and (== $op none) (not (reply:any $args))) (== $args LNil))
         (obligation:external $e $names $j $sorts $args $next)
         (let* (($facts (if (== $op "convert") (obligation:close $e $names (obligation:stack $ambient)) LNil))
                ((Fields $parts $k) (reading:fields $op $facts $e $names $slot $types $args $next))
                ($actual (gslt:binder-form $e (form (LCons (token "tuple") $parts))))
                ($row (gslt:ternary-form "row" (token (repr $j)) $sorts $actual)))
           (gslt:unary-form "@" (gslt:binary-form "lookup-row" $row $k))))))

; A finite listing is a directed relation, with no transitive closure.
; An empty case masks the default just as a nonempty case does. Row
; and entry numbers are stable addresses even for repeated entries.
(= (reading:closed $names $term)
   (gslt:transform-text (gslt:under $names (token (repr $term)))))
(= (reading:choices $n $i $names $sort $from LNil $tail) $tail)
(= (reading:choices $n $i $names $sort $from (LCons $v $more) $tail)
   (let* (($key (gslt:format "show.{}.{}" $n $i))
          ($line (gslt:format "(take (present {} {} $k)) (make (* (@apply $k {})))"
                   $sort $from (reading:closed $names $v))))
     (LCons ($key $line) (reading:choices $n (+ $i 1) $names $sort $from $more $tail))))
(= (reading:show $n $names $row (Choices $lines $checks))
   (case (gslt:tuple-list $row)
     (((LCons show (LCons $type (LCons $input $values)))
       (let* (($sort (repr $type)) ($from (reading:closed $names $input))
              ($exclude (gslt:format "(check (/= (key $s $p) (key {} {}))) " $sort $from)))
         (Choices (reading:choices $n 0 $names $sort $from $values $lines) (str:concat $exclude $checks))))
      ($bad (gslt:bad "a presentation needs a sort, an input and its alternatives" $row)))))
(= (reading:bind $n $names LNil $row $tail)
   (reading:show $n $names $row $tail))
(= (reading:bind $n $names (LCons $sort $ss) $row $tail)
   (case $row
     ((($label $body)
       (let $name (repr $label)
         (if (str:ends-with $name ".")
             (reading:bind $n (LCons (str:char-slice $name 0 (- (str:char-length $name) 1)) $names) $ss $body $tail)
             (gslt:bad "expected a named binder in a presentation" $label))))
      ($bad (gslt:bad "a presentation needs one binder per scope sort" $row)))))
(= (reading:cases $n LNil) (Choices LNil ""))
(= (reading:cases $n (LCons $row $more))
   (case (reading:cases (+ $n 1) $more)
     (((Choices $rules $guards)
       (let* (($tail (Choices $rules $guards))
              ($names (LCons (image:unused (repr $row) "frame") LNil)))
         (if (== (get-metatype $row) Expression)
             (case $row
               (((scope $sorts $body)
                 (case (gslt:tuple-list $sorts)
                   (((LCons sorts $types) (reading:bind $n $names $types $body $tail))
                    ($bad (gslt:bad "a presentation scope needs its sorts" $sorts)))))
                ($plain (reading:show $n $names $plain $tail))))
             (gslt:bad "expected a presentation of a term" $row))))
      ($bad $bad))))
(= (reading:listing $spec)
   (case (gslt:tuple-list $spec)
     (((LCons presentations (LCons $mode $rows))
       (case (reading:cases 0 $rows)
         (((Choices $rules $checks)
           (case $mode
             ((empty (Listed $rules))
              (same (Listed (LCons ("same" (gslt:format "(take (present $s $p $k)) {}(make (* (@apply $k $p)))" $checks)) $rules)))
              ($bad (gslt:bad "the default presentation must be same or empty" $bad)))))
          ($bad $bad))))
      ($other (gslt:bad "expected a finite presentations declaration" $spec)))))

(= (reading:helpers $mode $entry $rest)
   (case $mode
     (((Views $lines $step)
       (let* (($g (case $entry (((WithFacts $_ $_1 $_2) "$facts ") ($plain ""))))
              ($inside (gslt:tuple-list (
                ("present.enter" (gslt:format "(take (view-step {}$s $p $k)) (make (view-input {}$s $s $p $k))" $g $g))
                ("present.within" (gslt:format "(take (view-input {}$s $s $p $k)) (absent (view-input {}$s (sorts $a $b) $p $k)) (make (view-edge {}$s $s $s $p $k))" $g $g $g))
                ("present.across" (gslt:format "(take (view-input {}$s (sorts $a $b) $p $k)) (make (view-edge {}$s $a $b $p $k))" $g $g))
                ("present.edge" (gslt:format "(take (view-edge {}$s $a $b $p $k)) (make (present $a $p (r. (@ ({} {}$s r (q. (@ (present $b q $k))))))))" $g $step $g))
              ))))
         (gslt:append $inside (gslt:append $lines $rest))))
      ($_mode $rest))))
