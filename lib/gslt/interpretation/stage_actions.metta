; A stage carries its checked source as well as its executable image.
; Its questions are clients of the same scoped requests as premises.
; A certificate is a word of actual firing choices in that program.
; A receiver replays it from the supplied source and compares the
; *requested* target, including the two endpoint sorts.

(= (stage:profile (ListedProfile $n $listing)) (gslt:format "budget={}" $n))
(= (stage:options $profile $request)
   (let $p (case $profile (((ListedProfile $_ $_1) (stage:profile $profile)) ($text $text)))
     (if (== $p "") $request (gslt:format "{},{}" $p $request))))

(= (stage:summary (explored (states $n) (work $w) ($_completion $done) (cycle $cyclic)))
   (Summary $w $done $cyclic))
(= (gslt:image-rank-limit $profile)
   (case $profile
     (((ListedProfile $work $_) $work)
      ($plain (tcalc:profile-budget $plain)))))

(= (stage:answer $text $profile) (stage:select $text $profile "first" ""))
(= (stage:selection $text $profile) (stage:find $text $profile ",record=steps"))
(= (stage:find-answer $text $profile) (stage:find $text $profile ""))

; A cheap depth-first prefix can reach a long proof past a wide search
; frontier. Reserve most of every increasing allowance for breadth-first
; exploration, so an infinite branch cannot starve a finite witness.
(= (stage:find $text $profile $record)
   (let* (($budget (gslt:image-rank-limit $profile)) ($quick (floor-math (/ $budget 8))))
     (if (> $quick 0)
         (case (stage:select $text (gslt:format "budget={}" $quick) "first" $record)
           (((Pending $spent)
             (let $rest (gslt:format "budget={}" (- $budget $spent))
               (stage:offset $spent (stage:select $text $rest "shortest" $record))))
            ($answer $answer)))
         (stage:select $text $profile "shortest" $record))))
(= (stage:offset $spent $report)
   (case $report
     (((Found $value $receipt $n) (Found $value $receipt (+ $n $spent)))
      ((Exhausted $n) (Exhausted (+ $n $spent)))
      ((Pending $n) (Pending (+ $n $spent)))
      ($issue $issue))))
(= (stage:select $text $profile $order $record)
   (case (tcalc:outcomes $text (stage:options $profile (gslt:format "{}=answer{}" $order $record)))
     ((($_ (selected (answer $value)) $log)
       (let (Summary $work $_1 $_2) (stage:summary $log)
         (Found $value none $work)))
      (($_ (selected (answer $value)) $steps $log)
       (let (Summary $work $_1 $_2) (stage:summary $log)
         (Found $value (recorded $steps) $work)))
      (($_3 (explored (states $_4) (work $w) ($_completion true) (cycle $_5))) (Exhausted $w))
      (($_6 (explored (states $_7) (work $w) ($_completion false) (cycle $_8))) (Pending $w))
      ($other (StageError $other)))))

; Accept no other forms in the supplied part of a replay program.
(= (stage:index $i)
   (if (== (get-type $i) Number) (and (>= $i 0) (== $i (floor-math $i))) False))
(= (stage:choices LNil) True)
(= (stage:choices (LCons $row $more))
   (let $valid (case $row
     ((($i $label) (and (stage:index $i) (== (get-type $label) String)))
      (($i $label $n) (and (stage:index $i) (and (stage:index $n) (== (get-type $label) String))))
      ($bad False)))
     (if $valid (stage:choices $more) False)))
(= (stage:word $rows)
   (if (gslt:map-section steps $rows)
       (stage:choices (gslt:tuple-list (cdr-atom $rows))) False))
; Only the choices travel by Q-DAG. The route and goal remain public.
; The receiver always constructs the program from its own theory.
(: gslt:pack-stage-path (-> Atom %Undefined%))
(= (gslt:pack-stage-path $path)
   (case (gslt:given-data $path)
     (((found $index $question $route (prove $s $x ~>* $y (recorded $steps)))
       (if (stage:word $steps)
           (let $wire (tcalc:pack $steps)
             (found $index $question $route (prove $s $x ~>* $y (recorded (qdag $wire)))))
           (gslt:invalid "expected the steps of a path" $steps)))
      ((gslt:invalid $reason $where) (gslt:invalid $reason $where))
      ($other (gslt:invalid "expected a stage path with choices" $other)))))

; Unpacking validates the DAG, never the truth of the receipt. An
; arbitrary closed term is still invalid as a sequence of choices.
(= (stage:word-of $receipt)
   (case $receipt
     (((recorded (qdag $data))
       (let $decoded (tcalc:unpack $data 4194304)
         (case (gslt:given-data $decoded)
           (((gslt:invalid $_ $_1) none)
            ($steps $steps)))))
      ((recorded $steps) $steps)
      ($unknown none))))
(= (stage:replay $text $profile $receipt)
   (stage:read-word $text $profile (stage:word-of $receipt) $receipt))
(= (stage:read-word $text $profile $rows $receipt)
       (if (stage:word $rows)
           (let $body (gslt:format "{}\n{}\n" $text (repr $rows))
             (case (tcalc:outcomes $body (stage:options $profile "first=answer,replay=steps"))
             ((($_ (selected (answer $value)) (checked steps) $log)
               (let (Summary $w $_1 $_2) (stage:summary $log) (Found $value $receipt $w)))
              (($_3 (invalid steps) $miss)
               (let (Summary $w $_4 $_5) (stage:summary $miss) (Exhausted $w)))
              (($_6 (explored (states $_7) (work $used) ($_completion false) (cycle $_8))) (Pending $used))
              ($other (StageError $other)))))
           (Exhausted 0)))

; Check applications before reduction can erase an ill-formed argument.
; A counted @bind carries its own arity and needs the telescope
; checker too. Ordinary constructors use the inverse walk.
(= (stage:formed $lang $page $sort $value $profile)
   (if (or (gslt:redex-in $value) (gslt:mentions-name "@bind" $value))
       (case (gslt:inference-program $lang $page LNil)
         (((Compiled $_ $_1 $program)
           (gslt:run-written-goal $program (canonical $sort $value) $profile))
          ($bad $bad)))
       (stage:constructor $lang $page $sort $value $profile)))
(= (stage:constructor $lang (gvalue $items $_ $_1 $_2 $_3) $sort $value $profile)
   (let* (($carriers (formation:carriers $lang $sort))
          ((Compiled $_4 $_5 $forms) (formation:program $lang $items $carriers))
          ($fixed (and (== $carriers LNil)
                       (gslt:member $sort (gslt:sort-names (gslt:items-of-kind sort $items)))))
          ($goal (if $fixed "(well (e. empty) (e. {}) (e. {}) (@ (answer formed)))" "(formation {} {})"))
          ($program (gslt:format "{}{}\n" $forms (gslt:format $goal (repr $sort) (repr $value)))))
     (case (tcalc:outcomes $program (stage:options $profile "first=answer"))
       ((($_6 (selected (answer formed)) (explored (states $_7) (work $w) ($_completion $_8) (cycle $_9)))
         ((canonical-value $value) (canonical checked (work $w))))
        (($_10 (explored (states $_11) (work $w) ($_completion true) (cycle $_12))) ((canonical invalid (work $w))))
        ($_13 ((canonical unfinished (work 0))))))))

; A provider contributes ordinary rows, not executable rule text.
; Keep a copy of the exact multiset for the terminal observation.
(= (stage:tuples $j $types LNil $more) $more)
(= (stage:tuples $j $types (LCons $tuple $rest) $more)
   (if (gslt:map-section tuple $tuple)
       (if (== (size-atom $tuple) (size-atom $types))
           (stage:tuples $j $types $rest
             (gslt:format "{}(row {} {} (e. {})) " $more (repr $j) (repr $types) (repr $tuple)))
           (gslt:bad "a relation row has the wrong width" $tuple))
       (gslt:bad "expected a relation tuple" $tuple)))
(= (stage:tables LNil $prefix) $prefix)
(= (stage:tables (LCons $header $rest) $state)
   (case $state
     (((Providers $prefix $rules) (stage:add-table $header $rest $prefix $rules))
      ($prefix (stage:add-table $header $rest $prefix LNil)))))
(= (stage:add-table $header $rest $prefix $rules)
   (if (gslt:map-section relation-table $header)
       (case (gslt:tuple-list $header)
         (((LCons relation-table (LCons $name (LCons $types $values)))
           (if (and (== (get-type $name) String) (gslt:map-section sorts $types))
               (case (stage:tuples $name $types $values $prefix)
                 (((gslt:bad $why $bad) (gslt:bad $why $bad))
                  ($more (stage:tables $rest (if (== $rules LNil) $more (Providers $more $rules))))))
               (gslt:bad "the table needs a relation name and its operand sorts" $header)))
          ($bad (gslt:bad "a relation table needs a signature" $header))))
       (provider:install $header $rest $prefix $rules)))

; The shorter form of a step identifies one rule and successor. Keep
; the member number whenever there are several such firings.
(= (walk:labels LNil) LNil)
(= (walk:labels (LCons ($i $site $m) $more))
   (LCons (($i $site) $m) (walk:labels $more)))
(= (walk:choices LNil $pairs $done) LNil)
(= (walk:choices (LCons ($i $site $m) $more) $pairs $done)
   (let* (($pair ($i $site))
          ($several (or (not $done) (walk:another $pairs $pair $m)))
          ($step (if $several ($i $site $m) $pair)))
     (LCons (Choice $site $step) (walk:choices $more $pairs $done))))
(= (walk:another LNil $pair $member) False)
(= (walk:another (LCons ($first $n) $rest) $pair $member)
   (if (and (== $first $pair) (not (== $member $n))) True (walk:another $rest $pair $member)))

(= (walk:word $past) (gslt:tagged steps (gslt:reverse $past)))
(= (walk:extend $program $past $fuel)
   (let* (($text (gslt:format "{}\n{}\n" $program (gslt:written (walk:word $past))))
          ($options (gslt:format "first=answer,extend=steps,budget={}" $fuel)))
     (case (tcalc:outcomes $text $options)
       ((($_5 (selected (answer $value)) (checked steps) $report)
         (let (Summary $cost $_6 $_7) (stage:summary $report)
           (Reached (- $fuel $cost) $value)))
        (($_ $branches $log)
         (let (Summary $work $done $_1) (stage:summary $log)
           (if (gslt:map-section extensions $branches)
               (let* (($members (gslt:receipt-fields extensions $branches))
                      ($closed (== $done true)))
                 (Next (- $fuel $work) $closed (walk:choices $members (walk:labels $members) $closed)))
               (Interrupted $branches))))
        (($_2 (explored (states $_3) (work $w) ($_4 false) (cycle $_5))) (Next (- $fuel $w) False LNil))
        ($other (Interrupted $other))))))

(= (stage:search $program $rows $goal $profile)
   (stage:selection (stage:program $program $rows $goal) $profile))
(= (stage:check $program $rows $goal $proof $profile)
   (stage:replay (stage:program $program $rows $goal) $profile $proof))

(= (stage:prove $program $rows $goal $profile $done)
   (case (stage:search $program $rows $goal $profile)
     (((Found reached $proof $w) ($proof ($done proved (work $w))))
      ((Exhausted $w) (($done absent (work $w))))
      ((Pending $w) (($done unfinished (work $w))))
      ($other $other))))
(= (stage:read-proof $program $rows (prove $sort $x $op $y $witness) $profile $show $done)
   (case (stage:check $program $rows (prove $sort $x $op $y) $witness $profile)
     (((Found reached $_ $w)
       (if $show
           ((proof-reading (prove $sort $x $op $y $witness)) ($done checked (work $w)))
           (($done checked (work $w)))))
      ((Exhausted $w) (($done invalid-witness (work $w))))
      ((Pending $w) (($done unfinished (work $w))))
      ($other $other))))

(= (stage:reading $profile)
   (case $profile
     (((ListedProfile $_ $list) (gslt:internal-reading (presented $list)))
      ($text
       (let $axes (str:split "," (str:join "," (str:split ";" $text)))
         (if (gslt:member "internal=equational" (gslt:tuple-list $axes))
             equational presentation))))))
(= (stage:using $source $lang $page $profile)
   (case (stage:reading $profile)
     (((gslt:bad $why $bad) (gslt:invalid $why $bad))
      ($mode
       (let (language $_ $_1 $_2 $laws $_3) $lang
         (if (or (== $mode equational) (and (== $mode presentation) (== $laws LNil)))
             (Ok $source)
             (case (gslt:compile-declarations $lang (gslt:with-internal $mode $page) LNil)
               (((Compiled $_4 $_5 $image) (Ok $image)) ($bad $bad)))))))))

; Judgment commands consume declarations. A path request still consumes
; the scoped Transform program. Both are projections of the same page.
(= (stage:observe $source $lang $page $rows $goal $profile)
   (if (and (== $rows "") (stage:judgment-command $goal))
       (case (gslt:inference-program $lang $page LNil)
         (((Compiled $_ $_1 $program) (gslt:run-written-goal $program $goal $profile))
          ($bad $bad)))
       (stage:observe-path $source $lang $page $rows $goal $profile)))
(= (stage:judgment-command $goal)
   (if (and (== (get-metatype $goal) Expression) (not (== $goal ())))
       (gslt:member (car-atom $goal)
         (gslt:tuple-list (query derive form-judgment derive-sequent form-sequent form-term read-judgment read-sequent)))
       False))

(= (stage:observe-path $source $lang $page $rows $goal $profile)
   (case $goal
     (((canonical $type $value) (stage:formed $lang $page $type $value $profile))
      ($request
       (case (stage:using $source $lang $page $profile)
         (((Ok $text)
           (let $body (stage:with-operands $text $lang $page $request)
           (case $request
             (((compatible $query)
               (stage:dispatch (stage:at-places $lang $body) $rows compatible compatible-proof $query $profile))
              ((check-proof (compatible $claim))
               (stage:read-proof (stage:at-places $lang $body) $rows $claim $profile False compatible-proof))
              ((read-proof (compatible $claim))
               (stage:read-proof (stage:at-places $lang $body) $rows $claim $profile True compatible-proof))
              ($plain (stage:dispatch $body $rows declared proof $plain $profile))))))
          ($bad $bad)))))))

(= (stage:dispatch $body $rows $frames $done $request $profile)
   (case $request
     (((prove $_ $_1 $_2 $_3) (stage:prove $body $rows $request $profile $done))
      ((prove $_ $_1 $_2 $_3 $_4) (stage:read-proof $body $rows $request $profile False $done))
      ((check-proof $claim) (stage:read-proof $body $rows $claim $profile False $done))
      ((read-proof $claim) (stage:read-proof $body $rows $claim $profile True $done))
      ((reachable $sort $from) (stage:reachable $body $rows $sort $from $profile))
      ((outgoing $sort $from) (stage:outgoing $frames $body $rows $sort $from $profile))
      ($other (TransportPending observation $other)))))

; Choices are written in the visited language. Formation and map checks
; on the way there are independent of its interpretation of premises.
(= (gslt:route-profile $profile)
   (case $profile
     (((ListedProfile $n $listing) (format-args "budget={}" ($n)))
      ($plain $plain))))


(= (gslt:probe-coordinate $program $sort $value $profile)
   (case (gslt:run-stage-goal $program (canonical $sort $value) (gslt:route-profile $profile))
     ((((canonical-value $term) (canonical checked (work $_))) (Ok $term))
      (((canonical invalid (work $_2))) (gslt:invalid "the endpoint is not formed at its stage" $value))
      (((canonical refused (work $_4))) (gslt:invalid "the endpoint is not formed at its stage" $value))
      ($_3 (TransportPending stage-point ($sort $value))))))


(= (stage:inspect $program $claim $witness $profile)
   (stage:inspect-in declared $program $claim $witness $profile))

(= (stage:frames compatible $lang $body) (stage:at-places $lang $body))
(= (stage:frames declared $lang $body) $body)
(= (stage:observing declared $goal) $goal)
(= (stage:observing compatible $goal) (compatible $goal))

(= (stage:inspect-in $frames (StageActions $source $lang $page $rows) (prove $types $x $op $y) $witness $profile)
   (let* (($program (StageActions $source $lang $page $rows))
          ((Pair $in $out) (gslt:path-sorts $types))
          ($from (gslt:probe-coordinate $program $in $x $profile))
          ($to (gslt:probe-coordinate $program $out $y $profile)))
     (case (Pair $from $to)
       (((Pair (Ok $a) (Ok $b))
         (case (stage:using $source $lang $page $profile)
           (((Ok $text)
             (let* (($question (prove $types $a $op $b))
                    ($body (stage:with-operands $text $lang $page $question))
                    ($focus (stage:frames $frames $lang $body))
                    ($path (stage:target $focus $rows $question "nil" trace)))
               (case (stage:replay $path $profile $witness)
                 (((Found $log $_ $_1) (Ok $log))
                  ((Exhausted $_2) (gslt:invalid "the path does not replay at this stage" $question))
                  ($other (TransportPending path-inspection $question))))))
            ($bad $bad))))
        ((Pair (Ok $_3) $bad) $bad)
        ((Pair $bad $_4) $bad)))))
