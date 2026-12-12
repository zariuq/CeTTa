; Transactional search over Transform firings on live CeTTa spaces.
; (tcalc:commit-first PLAN ANSWER) returns the first successful instantiation of
; ANSWER and publishes the writes of that path together. An exhausted plan fails.
; A plan is an ordered list of (read S P), (take S P), (make S T), (absent S P),
; (fail), or (choose LEFT RIGHT), where LEFT and RIGHT are plans. A choice runs its
; continuation inside each attempted transaction. A matched value is shared
; by all later operations and the answer.

!(import! &self (library lib_transform))

(: tcalc:commit-first (-> Atom Atom %Undefined%))
(= (tcalc:commit-first $plan $answer)
   (if (tc-control:valid $plan)
       (transaction (tc-control:walk $plan $answer))
       (Error $plan InvalidTransformPlan)))

; Validate the control spine before trying alternatives. Patterns, values and
; space operands are held guest data, including variables bound by earlier reads.
(= (tc-control:valid $plan)
   (if (== (get-metatype $plan) Expression)
       (if (== $plan ()) True
           (let ($op $rest) (decons-atom $plan)
             (if (tc-control:valid-step $op) (tc-control:valid $rest) False)))
       False))

(= (tc-control:valid-step $op)
   (if (== (get-metatype $op) Expression)
       (if (== $op (fail)) True
         (if (== (size-atom $op) 3)
           (let ($name $args) (decons-atom $op)
             (if (== (get-metatype $name) Symbol)
                 (if (== $name choose)
                     (let ($left $right) $args
                       (if (tc-control:valid $left) (tc-control:valid $right) False))
                     (is-member $name (read take make absent)))
                 False))
           False))
       False))

(= (tc-control:walk $plan $answer)
   (if (== $plan ()) $answer
     (let ($first $rest) (decons-atom $plan)
       (tc-control:step $first $rest $answer))))

(= (tc-control:step (fail) $rest $answer) (empty))

(= (tc-control:step (choose $left $right) $rest $answer)
   (let $path (superpose ($left $right))
     (transaction (let $full (tc-control:append $path $rest) (tc-control:walk $full $answer)))))

(= (tc-control:append $prefix $suffix)
   (if (== $prefix ()) $suffix
     (let ($op $ops) (decons-atom $prefix)
       (let $tail (tc-control:append $ops $suffix) (cons-atom $op $tail)))))

(= (tc-control:step (read $space $pattern) $rest $answer)
   (tc-control:match read $space $pattern $rest $answer))
(= (tc-control:step (take $space $pattern) $rest $answer)
   (tc-control:match take $space $pattern $rest $answer))

; Propose without consuming. Each witness gets a separate working image for
; its firing and remaining goals. A failed tail leaves the next witness viable.
(= (tc-control:match $mode $space $pattern $rest $answer)
   (let $candidates (tf:propose $space (($mode $pattern)) (tc-control:next $rest $answer))
     (let (tf:cand (($use $where $atom))) (superpose $candidates)
       (transaction
         (let (tf:fired ((tc-control:next $tail $value)))
              (tf:fire $space (($use $where $atom) (tf:as $pattern $atom))
                (tc-control:next $rest $answer))
           (tc-control:walk $tail $value))))))

(= (tc-control:step (make $space $term) $rest $answer)
   (let $_made (add-atom $space $term) (tc-control:walk $rest $answer)))

(= (tc-control:step (absent $space $pattern) $rest $answer)
   (let (tf:fired ((tc-control:continue))) (tf:fire $space ((absent $pattern)) (tc-control:continue))
     (tc-control:walk $rest $answer)))

; Prepare a one-shot search over the specified live sources and destinations.
; Each listed space is a dependency of the whole search. An action can use a
; variable bound to a space provided that the space belongs to this set.
; (tcalc:resume-work WORK FUEL) can return (TCalc:Paused WORK),
; (TCalc:Committed ANSWER), TCalc:Exhausted or TCalc:Stale. Supply the work
; returned by prepare-work. Each successful answer publishes once.
!(import! &self (library work))

(: tcalc:prepare-work (-> Atom Atom Atom %Undefined%))
(: tcalc:resume-work (-> %Undefined% Number %Undefined%))
(: tc-control:search (-> Atom Atom Atom %Undefined%))
(: tc-control:protect (-> Atom Atom %Undefined%))
(: tc-control:valid (-> Atom %Undefined%))
(: tc-control:valid-step (-> Atom %Undefined%))

(= (tc-control:capture $sources)
   (if (== (get-metatype $sources) Expression)
     (if (== $sources ()) (TCalc:Sources ())
       (let ($s $ss) (decons-atom $sources)
         (case (work:source-epoch $s)
           (((Work:SourceEpoch $id $rev $deps)
             (case (tc-control:capture $ss)
               (((TCalc:Sources $tail)
                 (let $full (cons-atom ($s (Work:SourceEpoch $id $rev $deps)) $tail)
                   (TCalc:Sources $full)))
                ($error $error))))
            ($fault (Error $s $fault))))))
     (Error $sources InvalidTransformSources)))

(= (tc-control:current $caps)
   (if (== $caps ()) True
     (let (($s $e) $tail) (decons-atom $caps)
       (if (== (work:source-status $s $e) Work:Current) (tc-control:current $tail) False))))
(= (tc-control:pin $caps)
   (if (== $caps ()) True
     (let (($s $e) $tail) (decons-atom $caps)
       (if (== (work:source-status $s (Work:Require $e)) Work:Current) (tc-control:pin $tail) False))))
(= (tc-control:licensed $s $caps)
   (if (== $caps ()) False
     (let (($_ $e) $tail) (decons-atom $caps)
       (if (== (work:source-status $s (Work:Require $e)) Work:Current) True (tc-control:licensed $s $tail)))))

; Annotate each action with its space grant, preserving the original matcher,
; branch-local substitutions, backtracking and atomic transaction.
(= (tc-control:protect $plan $caps)
   (if (== $plan ()) ()
     (let ($op $ops) (decons-atom $plan)
       (let $rest (tc-control:protect $ops $caps)
         (case $op
           (((choose $l $r)
             (let* (($ll (tc-control:protect $l $caps)) ($rr (tc-control:protect $r $caps)))
               (cons-atom (choose $ll $rr) $rest)))
            ((fail) (cons-atom (fail) $rest))
            (($mode $s $p)
             (let $tail (cons-atom $op $rest) (cons-atom (source-guard $s $caps) $tail)))))))))
(= (tc-control:step (source-guard $s $caps) $rest $answer)
   (if (tc-control:licensed $s $caps) (tc-control:walk $rest $answer) (empty)))
(= (tc-control:search $caps $plan $answer)
   (tc-control:search $caps $plan $answer no-epoch))

(= (tc-control:search $caps $plan $answer $publication)
   (transaction (if (tc-control:pin $caps)
                 (tc-control:walk-publication $publication $plan $answer)
                 (empty))))

(= (tc-control:walk-publication no-epoch $plan $answer)
   (tc-control:walk $plan $answer))

; The request is made in the publishing transaction. Inner choices can
; succeed or roll back without publishing this receipt.
(= (tc-control:walk-publication (capture-epoch $space $expected) $plan $answer)
   (let $requested (work:source-after-commit $space $expected)
     (case $requested
       (((Work:CommitEpoch $receipt)
         (tc-control:walk $plan (TCalc:Publication $answer $receipt)))
        (Work:Changed TCalc:PublicationStale)
        ($fault (TCalc:PublicationFault $fault))))))

(= (tcalc:prepare-work $sources $plan $answer)
   (if (tc-control:valid $plan)
     (case (tc-control:capture $sources)
       (((TCalc:Sources $caps)
         (let* (($protected (tc-control:protect $plan $caps))
                ($handle (work-new (tc-control:search $caps $protected $answer))))
           (TCalc:Work $caps $handle)))
        ($error $error)))
     (Error $plan InvalidTransformPlan)))

(= (tcalc:resume-work (TCalc:Work $caps $h) $budget)
   (if (tc-control:current $caps)
     (if (== $budget 0) (TCalc:Paused (TCalc:Work $caps $h))
       (let $_ (work-budget $h $budget)
         (let $r (catch (work-take $h 1))
           (case $r
             (((taken ($x) $status) (let $_ (work-cancel $h) (TCalc:Committed $x)))
              ((taken () paused) (TCalc:Paused (TCalc:Work $caps $h)))
              ((taken () complete) (if (tc-control:current $caps) TCalc:Exhausted TCalc:Stale))
              ($error (if (tc-control:current $caps) $error (let $_ (work-cancel $h) TCalc:Stale))))))))
     (let $_ (work-cancel $h) TCalc:Stale)))
