; Reading the inferences of a page through what computes its judgments.
;
; A page says when its judgments hold. A second page computes some of them. It
; has judgments of its own, which take what is known and give results, and for
; each of them an inference that says what the results mean:
;
;   MeansSorted . A:Expr, u:Level | sorted(A, u) |- A ≡ A : sort(u);
;
; Here a premise that asks for a judgment of the first page asks for its
; computation instead. Of the meanings that fit, the first is taken whose
; results are unknown where the premise stands. So "A ≡ A : sort(u)" becomes
; "sorted(A, u)" where u is unknown, and a comparison where u is known.
;
; A premise of the first page may assume something. The computation has judgments
; for its contexts, which no inference concludes, and what is assumed is told as
; one of them. An inference from the first page to the second says how:
;
;   AssumedDeclared . x:Expr, A:Expr | x ∈ A |- declared(x, A);
;   AssumedValued . x:Expr, v:Expr, A:Expr | x ∈ A, value(x, v, A) |- valued(x, v, A);
;
; Its last premise is what is assumed there, and the others are assumed around it.
;
; The judgments that are only computed lose their own inferences. An inference
; with a premise that nothing computes is left out and reported. Retain the
; input patterns of missing clauses. They can leave a search open but supply
; neither witnesses nor proofs of absence. A computation says
; what holds, and it can miss an answer. So a premise not J(a, ..) stays only where all
; inferences that J leads to stay as they are.

; ---- the ports ----

(= (gslt:first-ports $from $count)
   (if (== $count 0) LNil (LCons $from (gslt:first-ports (+ $from 1) (- $count 1)))))
(= (gslt:declared-inputs LNil) LNil)
(= (gslt:declared-inputs (LCons (djudgment $name $ports $inputs $observation) $rest))
   (LCons ($name (gslt:first-ports 0 $inputs)) (gslt:declared-inputs $rest)))
(= (gslt:chosen-inputs LNil) LNil)
(= (gslt:chosen-inputs (LCons ($name $ports) $rest))
   (LCons ($name (gslt:tuple-list $ports)) (gslt:chosen-inputs $rest)))
(= (gslt:ports-at $positions $i LNil $chosen) LNil)
(= (gslt:ports-at $positions $i (LCons $x $xs) $chosen)
   (let $rest (gslt:ports-at $positions (+ $i 1) $xs $chosen)
     (if (== (gslt:member $i $positions) $chosen) (LCons $x $rest) $rest)))
(= (gslt:input-positions $inputs $name)
   (case (gslt:lookup-type $inputs $name) (((some $positions) $positions) (none LNil))))
(= (gslt:input-values $inputs $name $arguments)
   (gslt:ports-at (gslt:input-positions $inputs $name) 0 $arguments True))
(= (gslt:result-values $inputs $name $arguments)
   (gslt:ports-at (gslt:input-positions $inputs $name) 0 $arguments False))

; ---- what is open ----

; OPEN are the unknowns of an inference that have no value yet where a premise stands.
(= (gslt:still-open $open LNil) $open)
(= (gslt:still-open LNil (LCons $name $names)) LNil)
(= (gslt:still-open (LCons $x $xs) (LCons $name $names))
   (if (gslt:member $x (LCons $name $names)) (gslt:still-open $xs (LCons $name $names))
       (LCons $x (gslt:still-open $xs (LCons $name $names)))))
(= (gslt:none-open $open LNil) True)
(= (gslt:none-open $open (LCons $name $names))
   (if (gslt:member $name $open) False (gslt:none-open $open $names)))
(= (gslt:values-known $open $values) (gslt:none-open $open (gslt:collect-fields gslt:names $values)))

; A result has a place of its own where it is an open unknown, possibly applied to distinct
; variables that are bound there.
(= (gslt:open-result $open $term)
   (case $term
     (((fvar $x) (gslt:member $x $open))
      ((apply invoke (LCons (fvar $x) $spine))
       (if (gslt:member $x $open)
           (case (gslt:bound-spine $spine)
             (((some $indices) (== (gslt:dedup $indices) $indices)) (none False)))
           False))
      ((lambda $hint $body) (gslt:open-result $open $body))
      ($other False))))
(= (gslt:open-results $open LNil) True)
(= (gslt:open-results $open (LCons $x $xs))
   (if (gslt:open-result $open $x) (gslt:open-results $open $xs) False))

; ---- the meanings ----

; The patterns fit if they are the terms once their unknowns have the values that they find there.
; No value is found below a binder. An unknown there can have the name of another one in the premise,
; so what stands there is compared with its values, too.
(= (gslt:fit $bound $patterns $terms)
   (case (gslt:fit-patterns $bound $patterns $terms)
     (((some $found)
       (let $names (gslt:context-names $found)
         (if (and (== (gslt:still-open (gslt:collect-fields gslt:names $patterns) $names) LNil)
                  (gslt:same (gslt:erase-list (gslt:edit-patterns
                               (InstantiateFormals $names (gslt:binding-values $found)) 0 $patterns))
                             (gslt:erase-list $terms)))
             (some $found) none)))
      (none none))))
(= (gslt:fit-pattern $bound $pattern $term)
   (case $pattern
     (((fvar $x) (if (gslt:is-none (gslt:lookup-type $bound $x)) (some (LCons ($x $term) $bound)) (some $bound)))
      ((apply $label $fields)
       (case $term
         (((apply $other $arguments) (if (gslt:same $label $other) (gslt:fit-patterns $bound $fields $arguments) none))
          ($_ none))))
      ($other (some $bound)))))
(= (gslt:fit-patterns $bound LNil LNil) (some $bound))
(= (gslt:fit-patterns $bound LNil (LCons $x $xs)) none)
(= (gslt:fit-patterns $bound (LCons $p $ps) LNil) none)
(= (gslt:fit-patterns $bound (LCons $p $ps) (LCons $x $xs))
   (case (gslt:fit-pattern $bound $p $x)
     (((some $more) (gslt:fit-patterns $more $ps $xs))
      (none none))))

(= (gslt:binding-values LNil) LNil)
(= (gslt:binding-values (LCons ($x $value) $rest)) (LCons $value (gslt:binding-values $rest)))

; The computation that means the given judgment, or none.  A meaning is of use only where the
; judgment determines everything that the computation takes and gives, and where the computation is
; all that it asks for.
(= (gslt:computation-of $meaning $head $arguments)
   (let (dinference $name $context $premises (judgment $meant $patterns)) $meaning
     (if (== $meant $head)
         (case $premises
           (((LCons (judgment $computed $results) LNil)
             (case (gslt:fit LNil $patterns $arguments)
               (((some $bound)
                 (if (== (gslt:still-open (gslt:collect-fields gslt:names $results) (gslt:context-names $bound)) LNil)
                     (some (judgment $computed
                       (gslt:edit-patterns (InstantiateFormals (gslt:context-names $bound) (gslt:binding-values $bound)) 0 $results)))
                     none))
                (none none))))
            ($more none)))
         none)))

; (Computing MEANINGS INPUTS COMPUTED CONCLUDED): the meanings, the inputs of each judgment, those
; that are only computed, and those that some inference concludes.
(= (gslt:computed-call (Computing LNil $inputs $computed $concluded) $open $head $arguments) none)
(= (gslt:computed-call (Computing (LCons $meaning $meanings) $inputs $computed $concluded) $open $head $arguments)
   (let $others (Computing $meanings $inputs $computed $concluded)
     (case (gslt:computation-of $meaning $head $arguments)
       (((some (judgment $call $values))
         (if (gslt:member $call $concluded)
             (if (and (gslt:values-known $open (gslt:input-values $inputs $call $values))
                      (gslt:open-results $open (gslt:result-values $inputs $call $values)))
                 (some (judgment $call $values))
                 (gslt:computed-call $others $open $head $arguments))
             (gslt:computed-call $others $open $head $arguments)))
        (none (gslt:computed-call $others $open $head $arguments))))))

; What is told where the given judgment is assumed, or none. KNOWN is what is assumed around it.
(= (gslt:computed-hypothesis (Computing LNil $inputs $computed $concluded) $known $head $arguments) none)
(= (gslt:computed-hypothesis (Computing (LCons $meaning $meanings) $inputs $computed $concluded) $known $head $arguments)
   (case (gslt:told-as $meaning $known $head $arguments)
     (((some (judgment $told $facts))
       (if (or (gslt:member $told $computed) (gslt:member $told $concluded))
           (gslt:computed-hypothesis (Computing $meanings $inputs $computed $concluded) $known $head $arguments)
           (some (judgment $told $facts))))
      (none (gslt:computed-hypothesis (Computing $meanings $inputs $computed $concluded) $known $head $arguments)))))
(= (gslt:told-as $meaning $known $head $arguments)
   (let (dinference $name $context $premises (judgment $told $facts)) $meaning
     (case (gslt:last-premise $premises)
       (((some ($before (judgment $meant $patterns)))
         (if (== $meant $head)
             (case (gslt:fit-known (gslt:fit LNil $patterns $arguments) $known $before)
               (((some $bound)
                 (let $names (gslt:context-names $bound)
                   (if (== (gslt:still-open (gslt:collect-fields gslt:names $facts) $names) LNil)
                       (some (judgment $told
                         (gslt:edit-patterns (InstantiateFormals $names (gslt:binding-values $bound)) 0 $facts)))
                       none)))
                (none none)))
             none))
        ($other none)))))
(= (gslt:last-premise LNil) none)
(= (gslt:last-premise (LCons $premise LNil)) (some (LNil $premise)))
(= (gslt:last-premise (LCons $premise (LCons $next $more)))
   (let (some ($before $last)) (gslt:last-premise (LCons $next $more)) (some ((LCons $premise $before) $last))))
; The first way in which all the premises are among the known facts, or none.
(= (gslt:fit-known none $known $premises) none)
(= (gslt:fit-known (some $bound) $known LNil) (some $bound))
(= (gslt:fit-known (some $bound) $known (LCons $premise $rest))
   (case $premise
     (((judgment $head $patterns) (gslt:fit-fact $bound $known $known $head $patterns $rest))
      ($other none))))
(= (gslt:fit-fact $bound LNil $known $head $patterns $rest) none)
(= (gslt:fit-fact $bound (LCons (judgment $other $arguments) $facts) $known $head $patterns $rest)
   (case (gslt:fit-known (if (== $other $head) (gslt:fit $bound $patterns $arguments) none) $known $rest)
     (((some $all) (some $all))
      (none (gslt:fit-fact $bound $facts $known $head $patterns $rest)))))
; The known facts below a new variable.
(= (gslt:known-below LNil) LNil)
(= (gslt:known-below (LCons (judgment $head $arguments) $rest))
   (LCons (judgment $head (gslt:edit-patterns (ShiftIndices 1) 0 $arguments)) (gslt:known-below $rest)))

; ---- the premises ----

; KNOWN is what is assumed around a premise.
(= (gslt:compute-premises $page $known $open LNil) (Computed LNil $open))
(= (gslt:compute-premises $page $known $open (LCons $premise $rest))
   (let* (((Computed $first $next) (gslt:compute-premise $page $known $open $premise))
          ((Computed $others $last) (gslt:compute-premises $page $known $next $rest)))
     (Computed (LCons $first $others) $last)))
(= (gslt:compute-premise (Computing $meanings $inputs $computed $concluded) $known $open $premise)
   (let $page (Computing $meanings $inputs $computed $concluded)
     (case $premise
       (((judgment $head $arguments)
         (let $next (gslt:still-open $open (gslt:collect-fields gslt:names $arguments))
           (if (and (not (gslt:member $head $computed))
                    (gslt:values-known $open (gslt:input-values $inputs $head $arguments)))
               (Computed $premise $next)
               (case (gslt:computed-call $page $open $head $arguments)
                 (((some $call) (Computed $call $next))
                  (none (Computed (if (gslt:member $head $computed)
                                      (gslt:bad "nothing computes a premise" $premise) $premise)
                                  $next)))))))
        ((opening $hint $type $body)
         (let (Computed $inside $next) (gslt:compute-premises $page (gslt:known-below $known) $open $body)
           (Computed (opening $hint $type $inside) $next)))
        ((assuming (judgment $head $arguments) $body)
         (let* (((Computed $inside $next)
                   (gslt:compute-premises $page (LCons (judgment $head $arguments) $known) $open $body))
                ($fact (if (gslt:member $head $computed)
                           (case (gslt:computed-hypothesis $page $known $head $arguments)
                             (((some $call) $call)
                              (none (gslt:bad "no judgment stands for a hypothesis" (judgment $head $arguments)))))
                           (judgment $head $arguments))))
           (Computed (assuming $fact $inside) $next)))
        ; Neither a test nor what follows not finds a value.
        ($test (Computed $test $open))))))

; ---- the page ----

(= (gslt:unsearched (item $origin $label (dinference $name $context $premises $claim)))
   (item $origin $label (dinference $name $context (LCons search-cutoff LNil) $claim)))
(= (gslt:leave-open $item LNil) LNil)
(= (gslt:leave-open $item (LCons $x $xs))
   (if (== $item $x) (LCons (gslt:unsearched $item) $xs) (LCons $x (gslt:leave-open $item $xs))))
(= (gslt:searchable LNil) LNil)
(= (gslt:searchable (LCons (dinference $name $ctx $ps $goal) $more))
   (let $tail (gslt:searchable $more)
     (if (== $ps (LCons search-cutoff LNil)) $tail (LCons (dinference $name $ctx $ps $goal) $tail))))

; Q implies P allows a proof of Q to discharge P. Without the converse,
; exhausting Q leaves open the other ways of proving P. The extra case
; has the original input pattern and cannot return a value.
(= (gslt:uncovered $prefix $item $others)
   (let (item $origin $label (dinference $name $context $premises $claim)) $item
     (let $key (str:concat $prefix $name)
       (LCons (item $origin (lbl inference $key)
                (dinference $key $context (LCons search-cutoff LNil) $claim)) $others))))

(= (gslt:compute-items $page $prefix LNil) (Computed LNil LNil))
(= (gslt:compute-items (Computing $meanings $inputs $computed $concluded) $prefix (LCons (item $origin $label $body) $rest))
   (let* (($page (Computing $meanings $inputs $computed $concluded))
          ((Computed $others $left) (gslt:compute-items $page $prefix $rest)))
     (case $body
       (((dinference $name $context $premises (judgment $head $arguments))
         (if (gslt:member $head $computed) (Computed (LCons (gslt:unsearched (item $origin $label $body)) $others) $left)
             (let (Computed $asked $_)
                  (gslt:compute-premises $page LNil
                    (gslt:still-open (gslt:inference-names $context)
                      (gslt:collect-fields gslt:names (gslt:input-values $inputs $head $arguments))) $premises)
               (case (gslt:bad-in $asked)
                 (((some $bad) (Computed (LCons (gslt:unsearched (item $origin $label $body)) $others) (LCons ($name $bad) $left)))
                  (none (Computed (LCons (item $origin $label (dinference $name $context $asked (judgment $head $arguments)))
                                    (if (== $asked $premises) $others
                                        (gslt:uncovered $prefix (item $origin $label $body) $others))) $left)))))))
        ((dformation $_1 $_2) (Computed $others $left))
        ($other (Computed (LCons (item $origin $label $other) $others) $left))))))

(= (gslt:concluded-judgments LNil) LNil)
(= (gslt:concluded-judgments (LCons (dinference $name $context $premises (judgment $head $arguments)) $rest))
   (LCons $head (gslt:concluded-judgments $rest)))

; The inferences that the outermost theory adds, which stand last, are the meanings. The others are
; the page. COMPUTED are the judgments whose own inferences are left out, and CHOSEN gives the
; inputs of judgments that the page declares without results.
(= (gslt:last-instance $found LNil) $found)
(= (gslt:last-instance $found (LCons (item (origin $instance $kind $name) $label $body) $rest))
   (gslt:last-instance (if (== $kind inference) $instance $found) $rest))
(= (gslt:own-inferences $instance LNil) LNil)
(= (gslt:own-inferences $instance (LCons (item (origin $of $kind $name) $label $body) $rest))
   (let $others (gslt:own-inferences $instance $rest)
     (if (and (== $kind inference) (== $of $instance)) (LCons $body $others) $others)))
(= (gslt:other-items $instance LNil) LNil)
(= (gslt:other-items $instance (LCons (item (origin $of $kind $name) $label $body) $rest))
   (let $others (gslt:other-items $instance $rest)
     (if (and (== $kind inference) (== $of $instance)) $others
         (LCons (item (origin $of $kind $name) $label $body) $others))))

(= (gslt:computing-page (gvalue $items $exports $origins $collections $bare) $computed $chosen)
   (let* (($instance (gslt:last-instance none $items))
          ($page (gslt:other-items $instance $items))
          ($inputs (gslt:append (gslt:chosen-inputs $chosen)
                     (gslt:declared-inputs (gslt:items-of-kind judgment $page))))
          ((Computed $asked $lost)
            (gslt:compute-items
              (Computing (gslt:own-inferences $instance $items) $inputs $computed
                         (gslt:concluded-judgments (gslt:items-of-kind inference $page)))
              (gslt:unused-rule-prefix "Uncovered:" (gslt:transform-rule-names $items)) $page))
          ((Computed $kept $left)
            (if (== (gslt:first-absence $asked) none) (Computed $asked $lost)
                (let $declared (gslt:declared-in $page)
                  (gslt:sure-absences $declared (gslt:edges-between $page $declared) $page $computed $asked $lost)))))
     (Computed (gvalue (if (gslt:any-test (gslt:items-of-kind inference $kept)) $kept (gslt:without-equations $kept))
                       $exports $origins $collections $bare) $left)))

; An inference with not J(a, ..) stays if J leads only to judgments with all their inferences as they are written.
; One that is left out can make others unsure.
(= (gslt:edges-between $page $declared)
   (gslt:str-map-build (gslt:asked-edges $declared
     (gslt:computed-edges (gslt:read-judgment-ports LNil (gslt:items-of-kind judgment $page))))))
(= (gslt:sure-absences $declared $edges $page $computed $kept $left)
   (case (gslt:unsure $edges (gslt:append $computed (gslt:changed-judgments $kept $page)) $kept)
     ((none (Computed $kept $left))
      ((some $item $name $premise)
       (gslt:sure-absences $declared $edges $page $computed (gslt:leave-open $item $kept)
         (LCons ((gslt:asking-name $name $declared) (gslt:bad "a computation can miss an answer" (absent $premise))) $left))))))
(= (gslt:changed-judgments $kept LNil) LNil)
(= (gslt:changed-judgments $kept (LCons (item $origin $label $body) $rest))
   (let $more (gslt:changed-judgments $kept $rest)
     (case $body
       (((dinference $name $context $premises (judgment $head $arguments))
         (if (gslt:member (item $origin $label $body) $kept) $more (LCons $head $more)))
        ($other $more)))))
(= (gslt:unsure $edges $changed LNil) none)
(= (gslt:unsure $edges $changed (LCons (item $origin $label $body) $rest))
   (case $body
     (((dinference $name $context $premises $conclusion)
       (case (gslt:unsure-premise $edges $changed (condition:absences $premises))
         ((none (gslt:unsure $edges $changed $rest))
          ((some $premise) (some (item $origin $label $body) $name $premise)))))
      ($other (gslt:unsure $edges $changed $rest)))))
(= (gslt:unsure-premise $edges $changed LNil) none)
(= (gslt:unsure-premise $edges $changed (LCons (judgment $name $arguments) $calls))
   (if (gslt:any-member (gslt:leads-to $edges (LCons $name LNil) LNil) $changed) (some (judgment $name $arguments))
       (gslt:unsure-premise $edges $changed $calls)))

; Where no premise compares two terms up to the equations, the equations are not used.
(= (gslt:any-test LNil) False)
(= (gslt:any-test (LCons (dinference $name $context $premises $conclusion) $rest))
   (if (gslt:tests-in $premises) True (gslt:any-test $rest)))
(= (gslt:tests-in LNil) False)
(= (gslt:tests-in (LCons $premise $rest))
   (if (case $premise
         (((judgment $head $arguments) False)
          (search-cutoff False)
          ((opening $hint $type $body) (gslt:tests-in $body))
          ((assuming $fact $body) (gslt:tests-in $body))
          ((absent $call) False)
          ($test True)))
       True (gslt:tests-in $rest)))
(= (gslt:without-equations LNil) LNil)
(= (gslt:without-equations (LCons (item $origin $label $body) $rest))
   (case $body
     (((dequation $_) (gslt:without-equations $rest))
      ($other (LCons (item $origin $label $body) (gslt:without-equations $rest))))))

; ---- how it is asked ----

; The page's strategy for questions, as the module reader gives it: the positions that are given,
; and words. "computed: eq, level;" names the judgments that are asked only through their
; computations. "helper: all;" and "*: first;" say what a question wants of the named judgment and of
; every other: all its answers, or the first. "Unfold: 2000;" is the allowance of an inference: after so
; many units the inferences behind it are tried as well.
(= (gslt:question-strategies $theory $name LNil) LNil)
(= (gslt:question-strategies $theory $name (LCons $block $blocks))
   (let $others (gslt:question-strategies $theory $name $blocks)
     (if (and (strategy:question-block (gslt:label $block))
              (and (== (strategy:name (gslt:child $block 0)) $name) (== (strategy:path (gslt:child $block 1)) $theory)))
         (LCons (Questions (gslt:child $block 2) (gslt:child $block 3) (gslt:child $block 4)) $others)
         $others)))

; What is given must be written once for each argument of a declared judgment.
(= (gslt:given-choices $declared LNil) LNil)
(= (gslt:given-choices $declared (LCons (given $name $positions $count) $rest))
   (LCons (case (gslt:declared-judgment $name $declared)
            (((some (djudgment $_ (PortTelescope $names $types) $inputs $observation))
              (if (== (gslt:length $types) $count) ($name (gslt:list-to-tuple $positions))
                  (gslt:bad "the strategy gives a judgment another number of arguments" $name)))
             ($other (gslt:bad "the strategy speaks of an undeclared judgment" $name))))
          (gslt:given-choices $declared $rest)))
(= (gslt:declared-judgment $name LNil) none)
(= (gslt:declared-judgment $name (LCons (djudgment $head $ports $inputs $observation) $rest))
   (if (== $head $name) (some (djudgment $head $ports $inputs $observation)) (gslt:declared-judgment $name $rest)))

; The allowances of a strategy, each with the judgment that its inference concludes. An inference
; that is not in the program can have none.
(= (gslt:units-of LNil) LNil)
(= (gslt:units-of (LCons (word $label $words) $rest))
   (let* (($others (gslt:units-of $rest)) ($again (gslt:words-of $label $rest)))
     (if (not (gslt:counts-units $words)) $others
         (LCons (case ($again $words)
                  (((none (LCons (units $count) LNil)) ($label $count))
                   ($_ (gslt:bad "an inference has one allowance" $label))))
                $others))))
(= (gslt:counts-units LNil) False)
(= (gslt:counts-units (LCons $word $words)) (case $word (((units $count) True) ($_ (gslt:counts-units $words)))))
(= (gslt:concluded-by $name LNil) none)
(= (gslt:concluded-by $name (LCons (dinference $label $context $premises (judgment $head $arguments)) $rest))
   (if (== $label $name) (some $head) (gslt:concluded-by $name $rest)))
(= (gslt:allowances $inferences LNil) LNil)
(= (gslt:allowances $inferences (LCons $entry $rest))
   (LCons (case $entry
            ((($name $units)
              (if (> $units 0)
                  (case (gslt:concluded-by $name $inferences)
                    (((some $head) (Allowance $head $name $units))
                     (none (gslt:bad "an allowance is for an inference of the program" $name))))
                  (gslt:bad "an allowance is a positive number of units" $name)))
             ($bad $bad)))
          (gslt:allowances $inferences $rest)))
(= (gslt:allowances-for $name LNil) LNil)
(= (gslt:allowances-for $name (LCons (Allowance $head $label $units) $rest))
   (let $others (gslt:allowances-for $name $rest)
     (if (== $head $name) (LCons ($label $units) $others) $others)))

; A judgment that no inference concludes stands only in contexts. It is looked up there, wherever it
; stands, and not asked.
(= (gslt:wanted $words $concluded $name)
   (if (not (gslt:member $name $concluded)) all
       (case (gslt:words-of $name $words)
         (((some (LCons "all" LNil)) all)
          ((some (LCons "first" LNil)) first)
          (none (case (gslt:words-of "*" $words) (((some (LCons "first" LNil)) first) ($_ all))))
          ($other (gslt:bad "a question wants all answers of a judgment or the first" $name))))))
(= (gslt:wanted-with $wanted $allowances)
   (case $wanted
     ((first (First $allowances))
      (all (if (== $allowances LNil) ordinary
               (gslt:bad "an allowance is for a judgment whose first answer is wanted" $allowances)))
      ($bad $bad))))
(= (gslt:want-items $words $concluded $allowances LNil) LNil)
(= (gslt:want-items $words $concluded $allowances (LCons (item $origin $label $body) $rest))
   (LCons (item $origin $label
            (case $body
              (((djudgment $name $ports $inputs $observation)
                (if (== $observation ordinary)
                    (djudgment $name $ports $inputs
                      (gslt:wanted-with (gslt:wanted $words $concluded $name) (gslt:allowances-for $name $allowances)))
                    $body))
               ($other $other))))
          (gslt:want-items $words $concluded $allowances $rest)))

(= (gslt:compile-computing $path $theory $library $strategy)
   (case (gslt:read-theory-in $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (gslt:compute-with-blocks $name $value $blocks $theory $strategy))
      ($refused $refused))))
; An extension can use the question strategy of its base. Only the strategy
; comes from the second document. The inferences and all checks on modes,
; arithmetic and allowances are those of the selected theory.
(= (gslt:compile-using $path $theory $library $base $owner $strategy)
   (case (gslt:read-theory-in $base $owner $library)
     (((gslt:theory-document $_name $_base $blocks)
       (case (gslt:read-theory-in $path $theory $library)
         (((gslt:theory-document $name $value $_blocks)
           (gslt:compute-with-blocks $name $value $blocks $owner $strategy))
          ($refused $refused))))
      ($refused $refused))))
(= (gslt:compute-with-blocks $name $value $blocks $theory $strategy)
   (case (gslt:question-strategies $theory $strategy $blocks)
     (((LCons (Questions $given $words $numbers) LNil)
       (case (scheme:elaborate $value)
         (((Ok $plain $_) (gslt:compile-asked $name $plain $given $words $numbers))
          ((gslt:bad $reason $detail) (gslt:refused $reason $detail))
          ($unread $unread))))
      (LNil (gslt:refused "no such strategy for questions" ($theory $strategy)))
      ($many (gslt:refused "two strategies have one name" ($theory $strategy))))))
(= (gslt:compile-asked $name (gvalue $items $exports $origins $collections $bare) $given $words $numbers)
   (let $chosen (gslt:given-choices (gslt:items-of-kind judgment $items) $given)
     (case (gslt:bad-in $chosen)
       (((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
        (none
         (let* (((Computed (gvalue $kept $more $from $sets $rest) $left)
                  (gslt:computing-page (gvalue $items $exports $origins $collections $bare) (gslt:named-words "computed" $words) $chosen))
                ($inferences (gslt:searchable (gslt:items-of-kind inference $kept)))
                ($allowances (gslt:allowances $inferences (gslt:units-of $words)))
                ($asked (case (gslt:bad-in $allowances)
                          (((some $bad) $bad)
                           (none (if (== $inferences LNil) (gslt:bad "the program has no inferences" $name)
                                     (gslt:want-items $words (gslt:concluded-judgments $inferences) $allowances $kept)))))))
           (case (gslt:bad-in $asked)
             (((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
              (none
               (case (gslt:transform-presentation $name (gvalue $asked $more $from $sets $rest) ())
                 (((Presentation $language $page)
                   (let $computes (gslt:number-lines $numbers (gslt:language-terms $language)
                                    (gslt:append (gslt:chosen-inputs $chosen) (gslt:declared-inputs (gslt:items-of-kind judgment $items)))
                                    (gslt:items-of-kind judgment $kept) (gslt:concluded-judgments $inferences))
                     (case (gslt:bad-in $computes)
                       (((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
                        (none
                         (case (gslt:transform-theory-observing $language $page $chosen)
                           (((Compiled $rules $frames $text) (Compiled $rules $frames (str:concat $text $computes) $left))
                            ($refused $refused))))))))
                  ($refused $refused))))))))))))

; ---- what the machine computes ----

; The strategy names the constructors that write numbers: zero, twice a number, twice a number and one, and where an
; operation takes digits, those for zero and one. For a judgment about numbers it names an operation of the machine.
; The program then says both, and the inferences of the judgment stay in it:
;
;   sum(a, b, _) by sum;                              (compute (sum $a $b) (sum $a $b))
;   gives((Digitwise i j k), a, b, _) by digitwise;   (compute (gives ("Digitwise" $i $j $k) $a $b) (digitwise $i $j $k $a $b))
;
; The operation takes the variables of the known arguments in the order in which they are written.
(= (gslt:number-lines none $terms $inputs $declared $concluded) "")
(= (gslt:number-lines (some ($digits $rows)) $terms $inputs $declared $concluded)
   (let* (($names (gslt:digit-names $digits $terms))
          ($lines (gslt:computed-lines $terms $inputs $declared $concluded $rows LNil)))
     (case (gslt:bad-in ($names $lines))
       (((some $bad) $bad)
        (none (if (or (== (gslt:length $digits) 3) (== (gslt:length $digits) 5))
                  (gslt:joined-text (LCons "(binary-digits" (gslt:append $names (LCons ")\n" $lines))))
                  (gslt:bad "numbers are written with zero, twice a number and twice a number and one" (gslt:length $digits))))))))
(= (gslt:joined-text LNil) "")
(= (gslt:joined-text (LCons $text $texts)) (str:concat $text (gslt:joined-text $texts)))

(= (gslt:digit-names LNil $terms) LNil)
(= (gslt:digit-names (LCons $digit $digits) $terms)
   (LCons (case $digit
            (((digit-term $name) (if (gslt:has-fields $name 0 $terms) (gslt:format " ({})" (repr $name))
                                     (gslt:bad "a digit in brackets is a constructor without an argument" $name)))
             ((digit-head $name) (if (gslt:has-fields $name 1 $terms) (gslt:format " {}" (repr $name))
                                     (gslt:bad "a digit is a constructor with one argument" $name)))))
          (gslt:digit-names $digits $terms)))
(= (gslt:has-fields $name $count $terms)
   (case (gslt:find-rule $name $terms)
     (((some (grule $label $sort $parameters $syntax $rule)) (== (gslt:length $parameters) $count))
      (none False))))

(= (gslt:computed-lines $terms $inputs $declared $concluded LNil $seen) LNil)
(= (gslt:computed-lines $terms $inputs $declared $concluded (LCons (computed-by $name $arguments $operation) $rows) $seen)
   (LCons (gslt:computed-line $terms $inputs $declared $concluded $name $arguments $operation $seen)
          (gslt:computed-lines $terms $inputs $declared $concluded $rows (LCons $name $seen))))
(= (gslt:computed-line $terms $inputs $declared $concluded $name $arguments $operation $seen)
   (case (gslt:declared-judgment $name $declared)
     (((some (djudgment $_ (PortTelescope $names $types) $count $observation))
       (let $known (gslt:known-positions $arguments 0)
         (if (not (== (gslt:length $types) (gslt:length $arguments)))
             (gslt:bad "the strategy gives a judgment another number of arguments" $name)
         (if (not (== $known (gslt:in-order (gslt:input-positions $inputs $name) 0 (gslt:length $arguments))))
             (gslt:bad "the machine finds the arguments that are not given" $name)
         (if (not (gslt:member $name $concluded))
             (gslt:bad "the machine answers only what inferences derive" $name)
         (if (gslt:member $name $seen)
             (gslt:bad "one operation answers a judgment" $name)
             (gslt:computed-text $terms $name $arguments $operation)))))))
      ($none (gslt:bad "the strategy speaks of an undeclared judgment" $name)))))
(= (gslt:known-positions LNil $i) LNil)
(= (gslt:known-positions (LCons $argument $arguments) $i)
   (let $more (gslt:known-positions $arguments (+ $i 1)) (if (== $argument found) $more (LCons $i $more))))
(= (gslt:in-order $positions $i $count)
   (if (== $i $count) LNil
       (let $more (gslt:in-order $positions (+ $i 1) $count) (if (gslt:member $i $positions) (LCons $i $more) $more))))

(= (gslt:computed-text $terms $name $arguments $operation)
   (let* (($patterns (gslt:known-patterns $terms $arguments)) ($variables (gslt:known-variables $arguments)))
     (case (gslt:bad-in $patterns)
       (((some $bad) $bad)
        (none
         (if (== (gslt:dedup $variables) $variables)
             (gslt:format "(compute ({}{}) ({}{}))\n" $name (gslt:joined-text $patterns) $operation (gslt:variables-text $variables))
             (gslt:bad "a variable stands once among the known arguments" $name)))))))
(= (gslt:known-patterns $terms LNil) LNil)
(= (gslt:known-patterns $terms (LCons $argument $arguments))
   (let $more (gslt:known-patterns $terms $arguments)
     (case $argument
       ((found $more)
        ((known $x) (LCons (gslt:format " ${}" $x) $more))
        ((known-parts $constructor $parts)
         (LCons (if (gslt:has-fields $constructor (gslt:length $parts) $terms)
                    (gslt:format " ({}{})" (repr $constructor) (gslt:variables-text $parts))
                    (gslt:bad "a known argument is a variable or a constructor with a variable for each argument" $constructor))
                $more))))))
(= (gslt:known-variables LNil) LNil)
(= (gslt:known-variables (LCons $argument $arguments))
   (let $more (gslt:known-variables $arguments)
     (case $argument
       ((found $more) ((known $x) (LCons $x $more)) ((known-parts $constructor $parts) (gslt:append $parts $more))))))
(= (gslt:variables-text LNil) "")
(= (gslt:variables-text (LCons $x $xs)) (str:concat (gslt:format " ${}" $x) (gslt:variables-text $xs)))
