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
; The judgments that are only computed lose their own inferences. A plan
; records each missing computation. Only a complete plan supplies a program.
; A computation says what holds, and it can miss an answer. So a premise
; not J(a, ..) stays only where all inferences that J leads to stay as they are.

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

; Prefer the directional computation, so a dedicated check still
; takes precedence over comparing a synthesized result. A computation
; of a required judgment can also produce a structured or constrained
; result. In that case the caller compares the result on return.
(= (gslt:computed-call (Computing $meanings $inputs $computed $concluded $rules) $open $head $arguments)
   (gslt:choose-computation $meanings $inputs $concluded $open $head $arguments
     (gslt:member $head $computed) none))
(= (gslt:choose-computation LNil $inputs $concluded $open $head $args $required $later) $later)
(= (gslt:choose-computation (LCons $meaning $rest) $inputs $concluded $open $head $args $required $later)
   (let $route (case (gslt:computation-of $meaning $head $args)
                (((some (judgment $j $values))
                  (if (gslt:member $j $concluded)
                      (gslt:rank-computation $inputs $open $j $values $required $later)
                      $later))
                 (none $later)))
     (case $route
       (((Ready $result) $result)
        ($next (gslt:choose-computation $rest $inputs $concluded $open $head $args $required $next))))))

; A missing input is an existential at the rule's own telescope. Use
; that route only if no interpretation has all its inputs. Never put
; an open input into a first-answer frame and let one alternative bind
; another's variables.
(= (gslt:rank-computation $inputs $open $j $values $required $later)
   (let* (($args (gslt:input-values $inputs $j $values))
          ($missing (gslt:shared-names $open (gslt:names-list $args)))
          ($call (Found (judgment $j $values) $missing)))
     (if (== $missing LNil)
         (if (gslt:open-results $open (gslt:result-values $inputs $j $values))
             (Ready $call)
             (if $required (case $later (((Found $_ LNil) $later) ($other $call))) $later))
         (if (and $required (== $later none)) $call $later))))

; What is told where the given judgment is assumed, or none. KNOWN is what is assumed around it.
(= (gslt:computed-hypothesis (Computing LNil $inputs $computed $concluded $rules) $known $head $arguments) none)
(= (gslt:computed-hypothesis (Computing (LCons $meaning $meanings) $inputs $computed $concluded $rules) $known $head $arguments)
   (case (gslt:told-as $meaning $known $head $arguments)
     (((some (judgment $told $facts))
       (if (or (gslt:member $told $computed) (gslt:member $told $concluded))
           (gslt:computed-hypothesis (Computing $meanings $inputs $computed $concluded $rules) $known $head $arguments)
           (some (judgment $told $facts))))
      (none (gslt:computed-hypothesis (Computing $meanings $inputs $computed $concluded $rules) $known $head $arguments)))))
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

; A hypothesis can supply the missing premise of an assumption
; translation together with facts established earlier in this scope.
; Require a complete instance of an authored rule. Nothing follows
; from an unfilled context, a negative condition, or an inner scope.
(= (gslt:consequences $known LNil) LNil)
(= (gslt:consequences $known (LCons (dinference $name $context $ps (judgment $j $args)) $rest))
   (let $tail (gslt:consequences $known $rest)
     (case (gslt:fit-known (some LNil) $known $ps)
       (((some $found)
         (let $vars (gslt:context-names $found)
           (if (gslt:all-member (gslt:inference-names $context) $vars)
               (LCons (judgment $j (gslt:edit-patterns
                        (InstantiateFormals $vars (gslt:binding-values $found)) 0 $args)) $tail)
               $tail)))
        (none $tail)))))
(= (gslt:assumed-computation $page $rules $known $head $arguments)
   (case (gslt:computed-hypothesis $page $known $head $arguments)
     ((none
       (let* (($inside (LCons (judgment $head $arguments) $known))
              ($facts (gslt:append $known (gslt:consequences $inside $rules))))
         (gslt:computed-hypothesis $page $facts $head $arguments)))
      ($direct $direct))))

; ---- the premises ----

; Only earlier direct judgments are available outside a local block.
; Missing rule variables are generated once, outside any fresh binder.
(= (gslt:compute-premises $page $known $open LNil) (Asked LNil $open LNil))
(= (gslt:compute-premises $page $known $open (LCons $premise $rest))
   (let* (((Asked $first $next $needs) (gslt:compute-premise $page $known $open $premise))
          ($facts (case $premise (((judgment $j $args) (LCons $premise $known)) ($other $known))))
          ((Asked $others $last $more) (gslt:compute-premises $page $facts $next $rest)))
     (Asked (LCons $first $others) $last (gslt:append $needs $more))))
(= (gslt:compute-premise (Computing $meanings $inputs $computed $concluded $rules) $known $open $premise)
   (let $page (Computing $meanings $inputs $computed $concluded $rules)
     (case $premise
       (((judgment $head $arguments)
         (let $next (gslt:still-open $open (gslt:collect-fields gslt:names $arguments))
           (if (and (not (gslt:member $head $computed))
                    (gslt:values-known $open (gslt:input-values $inputs $head $arguments)))
               (Asked $premise $next LNil)
               (case (gslt:computed-call $page $open $head $arguments)
                 (((Found $call $needs) (Asked $call $next $needs))
                  (none (Asked (if (gslt:member $head $computed)
                                   (gslt:bad "nothing computes a premise" $premise) $premise)
                               $next LNil)))))))
        ((opening $hint $type $body)
         (let (Asked $inside $next $needs) (gslt:compute-premises $page (gslt:known-below $known) $open $body)
           (Asked (opening $hint $type $inside) $next $needs)))
        ((assuming (judgment $head $arguments) $body)
         (let* (((Asked $inside $next $needs)
                   (gslt:compute-premises $page (LCons (judgment $head $arguments) $known) $open $body))
                ($fact (if (gslt:member $head $computed)
                           (case (gslt:assumed-computation $page $rules $known $head $arguments)
                             (((some $call) $call)
                              (none (gslt:bad "no judgment stands for a hypothesis" (judgment $head $arguments)))))
                           (judgment $head $arguments))))
           (Asked (assuming $fact $inside) $next $needs)))
        ; Neither a test nor what follows not finds a value.
        ($test (Asked $test $open LNil))))))

(= (gslt:choose-inputs LNil $ps) $ps)
(= (gslt:choose-inputs (LCons $request $rest) $ps)
   (LCons (RuleTest $request) (gslt:choose-inputs $rest $ps)))

; ---- the page ----

; An inference that the computations cannot search. Only the view
; partial retains it, with its conclusion and an open premise. It has no
; witness and proves no absence. A question that meets it stays undecided
; if nothing else answers. No transform would ever fire for it, and the
; answers of the computation itself are those of the other inferences.
(= (gslt:unsearched (item $origin $label (dinference $name $context $premises $claim)))
   (item $origin $label (dinference $name $context (LCons search-cutoff LNil) $claim)))
(= (gslt:left-open $view $item $others)
   (if (== $view partial) (LCons (gslt:unsearched $item) $others) $others))
(= (gslt:leave-open $view $item LNil) LNil)
(= (gslt:leave-open $view $item (LCons $x $xs))
   (if (== $item $x) (gslt:left-open $view $item $xs) (LCons $x (gslt:leave-open $view $item $xs))))
(= (gslt:searchable LNil) LNil)
(= (gslt:searchable (LCons (dinference $name $ctx $ps $goal) $more))
   (let $tail (gslt:searchable $more)
     (if (== $ps (LCons search-cutoff LNil)) $tail (LCons (dinference $name $ctx $ps $goal) $tail))))

; Q implies P allows a proof of Q to discharge P. Without the converse,
; exhausting Q leaves open the other ways of proving P. The extra case
; has the original input pattern and cannot return a value.
(= (gslt:uncovered $view $prefix $item $others)
   (if (== $view partial)
       (let (item $origin $label (dinference $name $context $premises $claim)) $item
         (let $key (str:concat $prefix $name)
           (LCons (item $origin (lbl inference $key)
                    (dinference $key $context (LCons search-cutoff LNil) $claim)) $others)))
       $others))

; Transform requests an unbound input by an explicit operand call.
; In a declaration, the reader enumerates that very parameter at its
; declared type. An operand call is not a path premise in that grammar.
(= (gslt:incoming $view $needs $context $asked)
   (if (and (== $view actions) (not (== $needs LNil)))
       (gslt:choose-inputs (inhabitant:requests $needs $context) $asked) $asked))

(= (gslt:compute-items $view $page $prefix LNil) (Computed LNil LNil))
(= (gslt:compute-items $view (Computing $meanings $inputs $computed $concluded $rules) $prefix (LCons (item $origin $label $body) $rest))
   (let* (($page (Computing $meanings $inputs $computed $concluded $rules))
          ((Computed $others $left) (gslt:compute-items $view $page $prefix $rest)))
     (case $body
       (((dinference $name $context $premises (judgment $head $arguments))
         (if (gslt:member $head $computed) (Computed (gslt:left-open $view (item $origin $label $body) $others) $left)
             (let (Asked $asked $_ $needs)
                  (gslt:compute-premises $page LNil
                    (gslt:still-open (gslt:inference-names $context)
                      (gslt:collect-fields gslt:names (gslt:input-values $inputs $head $arguments))) $premises)
               (case (gslt:bad-in $asked)
                 (((some $bad) (Computed (gslt:left-open $view (item $origin $label $body) $others) (LCons ($name $bad) $left)))
                  (none (let $incoming (gslt:incoming $view $needs $context $asked)
                          (Computed (LCons (item $origin $label
                            (dinference $name $context $incoming (judgment $head $arguments)))
                              (if (== $asked $premises) $others
                                  (gslt:uncovered $view $prefix (item $origin $label $body) $others))) $left))))))))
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

(= (gslt:computing-page $view (gvalue $items $exports $origins $collections $bare) $computed $chosen $owner)
   (let* (($instance (case $owner ((none (gslt:last-instance none $items)) ((some $id) $id))))
          ($page (gslt:other-items $instance $items))
          ($inputs (gslt:append (gslt:chosen-inputs $chosen)
                     (gslt:declared-inputs (gslt:items-of-kind judgment $page))))
          ((Computed $asked $lost)
            (gslt:compute-items $view
              (Computing (gslt:own-inferences $instance $items) $inputs $computed
                         (gslt:concluded-judgments (gslt:items-of-kind inference $page))
                         (gslt:items-of-kind inference $page))
              (gslt:unused-rule-prefix "Uncovered:" (gslt:transform-rule-names $items)) $page))
          ((Computed $kept $left)
            (if (== (gslt:first-absence $asked) none) (Computed $asked $lost)
                (let $declared (gslt:declared-in $page)
                  (gslt:sure-absences $view $declared (gslt:edges-between $page $declared) $page $computed $asked $lost)))))
     (Computed (gvalue (if (gslt:any-test (gslt:items-of-kind inference $kept)) $kept (gslt:without-equations $kept))
                       $exports $origins $collections $bare) $left)))

; An inference with not J(a, ..) stays if J leads only to judgments with all their inferences as they are written.
; One that is left out can make others unsure.
(= (gslt:edges-between $page $declared)
   (gslt:str-map-build (gslt:asked-edges $declared
     (gslt:computed-edges (gslt:read-judgment-ports LNil (gslt:items-of-kind judgment $page))))))
(= (gslt:sure-absences $view $declared $edges $page $computed $kept $left)
   (case (gslt:unsure $edges (gslt:append $computed (gslt:changed-judgments $kept $page)) $kept)
     ((none (Computed $kept $left))
      ((some $item $name $premise)
       (gslt:sure-absences $view $declared $edges $page $computed (gslt:leave-open $view $item $kept)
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
          ((RuleTest $_) False)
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
   (case (gslt:computing-file $path $theory $library $strategy)
     (((ComputingPlan $program LNil) $program)
      ((ComputingPlan $_ (LCons $gap $rest))
       (cons-atom gslt:compile-computing ($path $theory $library $strategy)))
      ($other (gslt:reply-or-hold $other gslt:compile-computing ($path $theory $library $strategy))))))

; Inspect the candidate together with its unmet obligations. A preview
; cannot certify absence for a judgment with an omitted inference.
(= (gslt:computing-plan $path $theory $library $strategy)
   (gslt:reply-or-hold (gslt:computing-file $path $theory $library $strategy)
      gslt:computing-plan ($path $theory $library $strategy)))
(= (gslt:computing-file $path $theory $library $strategy)
   (case (gslt:computing-source $path $theory $library $strategy)
     (((AskedPage $language $page $chosen $left)
       (case (gslt:transform-theory-observing $language $page $chosen)
         (((Compiled $rules $frames $text) (ComputingPlan (Compiled $rules $frames $text) $left))
          ($other $other))))
      ($bad $bad))))

; The plan as declarations for queries about the judgments of the page.
; What the computations can miss is left open there, so a question they
; do not answer is undecided.
(= (gslt:computing-inferences $path $theory $library $strategy)
   (gslt:reply-or-hold (gslt:computing-view partial $path $theory $library $strategy)
      gslt:computing-inferences ($path $theory $library $strategy)))

; Keep the actual presentation and choices together. Both executable
; clauses and typed session ports are projections of this one value.
(= (gslt:computing-source $path $theory $library $strategy)
   (gslt:computing-view actions $path $theory $library $strategy))
; The answers of the computation, for a page whose premises are all computed
(= (gslt:compile-inference-answers $path $theory $library $strategy)
   (gslt:computing-view declarations $path $theory $library $strategy))
(= (gslt:computing-view $view $path $theory $library $strategy)
   (case (gslt:read-theory-file $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (gslt:apply-view $view $name $value $blocks $theory $strategy none))
      ($other $other))))
(= (gslt:compile-using $path $theory $library $base $owner $strategy)
   (gslt:compile-computing $path $theory $library (StrategyFrom $base $owner $library $strategy)))
(= (gslt:computation-reading $name $value $blocks $theory $strategy $owner)
   (gslt:apply-view actions $name $value $blocks $theory $strategy $owner))
; A theory extension borrows just the question strategy. The selected
; theory still supplies the rules, ports and arithmetic checks.
(= (gslt:apply-view $view $name $value $blocks $theory $strategy $owner)
   (case $strategy
     (((StrategyFrom $path $source $library $key)
       (case (gslt:read-theory-file $path $source $library)
         (((gslt:theory-document $_name $_base $base-blocks)
           (gslt:apply-strategy $view $name $value $base-blocks $source $key $owner))
          ($other $other))))
      ($local (gslt:apply-strategy $view $name $value $blocks $theory $local $owner)))))
(= (gslt:apply-strategy $view $name $value $blocks $theory $strategy $owner)
   (case (gslt:question-strategies $theory $strategy $blocks)
     (((LCons (Questions $given $words $numbers) LNil)
       (case (scheme:elaborate $value)
         (((Ok $plain $_) (gslt:asked-source $view $name $plain $given $words $numbers $owner))
          ((gslt:bad $reason $detail) (gslt:invalid $reason $detail))
          ($unread $unread))))
      (LNil (gslt:invalid "no such strategy for questions" ($theory $strategy)))
      ($many (gslt:invalid "two strategies have one name" ($theory $strategy))))))
(= (gslt:asked-source $view $name (gvalue $items $exports $origins $collections $bare) $given $words $numbers $owner)
   (let $chosen (gslt:given-choices (gslt:items-of-kind judgment $items) $given)
     (case (gslt:bad-in $chosen)
       (((some (gslt:bad $reason $detail)) (gslt:invalid $reason $detail))
        (none
         (let* (((Computed (gvalue $kept $more $from $sets $rest) $left)
                  (gslt:computing-page $view (gvalue $items $exports $origins $collections $bare) (gslt:named-words "computed" $words) $chosen $owner))
                ($inferences (gslt:searchable (gslt:items-of-kind inference $kept)))
                ($allowances (gslt:allowances $inferences (gslt:units-of $words)))
                ($asked (case (gslt:bad-in $allowances)
                          (((some $bad) $bad)
                           (none (if (== $inferences LNil) (gslt:bad "the program has no inferences" $name)
                                     (gslt:want-items $words (gslt:concluded-judgments $inferences) $allowances $kept)))))))
           (case (gslt:bad-in $asked)
             (((some (gslt:bad $reason $detail)) (gslt:invalid $reason $detail))
              (none
               (case (gslt:transform-presentation $name (gvalue $asked $more $from $sets $rest) ())
                 (((Presentation $language $page)
                   (let $computes (gslt:check-numbers $numbers (gslt:language-terms $language)
                                    (gslt:append (gslt:chosen-inputs $chosen) (gslt:declared-inputs (gslt:items-of-kind judgment $items)))
                                    (gslt:items-of-kind judgment $kept) (gslt:concluded-judgments $inferences))
                     (case (gslt:bad-in $computes)
                       (((some (gslt:bad $reason $detail)) (gslt:invalid $reason $detail))
                        (none (gslt:deliver-questions $view $language $page $chosen $left $numbers))))))
                  ($other $other))))))))))))

; Arithmetic annotations must agree with the inputs and constructors of
; the theory. Its defining clauses supply the actual transforms.
(= (gslt:check-numbers none $terms $inputs $declared $concluded) LNil)
(= (gslt:check-numbers (some ($digits $rows)) $terms $inputs $declared $concluded)
   (if (or (== (gslt:length $digits) 3) (== (gslt:length $digits) 5))
       (case (gslt:bad-in (gslt:check-digits $digits $terms))
         (((some $bad) $bad)
          (none (case (arithmetic:digits $terms $digits)
                  (((Numerals $sort $bits)
                    (gslt:check-operations (Arithmetic $terms $sort $bits) $inputs $declared $concluded $rows LNil))
                   ($bad $bad))))))
       (gslt:bad "numbers are written with zero, twice a number and twice a number and one" (gslt:length $digits))))
(= (gslt:check-digits LNil $terms) LNil)
(= (gslt:check-digits (LCons $digit $digits) $terms)
   (LCons (case $digit
            (((digit-term $name) (if (gslt:has-fields $name 0 $terms) True
                                     (gslt:bad "a digit in brackets is a constructor without an argument" $name)))
             ((digit-head $name) (if (gslt:has-fields $name 1 $terms) True
                                     (gslt:bad "a digit is a constructor with one argument" $name)))))
          (gslt:check-digits $digits $terms)))
(= (gslt:has-fields $name $count $terms)
   (case (gslt:find-rule $name $terms)
     (((some (grule $label $sort $parameters $syntax $rule)) (== (gslt:length $parameters) $count))
      (none False))))

; The zero constructor determines the number sort. Even and odd
; extend a number, while optional bit constants can have another sort.
(= (arithmetic:digits $terms $digits)
   (case $digits
     (((LCons (digit-term $z) (LCons (digit-head $e) (LCons (digit-head $o) $bits)))
       (case ((gslt:find-rule $z $terms) (gslt:find-rule $e $terms) (gslt:find-rule $o $terms))
         ((((some (grule $z $s LNil $_z $_z1))
            (some (grule $e $s (LCons (psimple $_x (tbase $s)) LNil) $_e $_e1))
            (some (grule $o $s (LCons (psimple $_y (tbase $s)) LNil) $_o $_o1)))
           (if (== $e $o) (gslt:bad "even and odd are distinct constructors" $e)
               (arithmetic:bits $terms $s $bits)))
          ($other (gslt:bad "both digit constructors extend the sort of zero" $z)))))
      ($other (gslt:bad "the zero constructor precedes the two unary digit constructors" $digits)))))
(= (arithmetic:bits $terms $sort LNil) (Numerals $sort False))
(= (arithmetic:bits $terms $sort (LCons $a (LCons $b LNil)))
   (case ($a $b)
     ((((digit-term $off) (digit-term $on))
       (case ((gslt:find-rule $off $terms) (gslt:find-rule $on $terms))
         ((((some (grule $off $s LNil $_a $_b)) (some (grule $on $s LNil $_c $_d)))
           (if (== $off $on) (gslt:bad "the two bit constants are distinct" $off)
               (Numerals $sort True)))
          ($other (gslt:bad "the two bit constants have a common sort" ($off $on))))))
      ($other (gslt:bad "each bit is a nullary constructor" ($a $b))))))

; The public binary arithmetic signatures, in the order used by
; tc_natural_shape. A row gives the bit arguments, numeric arguments and
; numeric results. These names describe the annotation, never the rule
; bodies, whose judgment names and constructor spellings are arbitrary.
(= (arithmetic:signature $op)
   (case $op
     (("next"       (Natural 0 1 1))
      ("previous"   (Natural 0 1 1))
      ("sum"        (Natural 0 2 1))
      ("difference" (Natural 0 2 1))
      ("less"       (Natural 0 2 0))
      ("product"    (Natural 0 2 1))
      ("power"      (Natural 0 2 1))
      ("quotient"   (Natural 0 2 2))
      ("behind"     (Natural 0 2 1))
      ("residue"    (Natural 0 3 1))
      ("logarithm"  (Natural 0 1 1))
      ("digitwise"  (Natural 3 2 1))
      ($other none))))
(= (arithmetic:results $sort LNil LNil) True)
(= (arithmetic:results $sort (LCons $type $types) (LCons $a $args))
   (if (and (== $a found) (not (== $type (tbase $sort)))) False
       (arithmetic:results $sort $types $args)))
(= (arithmetic:ports $op $arguments $known $sort $types $bits)
   (case (arithmetic:signature $op)
     ((none (gslt:bad "an arithmetic annotation names a declared operation" $op))
      ((Natural $d $n $m)
       (if (and (> $d 0) (not $bits))
           (gslt:bad "a bit operation needs both bit constants" $op)
       (if (not (== (gslt:length (gslt:known-variables $arguments)) (+ $d $n)))
           (gslt:bad "the operation takes another number of values" $op)
       (if (not (== (+ (gslt:length $known) $m) (gslt:length $arguments)))
           (gslt:bad "the operation gives another number of values" $op)
       (if (arithmetic:results $sort $types $arguments) True
           (gslt:bad "the results have the sort of the numbers" $op)))))))))

(= (gslt:check-operations $alphabet $inputs $declared $concluded LNil $seen) LNil)
(= (gslt:check-operations $alphabet $inputs $declared $concluded (LCons (computed-by $name $arguments $operation) $rows) $seen)
   (LCons (gslt:check-operation $alphabet $inputs $declared $concluded $name $arguments $operation $seen)
          (gslt:check-operations $alphabet $inputs $declared $concluded $rows (LCons $name $seen))))
(= (gslt:check-operation (Arithmetic $terms $sort $bits) $inputs $declared $concluded $name $arguments $operation $seen)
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
             (case (gslt:check-arguments $terms $name $arguments)
               ((True (arithmetic:ports $operation $arguments $known $sort $types $bits))
                ($bad $bad)))))))))
      ($none (gslt:bad "the strategy speaks of an undeclared judgment" $name)))))
(= (gslt:known-positions LNil $i) LNil)
(= (gslt:known-positions (LCons $argument $arguments) $i)
   (let $more (gslt:known-positions $arguments (+ $i 1)) (if (== $argument found) $more (LCons $i $more))))
(= (gslt:in-order $positions $i $count)
   (if (== $i $count) LNil
       (let $more (gslt:in-order $positions (+ $i 1) $count) (if (gslt:member $i $positions) (LCons $i $more) $more))))

(= (gslt:check-arguments $terms $name $arguments)
   (let $variables (gslt:known-variables $arguments)
     (if (== (gslt:dedup $variables) $variables)
         (gslt:check-parts $terms $arguments)
         (gslt:bad "a variable stands once among the known arguments" $name))))
(= (gslt:check-parts $terms LNil) True)
(= (gslt:check-parts $terms (LCons $argument $arguments))
   (case $argument
     (((known-parts $constructor $parts)
       (if (gslt:has-fields $constructor (gslt:length $parts) $terms)
           (gslt:check-parts $terms $arguments)
           (gslt:bad "a known argument is a variable or a constructor with a variable for each argument" $constructor)))
      ($_ (gslt:check-parts $terms $arguments)))))
(= (gslt:known-variables LNil) LNil)
(= (gslt:known-variables (LCons $argument $arguments))
   (let $more (gslt:known-variables $arguments)
     (case $argument
       ((found $more) ((known $x) (LCons $x $more)) ((known-parts $constructor $parts) (gslt:append $parts $more))))))

; The same checked page, strategy and remaining obligations supply both
; interfaces. Only an explicit declaration request issues the native
; arithmetic operations named in the strategy. Keep their inferences.
(= (gslt:deliver-questions actions $lang $page $chosen $left $_)
   (AskedPage $lang $page $chosen $left))
(= (gslt:deliver-questions declarations $lang $page $chosen (LCons $gap $rest) $_)
   (Unresolved $gap $rest))
(= (gslt:deliver-questions declarations $lang $page $chosen LNil $numbers)
   (gslt:issue-declarations $lang $page $chosen $numbers))
(= (gslt:deliver-questions partial $lang $page $chosen $left $numbers)
   (case (gslt:issue-declarations $lang $page $chosen $numbers)
     (((Compiled $rules $frames $text) (ComputingPlan (Compiled $rules $frames $text) $left))
      ($bad $bad))))
(= (gslt:issue-declarations $lang $page $chosen $numbers)
   (case (gslt:inference-program-in $lang $page $chosen (LCons (token "supplied") LNil))
     (((Compiled $rules $frames $text)
       (Compiled $rules $frames (str:concat $text (arithmetic:instructions $numbers))))
      ($bad $bad))))

(= (arithmetic:instructions none) "")
(= (arithmetic:instructions (some ($digits $rows)))
   (gslt:format "(binary-digits{})\n{}" (arithmetic:alphabet $digits) (arithmetic:instructions-for $rows)))
(= (arithmetic:alphabet LNil) "")
(= (arithmetic:alphabet (LCons $digit $rest))
   (let $one (case $digit
               (((digit-term $zero) (gslt:format " ({})" (repr $zero)))
                ((digit-head $bit) (gslt:format " {}" (repr $bit)))))
     (str:concat $one (arithmetic:alphabet $rest))))
(= (arithmetic:variables LNil) "")
(= (arithmetic:variables (LCons $x $xs))
   (gslt:format " ${}{}" $x (arithmetic:variables $xs)))
(= (arithmetic:patterns LNil) "")
(= (arithmetic:patterns (LCons $arg $rest))
   (let $one (case $arg
               ((found "")
                ((known $x) (gslt:format " ${}" $x))
                ((known-parts $name $fields)
                 (gslt:format " ({}{})" (repr $name) (arithmetic:variables $fields)))))
     (str:concat $one (arithmetic:patterns $rest))))
(= (arithmetic:instructions-for LNil) "")
(= (arithmetic:instructions-for (LCons (computed-by $name $args $op) $rows))
   (gslt:format "(compute ({}{}) ({}{}))\n{}" $name (arithmetic:patterns $args)
     $op (arithmetic:variables (gslt:known-variables $args)) (arithmetic:instructions-for $rows)))
