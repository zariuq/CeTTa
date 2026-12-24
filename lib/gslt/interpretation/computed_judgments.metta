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
; A hypothesis is what a judgment without inferences means. The judgments that
; are only computed lose their own inferences. An inference with a premise that
; nothing computes is left out and reported.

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

(= (gslt:fit-pattern $bound $pattern $term)
   (case $pattern
     (((fvar $x)
       (case (gslt:lookup-type $bound $x)
         (((some $value) (if (gslt:same $value $term) (some $bound) none))
          (none (some (LCons ($x $term) $bound))))))
      ((apply $label $fields)
       (case $term
         (((apply $other $arguments) (if (gslt:same $label $other) (gslt:fit-patterns $bound $fields $arguments) none))
          ($_ none))))
      ($other (if (gslt:same $other $term) (some $bound) none)))))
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
             (case (gslt:fit-patterns LNil $patterns $arguments)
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
(= (gslt:computed-hypothesis (Computing LNil $inputs $computed $concluded) $head $arguments) none)
(= (gslt:computed-hypothesis (Computing (LCons $meaning $meanings) $inputs $computed $concluded) $head $arguments)
   (let $others (Computing $meanings $inputs $computed $concluded)
     (case (gslt:computation-of $meaning $head $arguments)
       (((some (judgment $call $values))
         (if (gslt:member $call $concluded) (gslt:computed-hypothesis $others $head $arguments)
             (some (judgment $call $values))))
        (none (gslt:computed-hypothesis $others $head $arguments))))))

; ---- the premises ----

(= (gslt:compute-premises $page $open LNil) (Computed LNil $open))
(= (gslt:compute-premises $page $open (LCons $premise $rest))
   (let* (((Computed $first $next) (gslt:compute-premise $page $open $premise))
          ((Computed $others $last) (gslt:compute-premises $page $next $rest)))
     (Computed (LCons $first $others) $last)))
(= (gslt:compute-premise (Computing $meanings $inputs $computed $concluded) $open $premise)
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
         (let (Computed $inside $next) (gslt:compute-premises $page $open $body)
           (Computed (opening $hint $type $inside) $next)))
        ((assuming (judgment $head $arguments) $body)
         (let* (((Computed $inside $next) (gslt:compute-premises $page $open $body))
                ($fact (if (gslt:member $head $computed)
                           (case (gslt:computed-hypothesis $page $head $arguments)
                             (((some $call) $call)
                              (none (gslt:bad "no judgment stands for a hypothesis" (judgment $head $arguments)))))
                           (judgment $head $arguments))))
           (Computed (assuming $fact $inside) $next)))
        ($test (Computed $test $open))))))

; ---- the page ----

(= (gslt:compute-items $page LNil) (Computed LNil LNil))
(= (gslt:compute-items (Computing $meanings $inputs $computed $concluded) (LCons (item $origin $label $body) $rest))
   (let* (($page (Computing $meanings $inputs $computed $concluded))
          ((Computed $others $left) (gslt:compute-items $page $rest)))
     (case $body
       (((dinference $name $context $premises (judgment $head $arguments))
         (if (gslt:member $head $computed) (Computed $others $left)
             (let (Computed $asked $_)
                  (gslt:compute-premises $page
                    (gslt:still-open (gslt:inference-names $context)
                      (gslt:collect-fields gslt:names (gslt:input-values $inputs $head $arguments))) $premises)
               (case (gslt:bad-in $asked)
                 (((some $bad) (Computed $others (LCons ($name $bad) $left)))
                  (none (Computed (LCons (item $origin $label (dinference $name $context $asked (judgment $head $arguments))) $others)
                                  $left)))))))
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
          ((Computed $kept $left)
            (gslt:compute-items
              (Computing (gslt:own-inferences $instance $items) $inputs $computed
                         (gslt:concluded-judgments (gslt:items-of-kind inference $page))) $page)))
     (Computed (gvalue (if (gslt:any-test (gslt:items-of-kind inference $kept)) $kept (gslt:without-equations $kept))
                       $exports $origins $collections $bare) $left)))

; Where no premise compares two terms up to the equations, the equations are not used.
(= (gslt:any-test LNil) False)
(= (gslt:any-test (LCons (dinference $name $context $premises $conclusion) $rest))
   (if (gslt:tests-in $premises) True (gslt:any-test $rest)))
(= (gslt:tests-in LNil) False)
(= (gslt:tests-in (LCons $premise $rest))
   (if (case $premise
         (((judgment $head $arguments) False)
          ((opening $hint $type $body) (gslt:tests-in $body))
          ((assuming $fact $body) (gslt:tests-in $body))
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
; every other: all its answers, or the first.
(= (gslt:question-strategies $theory $name LNil) LNil)
(= (gslt:question-strategies $theory $name (LCons $block $blocks))
   (let $others (gslt:question-strategies $theory $name $blocks)
     (if (and (strategy:question-block (gslt:label $block))
              (and (== (strategy:name (gslt:child $block 0)) $name) (== (strategy:path (gslt:child $block 1)) $theory)))
         (LCons (Questions (gslt:child $block 2) (gslt:child $block 3)) $others)
         $others)))

(= (gslt:words-of $name LNil) none)
(= (gslt:words-of $name (LCons (word $label $words) $rest))
   (if (== $label $name) (some $words) (gslt:words-of $name $rest)))
(= (gslt:named-words $name $words) (case (gslt:words-of $name $words) (((some $names) $names) (none LNil))))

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

; A judgment that no inference concludes stands only in contexts. It is looked up there, wherever it
; stands, and not asked.
(= (gslt:wanted $words $concluded $name)
   (if (not (gslt:member $name $concluded)) ordinary
       (case (gslt:words-of $name $words)
         (((some (LCons "all" LNil)) ordinary)
          ((some (LCons "first" LNil)) first)
          (none (case (gslt:words-of "*" $words) (((some (LCons "first" LNil)) first) ($_ ordinary))))
          ($other (gslt:bad "a question wants all answers of a judgment or the first" $name))))))
(= (gslt:want-items $words $concluded LNil) LNil)
(= (gslt:want-items $words $concluded (LCons (item $origin $label $body) $rest))
   (LCons (item $origin $label
            (case $body
              (((djudgment $name $ports $inputs $observation)
                (if (== $observation ordinary) (djudgment $name $ports $inputs (gslt:wanted $words $concluded $name)) $body))
               ($other $other))))
          (gslt:want-items $words $concluded $rest)))

(= (gslt:compile-computing $path $theory $library $strategy)
   (case (gslt:read-theory-in $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:question-strategies $theory $strategy $blocks)
         (((LCons (Questions $given $words) LNil)
           (case (scheme:elaborate $value)
             (((Ok $plain $_) (gslt:compile-asked $name $plain $given $words))
              ((gslt:bad $reason $detail) (gslt:refused $reason $detail))
              ($unread $unread))))
          (LNil (gslt:refused "no such strategy for questions" ($theory $strategy)))
          ($many (gslt:refused "two strategies have one name" ($theory $strategy))))))
      ($refused $refused))))
(= (gslt:compile-asked $name (gvalue $items $exports $origins $collections $bare) $given $words)
   (let $chosen (gslt:given-choices (gslt:items-of-kind judgment $items) $given)
     (case (gslt:bad-in $chosen)
       (((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
        (none
         (let* (((Computed (gvalue $kept $more $from $sets $rest) $left)
                  (gslt:computing-page (gvalue $items $exports $origins $collections $bare) (gslt:named-words "computed" $words) $chosen))
                ($asked (gslt:want-items $words (gslt:concluded-judgments (gslt:items-of-kind inference $kept)) $kept)))
           (case (gslt:bad-in $asked)
             (((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
              (none
               (case (gslt:transform-presentation $name (gvalue $asked $more $from $sets $rest) ())
                 (((Presentation $language $page)
                   (case (gslt:transform-theory-observing $language $page $chosen)
                     (((Compiled $rules $frames $text) (Compiled $rules $frames $text $left))
                      ($refused $refused))))
                  ($refused $refused))))))))))))
