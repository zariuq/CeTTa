; ---- what the premises of a rule say, before any sort is known ----
; Both compilers read a rule through its plan. The plan orders the calls,
; collects the exclusions and finds the binders that the premises name.

; The premises of a rule hold together, so their written order means
; nothing. A test reads its names and waits for the premises that
; supply them. A step can start from an unknown term, but then it tries
; every step there is, so it waits for its source as well. A name that
; no premise supplies stands for every value of its sort and gets one
; in front of the tests.
(= (gslt:conditions $kind $ctx $lhs $rhs $ps)
   (let $formals (gslt:context-names $ctx)
     (case (place:exclusions $formals $lhs $rhs $ps)
       (((Conditions $calls $mask)
         (Conditions (gslt:ordered-calls $kind $formals $lhs $rhs $calls) $mask))
        ($bad $bad)))))
(= (gslt:rule-calls $kind $ctx $ps $lhs $rhs)
   (case (gslt:conditions $kind $ctx $lhs $rhs $ps)
     (((Conditions $calls $mask) $calls) ($bad $ps))))

; A match of a rewrite binds the names of its left side. An equation is
; read from either side, so only the names of both are always bound.
(= (gslt:ordered-calls $kind $formals $lhs $rhs $calls)
   (let* (($left (gslt:names $lhs)) ($right (gslt:names $rhs))
          ($bound (if (== $kind equation) (gslt:filter-out $left (gslt:filter-out $left $right)) $left)))
     (let* (($sides (gslt:append $left $right))
            ($uses (gslt:uses $sides
                     (gslt:append $formals (gslt:append $sides (gslt:premises-typed-variables $calls)))
                     (gslt:append $sides (gslt:untested-names $calls))))
            ($needs (gslt:calls-needs $uses LNil $calls)))
       (gslt:append (gslt:placed-calls $bound $needs) (gslt:dedup (gslt:own-offers $sides LNil $needs))))))
(= (gslt:inhabited-names LNil) LNil)
(= (gslt:inhabited-names (LCons $name $names)) (LCons (gslt:inhabits $name) (gslt:inhabited-names $names)))

; (gslt:needs CALL NAMES SOURCE) is a call with the names that must have a
; value and those of the source of a step. The best call comes next, and
; the first one of several. If only tests are left, nothing supplies
; what they still read.
(= (gslt:placed-calls $bound LNil) LNil)
(= (gslt:placed-calls $bound (LCons $first $rest))
   (let $waiting (LCons $first $rest)
     (case (gslt:best-call $bound $waiting 3 none $waiting)
       (((some (gslt:needs $call $names $source))
         (LCons $call (gslt:placed-calls (gslt:append (gslt:call-supplies $call) $bound)
                        (gslt:other-calls (gslt:needs $call $names $source) $waiting))))
        (none
         (gslt:append (gslt:inhabited-names (gslt:undeclared (gslt:dedup (gslt:needed-names $waiting)) $bound))
           (gslt:needing-calls $waiting)))))))
(= (gslt:best-call $bound $waiting $rank $best LNil) $best)
(= (gslt:best-call $bound $waiting $rank $best (LCons $here $rest))
   (let $mine (gslt:call-rank $bound $waiting $here)
     (if (< $mine $rank)
         (gslt:best-call $bound $waiting $mine (some $here) $rest)
         (gslt:best-call $bound $waiting $rank $best $rest))))
; 0 for a call whose names are all known, 1 if no other call supplies
; the missing ones, 2 if another one does, and 3 for a test that cannot
; be read yet.
(= (gslt:call-rank $bound $waiting (gslt:needs $call $names $source))
   (if (gslt:all-member $names $bound)
       (let $open (gslt:undeclared $source $bound)
         (if (== $open LNil) 0
             (if (gslt:any-member $open (gslt:calls-supply (gslt:other-calls (gslt:needs $call $names $source) $waiting))) 2 1)))
       3))
(= (gslt:other-calls $call LNil) LNil)
(= (gslt:other-calls $call (LCons $here $rest))
   (if (== $here $call) $rest (LCons $here (gslt:other-calls $call $rest))))
(= (gslt:needed-names LNil) LNil)
(= (gslt:needed-names (LCons (gslt:needs $call $names $source) $rest)) (gslt:append $names (gslt:needed-names $rest)))
(= (gslt:needing-calls LNil) LNil)
(= (gslt:needing-calls (LCons (gslt:needs $call $names $source) $rest)) (LCons $call (gslt:needing-calls $rest)))
(= (gslt:calls-supply LNil) LNil)
(= (gslt:calls-supply (LCons (gslt:needs $call $names $source) $rest))
   (gslt:append (gslt:call-supplies $call) (gslt:calls-supply $rest)))
(= (gslt:call-supplies $call)
   (case $call
     (((fresh $name $subject) LNil)
      ((allof $collection $parameter $body) LNil)
      ((query $relation $arguments) (if (condition:is-test $relation) LNil (gslt:names-list $arguments)))
      ($_ (gslt:premise-typed-variables $call)))))
(= (gslt:call-source $call)
   (case $call
     (((step $s $t) (gslt:names $s))
      ((path $s $t) (gslt:names $s))
      ((scoped $binders $type $s $t) (gslt:names $s))
      ((scoped-path $binders $from $to $s $t) (gslt:names $s))
      ($_ LNil))))

; A name that stands only inside a test of all members has one value for
; each member, also if it has to be absent from them. Any other name of
; the test is shared with the rule. The name of a freshness test is a
; parameter if it is declared or stands elsewhere, and a literal name
; otherwise. That a judgment has no answer, or that two terms differ, is
; a test of all its names (condition:is-test).
(= (gslt:calls-needs $uses $before LNil) LNil)
(= (gslt:calls-needs $uses $before (LCons $call $after))
   (let* (((gslt:uses $sides $parameters $valued) $uses)
          ($elsewhere (gslt:append $sides (gslt:names-of-premises (gslt:append $before $after)))))
     (LCons (gslt:needs $call (gslt:dedup (gslt:test-needs $parameters $valued $elsewhere $call)) (gslt:call-source $call))
       (gslt:calls-needs $uses (LCons $call $before) $after))))
(= (gslt:test-needs $parameters $valued $elsewhere $call)
   (case $call
     (((fresh $name $subject)
       (let $shared (gslt:shared-names $valued (gslt:names $subject))
         (if (gslt:member $name $parameters) (LCons $name $shared) $shared)))
      ((allof $collection $member $body)
       (let $names (gslt:drop-name $member (gslt:body-needs $parameters $valued $elsewhere $body))
         (LCons $collection
           (case (gslt:absent-from-members $parameters $elsewhere $body)
             (((some $own) (gslt:drop-name $own $names)) ($_ $names))))))
      ((query $relation $arguments) (if (condition:is-test $relation) (gslt:names-list $arguments) LNil))
      ($_ LNil))))
; The name that a test wants absent from each member, if the rest of the
; rule does not use it. Its value is chosen for each member.
(= (gslt:absent-from-members $parameters $elsewhere $body)
   (case $body
     (((fresh $name $subject)
       (if (and (gslt:member $name $parameters) (not (gslt:member $name $elsewhere))) (some $name) none))
      ($_ none))))
(= (gslt:body-needs $parameters $valued $elsewhere $body)
   (case $body
     (((fresh $name $subject) (gslt:test-needs $parameters $valued $elsewhere $body))
      ((allof $collection $member $inner) (gslt:test-needs $parameters $valued $elsewhere $body))
      ($_ (gslt:shared-names $elsewhere (gslt:premise-typed-variables $body))))))
; A step or a relation gives values to the names that nothing else uses.
; A freshness test gives none. If only such tests use a name, they can
; decide without it, so the premise that asks for a value comes last. A
; name of several tests has one value, also if a test has no members.
(= (gslt:own-offers $sides $before LNil) LNil)
(= (gslt:own-offers $sides $before (LCons (gslt:needs $call $names $source) $after))
   (let $elsewhere (gslt:append $sides (gslt:names-of-premises (gslt:append $before (gslt:needing-calls $after))))
     (gslt:append (gslt:offers-of $elsewhere $names $call)
       (gslt:own-offers $sides (LCons $call $before) $after))))
(= (gslt:offers-of $elsewhere $known $call)
   (case $call
     (((fresh $name $subject)
       (gslt:inhabited-names (gslt:undeclared (gslt:dedup (gslt:names $subject)) (LCons $name $known))))
      ((allof $collection $member $body)
       (gslt:offers-of-members $elsewhere $collection $member (gslt:offers-of $elsewhere (LCons $member $known) $body)))
      ($_ LNil))))
(= (gslt:offers-of-members $elsewhere $collection $member LNil) LNil)
(= (gslt:offers-of-members $elsewhere $collection $member (LCons $offer $rest))
   (LCons (if (gslt:offers-shared $elsewhere $offer) $offer (allof $collection $member $offer))
          (gslt:offers-of-members $elsewhere $collection $member $rest)))
(= (gslt:offers-shared $elsewhere $offer)
   (case $offer (((gslt:inhabits $name) (gslt:member $name $elsewhere)) ($_ False))))
(= (gslt:shared-names $others LNil) LNil)
(= (gslt:shared-names $others (LCons $name $names))
   (let $rest (gslt:shared-names $others $names)
     (if (gslt:member $name $others) (LCons $name $rest) $rest)))

; A plan says what the premises of a rule contribute, before any sort is
; known: the calls in the order in which they run, the exclusions, the
; places of the names, and the premises for the formation, in which a
; name of a binder has the sort of that binder. An exclusion takes a
; binder away from a variable. It is no call.
(= (gslt:reading-plan $kind $language $types $lhs $rhs $ps)
   (case (gslt:conditions $kind $types $lhs $rhs $ps)
     (((Conditions $calls $mask)
       (let* (($seen (place:all $mask $lhs $rhs (place:parts $calls $ps)))
              ($names (gslt:dedup (place:marked-names $ps))))
         (if (== $names LNil) (gslt:plan $calls $mask $seen $ps)
             (let* (($rule (gslt:written-rule $language $types $lhs $rhs $calls))
                    ($edit (place:sorted (gslt:origin-sorts $rule $names $seen)))
                    ($run (place:edited-all $edit $mask $seen $calls))
                    ($read (place:edited-all $edit $mask $seen $ps)))
               (case (gslt:bad-in ($run $read))
                 ((none (gslt:plan $run $mask $seen $read)) ((some $bad) $bad)))))))
      ($bad $bad))))


; The sort of a binder that a premise names, as the pattern around the
; binder shows it. The formation of the premises finds the other sorts.
(= (gslt:origin-sorts $rule $names LNil) LNil)
(= (gslt:origin-sorts $rule $names (LCons (place:at $x $slots $_) $places))
   (gslt:append (gslt:slots-sorts $rule $names $slots) (gslt:origin-sorts $rule $names $places)))
(= (gslt:slots-sorts $rule $names LNil) LNil)
(= (gslt:slots-sorts $rule $names (LCons (place:slot $label $origin) $slots))
   (let $rest (gslt:slots-sorts $rule $names $slots)
     (case $label
       (((some $w) (if (gslt:member $w $names) (LCons ($origin (gslt:origin-sort $rule $origin)) $rest) $rest))
        ($_ $rest)))))
(= (gslt:origin-sort (gslt:written-rule $language $types $lhs $rhs $calls) (place:origin $key $path $i))
   (case $key
     (((place:own $k)
       (case (gslt:judgment-of (gslt:get-or (gslt:nth $calls $k) none))
         (((scoped $binders $_ $_2 $_3) (gslt:closed-sort (gslt:nth $binders $i)))
          ((scoped-path $binders $_ $_2 $_3 $_4) (gslt:closed-sort (gslt:nth $binders $i)))
          ($_5 unsorted))))
      ($_6
       (case (gslt:written-pattern $language $lhs $rhs $calls $key)
         (((gslt:side-at $p $declared)
           (let* (($terms (gslt:language-term-index $language))
                  ($expected (if (== $declared unsorted) (gslt:first-root-sort $terms $types $p) $declared)))
             (case (gslt:occurrence-at $terms LNil $expected $p $path)
               (((some (occ $_7 $binders $_8)) (gslt:closed-sort (gslt:nth $binders $i)))
                ($_9 unsorted)))))
          ($_10 unsorted)))))))
(= (gslt:closed-sort none) unsorted)
(= (gslt:closed-sort (some $sort)) (if (== (gslt:lift-type 0 1 $sort) $sort) $sort unsorted))
(= (gslt:first-root-sort $terms $types $p)
   (case (gslt:root-sorts $terms $types $p) (((some (LCons $sort $_)) $sort) ($_2 unsorted))))
(= (gslt:judgment-of $premise)
   (case $premise (((allof $_ $_2 $body) (gslt:judgment-of $body)) ($_3 $premise))))
(= (gslt:written-pattern $language $lhs $rhs $calls $key)
   (case $key
     (((place:side left) (gslt:side-at $lhs unsorted))
      ((place:side right) (gslt:side-at $rhs unsorted))
      ((place:end $k $end)
       (case (gslt:judgment-of (gslt:get-or (gslt:nth $calls $k) none))
         (((step $s $t) (gslt:side-at (if (== $end from) $s $t) unsorted))
          ((path $s $t) (gslt:side-at (if (== $end from) $s $t) unsorted))
          ((scoped $_ $type $s $t) (gslt:side-at (if (== $end from) $s $t) $type))
          ((scoped-path $_ $from $to $s $t)
           (if (== $end from) (gslt:side-at $s $from) (gslt:side-at $t $to)))
          ($_2 none))))
      ((place:argument $k $i)
       (case (gslt:judgment-of (gslt:get-or (gslt:nth $calls $k) none))
         (((query $relation $args)
           (let $sorts (gslt:call-sorts $language $relation $args)
             (gslt:side-at (gslt:get-or (gslt:nth $args $i) none)
               (if (== $sorts inferred) unsorted (gslt:get-or (gslt:nth $sorts $i) unsorted)))))
          ($_3 none))))
      ($_4 none))))

; A declared field supplies its expected sort before a literal is read.
; Instantiate dependent fields in the same telescope as an inference.
(= (gslt:call-sorts (language $_ $types $_2 $_3 $_4) $name $args)
   (case (gslt:lookup-type (gslt:declared-calls $types) $name)
     ((none inferred)
      ((some $tel) (gslt:port-instance $tel $args)))))
