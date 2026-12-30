; ---- the names of a clause ----
; What the names mean that a clause declares, and what an inference is called that has no name. The heads of clauses are read
; in gslt/syntax/clauses.metta.

; All three clause kinds bind the same ordered telescope. Read it
; after the notation for the clause has been resolved.
(= (clause:context $declared)
   (case (gslt:authored-port-telescope $declared)
     (((Tel $names $types) (Ok (gslt:telescope-context $names $types))) ($bad $bad))))

; An inference for each head
(= (clause:inferences $heads $premises $goal)
   (case $heads
     ((LNil LNil)
      ((LCons (clause:head $name2 telescope $declared) $more2)
       (LCons (case (clause:context $declared)
                (((Ok $ctx) (dinference $name2 $ctx $premises $goal)) ($bad $bad)))
              (clause:inferences $more2 $premises $goal)))
      ((LCons (clause:head $name $vars $context) $more)
       (LCons (dinference $name (if (== $vars LNil) $context (scheme $vars $context)) $premises $goal)
              (clause:inferences $more $premises $goal))))))

; x # p takes the binder x away from p (place:taken). In the longer form of a rewrite,  Comm . p:Proc |- L ~> R , a declared
; name can mention the binders around it. Here only a name without a declaration can.
(= (clause:settled LNil) LNil)
(= (clause:settled (LCons $clause $clauses))
   (let $rest (clause:settled $clauses)
     (LCons (case $clause
              (((telescoped $op $id $parameters $ps $src $dst)
                (case (clause:context $parameters)
                  (((Ok $ctx) (clause:with-declared $op $id $ctx $ps $src $dst none))
                   ($problem $problem))))
               (($kind $name $context $premises $left $right $vars)
                (if (clause:is-marked $premises) (clause:with-declared $kind $name $context (clause:unmarked $premises) $left $right $vars) $clause))
               ($other $other)))
            $rest)))
(= (clause:is-marked LNil) False)
(= (clause:is-marked (LCons $premise $premises)) (if (== (Key $premise) (Key as-declared)) True (clause:is-marked $premises)))
(= (clause:unmarked LNil) LNil)
(= (clause:unmarked (LCons $premise $premises)) (if (== (Key $premise) (Key as-declared)) LNil (LCons $premise (clause:unmarked $premises))))
(= (clause:with-declared $kind $name $context $premises $left $right $vars)
   (let $taken (clause:taken $context (clause:places $premises $left $right) (gslt:context-names $context))
     (case (gslt:bad-in $taken)
       (((some (gslt:bad $why $which)) (gslt:bad $why ($name $which)))
        (none ($kind $name $context (if (== $taken LNil) $premises (gslt:append $premises (gslt:filter-out $taken $premises))) $left $right $vars))))))
; The places on both sides and those of what the conditions find, as the compiler sees them
(= (clause:places $premises $left $right) (let $parts (place:parts $premises $premises) (place:all LNil $left $right $parts)))
; The shallowest place of a name decides, so one that also stands outside of a binder does not mention it anyway.
(= (clause:taken LNil $places $names) LNil)
(= (clause:taken (LCons ($x $type) $context) $places $names)
   (let $rest (clause:taken $context $places $names)
     (if (clause:is-function $type) $rest
         (gslt:append (clause:binders-of $x (gslt:dedup (place:labels (gslt:get-or (place:decisive LNil $x $places) LNil))) $names) $rest))))
(= (clause:binders-of $x LNil $names) LNil)
(= (clause:binders-of $x (LCons $label $labels) $names)
   (let $rest (clause:binders-of $x $labels $names)
     (LCons
       (case $label
         (((some $binder)
           (if (gslt:member $binder $names) (gslt:bad "a name is declared and bound, too" $binder) (fresh $binder (fvar $x))))
          ($nameless (gslt:bad "a declared name stands below a binder without a name: name the binder, or leave the declaration out" $x))))
       $rest)))

; ---- an inference without a name ----
; What it is called is its text, so a derivation that uses it says what it has used.
(= (clause:with-names LNil) LNil)
(= (clause:with-names (LCons (dinference $name $context $premises $goal) $more))
   (let $rest (clause:with-names $more)
     (LCons (dinference (case $name (((note:unnamed $asked $told) (clause:text $asked $told)) ($known $known))) $context $premises $goal) $rest)))
(= (clause:text $premises $goal)
   (if (== $premises LNil) (clause:shown LNil $goal)
       (gslt:formatted "if {} then {}" ((str:join ", " (gslt:list-to-tuple (clause:each-shown LNil $premises))) (clause:shown LNil $goal)))))
(= (clause:each-shown $bound LNil) LNil)
(= (clause:each-shown $bound (LCons $premise $premises)) (let* (($first (clause:shown $bound $premise)) ($rest (clause:each-shown $bound $premises))) (LCons $first $rest)))
(= (clause:shown $bound $premise)
   (case $premise
     (((judgment (note:sign $shape $sign) $arguments) (clause:signed $sign (clause:each-term $bound $arguments)))
      ((judgment $head $arguments2) (gslt:formatted "{}({})" ($head (gslt:show-list $bound $arguments2))))
      ((absent $call) (str:concat "not " (clause:shown $bound $call)))
      ((onceof $call2) (str:concat "once " (clause:shown $bound $call2)))
      ((collecting $xs $x $call3) (gslt:formatted "collect({}, {}, {})" ($xs $x (clause:shown (LCons $x $bound) $call3))))
      ((opening $x $type $body) (clause:enclosed (gslt:formatted "fresh {}:{}" ($x (gslt:show-type $type))) (LCons $x $bound) $body))
      ((assuming $fact $body2) (clause:enclosed (str:concat "with " (clause:shown $bound $fact)) $bound $body2))
      ((proving $sign2 $a $b $left $right)
       (gslt:formatted "[{}] {} {} {}" ((gslt:show-type $a) (gslt:show-at $bound $left) (if (== $sign2 "=") "==" $sign2) (gslt:show-at $bound $right))))
      ($other (repr $other)))))
(= (clause:enclosed $head $bound $body)
   (gslt:formatted "{} in {} {} {}" ($head "{" (str:join ", " (gslt:list-to-tuple (clause:each-shown $bound $body))) "}")))
(= (clause:each-term $bound LNil) LNil)
(= (clause:each-term $bound (LCons $term $terms)) (let* (($first (gslt:show-at $bound $term)) ($rest (clause:each-term $bound $terms))) (LCons $first $rest)))
(= (clause:signed $sign $terms)
   (case $terms
     (((LCons $a (LCons $b LNil)) (gslt:formatted "{} {} {}" ($a $sign $b)))
      ((LCons $a2 (LCons $b2 (LCons $c LNil))) (gslt:formatted "{} {} {} : {}" ($a2 $sign $b2 $c)))
      ($other $sign))))
