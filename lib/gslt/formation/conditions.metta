; ---- conditions that ask a judgment of their own ----
; An inference can say that a judgment has no answer, not J(a, ..), that two terms are equal, [S] a == b, and that they
; are different terms, [S] a /= b. The calculus has such premises. A rewrite or an equation only asks judgments there, so
; each of these conditions asks one more judgment, which has one inference:
;
;   not:J   . x:A, ..  | not J(x, ..) |- not:J(x, ..)    x:A, .. the inputs of J
;   equal:S . x:S, y:S | [S] x == y   |- equal:S(x, y)
;   apart:S . x:S, y:S | [S] x /= y   |- apart:S(x, y)
;
; The reader writes such a condition as a query of (absence J) or of (condition:comparison SIGN S). No name that a
; theory declares has a colon, so nothing else has the names above. In an inference not J(a, ..) is the premise
; (absent CALL), CALL the judgment J with its inputs alone.

; Each of these conditions is a test: it finds no value for a name in it.
(= (condition:is-test $relation)
   (case $relation
     (((absence $judgment) True)
      ((condition:comparison $sign $sort) True)
      ($name (or (str:starts-with $name "not:") (or (str:starts-with $name "equal:") (str:starts-with $name "apart:")))))))
; Whether an item declares such a judgment or is its inference
(= (condition:is-own (item $origin $label $body))
   (case $body
     (((djudgment $name $ports $inputs $observation) (condition:is-test $name))
      ((dinference $asking $context $premises (judgment $head $arguments)) (condition:is-test $head))
      ($other False))))
(= (condition:name $asked)
   (case $asked
     (((absence $judgment) (str:concat "not:" $judgment))
      ((condition:comparison $sign $sort $vars) (str:concat (if (== $sign "=") "equal:" "apart:") (condition:sort-name $vars $sort)))
      ($relation $relation))))
; A sort is written with its head first, and a sort variable as any:S.
(= (condition:sort-name $vars $sort)
   (case $sort
     (((tbase $name) (if (gslt:member $name $vars) (str:concat "any:" $name) $name))
      ((tcoll $kind $element) (condition:sort-names $vars (gslt:collection-type-name $kind) (LCons $element LNil)))
      ((tarrow $domain $result) (condition:sort-names $vars "Arrow" (LCons $domain (LCons $result LNil))))
      ((tmulti $many) (condition:sort-names $vars "Multi" (LCons $many LNil)))
      ((tfamily $head $sorts) (condition:sort-names $vars $head $sorts))
      ($other (gslt:bad "a comparison at a sort of this form" $other)))))
(= (condition:sort-names $vars $head LNil) $head)
(= (condition:sort-names $vars $head (LCons $sort $sorts))
   (condition:sort-names $vars (str:concat $head (str:concat ":" (condition:sort-name $vars $sort))) $sorts))

; ---- what the declarations of a theory say in this way ----
; The judgments that have no answer according to these premises, as calls
(= (condition:absences LNil) LNil)
(= (condition:absences (LCons $premise $rest))
   (let $more (condition:absences $rest)
     (case $premise
       (((absent $call) (LCons $call $more))
        ((query (absence $judgment) $arguments) (LCons (judgment $judgment $arguments) $more))
        ((opening $hint $type $body) (gslt:append (condition:absences $body) $more))
        ((assuming $fact $body2) (gslt:append (condition:absences $body2) $more))
        ((allof $from $member $body3) (gslt:append (condition:absences (LCons $body3 LNil)) $more))
        ($other $more)))))
; The judgments that conditions ask for themselves. A comparison brings the sort variables of its
; declaration in its sort.
(= (condition:asked $vars LNil) LNil)
(= (condition:asked $vars (LCons $premise $rest))
   (let $more (condition:asked $vars $rest)
     (case $premise
       (((query (absence $judgment) $arguments) (LCons (absence $judgment) $more))
        ((query (condition:comparison $sign $sort) $ends) (LCons (condition:compared $vars $sign $sort) $more))
        ((allof $from $member $body) (gslt:append (condition:asked $vars (LCons $body LNil)) $more))
        ($other $more)))))
(= (condition:compared $vars $sign $sort)
   (condition:comparison $sign $sort (gslt:filter-out $vars (gslt:filter-out $vars (gslt:base-sorts $sort)))))
(= (condition:asking $vars LNil) LNil)
(= (condition:asking $vars (LCons $premise $rest)) (LCons (condition:asks $vars $premise) (condition:asking $vars $rest)))
(= (condition:asks $vars $premise)
   (case $premise
     (((query (absence $judgment) $arguments) (query (condition:name (absence $judgment)) $arguments))
      ((query (condition:comparison $sign $sort) $ends) (query (condition:name (condition:compared $vars $sign $sort)) $ends))
      ((allof $from $member $body) (allof $from $member (condition:asks $vars $body)))
      ($other $other))))

; (Parts NAME VARS PREMISES) of a declaration
(= (condition:parts $body)
   (case $body
     (((dinference $name $context $premises $goal) (Parts $name LNil $premises))
      ((dequation (equation $name2 $context2 $premises2 $l2 $r2 $b2)) (Parts $name2 (scheme:binders $body) $premises2))
      ((drewrite (rewrite $name3 $context3 $premises3 $l3 $r3 $b3)) (Parts $name3 (scheme:binders $body) $premises3))
      ($other (Parts none LNil LNil)))))
(= (condition:items LNil) (Asked LNil LNil))
(= (condition:items (LCons (item $origin $label $body) $rest))
   (let* (((Parts $name $vars $premises) (condition:parts $body)) ((Asked $calls $asked) (condition:items $rest)))
     (Asked (gslt:append (condition:absences $premises) $calls) (gslt:append (condition:asked $vars $premises) $asked))))
(= (condition:rewritten LNil) LNil)
(= (condition:rewritten (LCons (item $origin $label $body) $rest))
   (let (Parts $asking $vars $all) (condition:parts $body)
     (LCons (item $origin $label
              (case $body
                (((dequation (equation $name $context $premises $l $r $b))
                  (dequation (equation $name $context (condition:asking $vars $premises) $l $r $b)))
                 ((drewrite (rewrite $name2 $context2 $premises2 $l2 $r2 $b2))
                  (drewrite (rewrite $name2 $context2 (condition:asking $vars $premises2) $l2 $r2 $b2)))
                 ($other $other))))
       (condition:rewritten $rest))))

; ---- what is wrong with it ----
; A declaration of a sort or a judgment, (some ITEM) or none, and the ports of the inputs of a judgment
(= (condition:declaration $kind $name LNil) none)
(= (condition:declaration $kind $name (LCons (item $origin $label $body) $rest))
   (if (== $label (lbl $kind $name)) (some (item $origin $label $body)) (condition:declaration $kind $name $rest)))
(= (condition:first-ports $count (scheme $vars $types)) (scheme $vars (gslt:take $count $types)))
(= (condition:first-ports $count (PortTelescope $names $types))
   (PortTelescope (gslt:take $count $names) (gslt:take $count $types)))

(= (condition:wrong $items LNil) none)
(= (condition:wrong $items (LCons (item $origin $label $body) $rest))
   (let (Parts $name $vars $premises) (condition:parts $body)
     (case (condition:wrong-call $items $name (condition:absences $premises))
       ((none (condition:wrong $items $rest)) ($bad $bad)))))
(= (condition:wrong-call $items $asking LNil) none)
(= (condition:wrong-call $items $asking (LCons $call $calls))
   (case $call
     (((judgment $name $arguments)
       (case (condition:declaration judgment $name $items)
         (((some (item $origin $label (djudgment $j $ports $inputs $observation)))
           (let $given (gslt:length $arguments)
             (if (== $given $inputs) (condition:wrong-call $items $asking $calls)
                 (gslt:bad (if (> $given $inputs) "the outputs of a judgment are left out after not"
                               "a judgment after not needs all its inputs") ($asking $name)))))
          ($none (gslt:bad "not asks an undeclared judgment" ($asking $name))))))
      ($bad $bad))))

; ---- the judgments of their own ----
; They stand before the declarations of the theory, whose last inferences can say what results mean (gslt:last-instance).
(= (condition:judgments $items LNil) LNil)
(= (condition:judgments $items (LCons $asked $more))
   (let $rest (condition:judgments $items $more)
     (case $asked
       (((absence $name)
         (let* (((some (item (origin $instance $kind $known) $label (djudgment $j $ports $inputs $observation)))
                   (condition:declaration judgment $name $items))
                ($first (condition:first-ports $inputs $ports)) ($formals (condition:formals $first)))
           (condition:judgment (origin (absent $instance) judgment $name) (condition:name $asked) $first $formals
             (absent (judgment $name (condition:values $formals))) $rest)))
        ((condition:comparison $sign $sort $vars)
         (let* (($types (LCons $sort (LCons $sort LNil))) ($formals2 (gslt:conversion-formals $types 0 LNil))
                ((LCons $l (LCons $r LNil)) (condition:values $formals2)))
           (condition:judgment (origin (condition:comparison $sign) judgment (condition:sort-origin $items $sort)) (condition:name $asked)
             (if (== $vars LNil) (PortTelescope LNil $types) (scheme $vars $types)) $formals2 (proving $sign $sort $sort $l $r) $rest)))))))
(= (condition:judgment (origin $instance $kind $known) $name $ports $formals $premise $rest)
   (LCons (item (origin $instance judgment $known) (lbl judgment $name) (djudgment $name $ports (gslt:length $formals) ordinary))
     (LCons (item (origin $instance inference $known) (lbl inference $name)
              (dinference $name (condition:context $ports $formals) (LCons $premise LNil) (judgment $name (condition:values $formals))))
       $rest)))
(= (condition:formals (scheme $vars $types)) (gslt:conversion-formals $types 0 LNil))
(= (condition:formals (PortTelescope LNil $types)) (gslt:conversion-formals $types 0 LNil))
(= (condition:formals (PortTelescope (LCons $x $xs) $types)) (gslt:telescope-context (LCons $x $xs) $types))
(= (condition:context (scheme $vars $types) $formals) (scheme $vars $formals))
(= (condition:context (PortTelescope $names $types) $formals) $formals)
(= (condition:values LNil) LNil)
(= (condition:values (LCons ($name $type) $rest)) (LCons (fvar $name) (condition:values $rest)))
; An extension can give a sort another name, and the comparison at it stays the same one.
(= (condition:sort-origin $items $sort)
   (case $sort
     (((tbase $name) (case (condition:declaration sort $name $items) (((some (item $origin $label $body)) $origin) ($none $name))))
      ((tcoll $kind $element) (tcoll $kind (condition:sort-origin $items $element)))
      ((tarrow $domain $result) (tarrow (condition:sort-origin $items $domain) (condition:sort-origin $items $result)))
      ((tfamily $head $sorts)
       (tfamily (condition:sort-origin $items (tbase $head)) (condition:sort-origins $items $sorts)))
      ($other $other))))
(= (condition:sort-origins $items LNil) LNil)
(= (condition:sort-origins $items (LCons $sort $sorts))
   (LCons (condition:sort-origin $items $sort) (condition:sort-origins $items $sorts)))

; The items of a theory whose rewrites and equations only ask judgments, (Ok ITEMS), or what is wrong
(= (condition:declare $items)
   (let (Asked $calls $asked) (condition:items $items)
     (if (and (== $calls LNil) (== $asked LNil)) (Ok $items)
         (case (condition:wrong $items $items)
           ((none (Ok (gslt:append (condition:judgments $items (gslt:dedup $asked)) (condition:rewritten $items))))
            ($bad $bad))))))
