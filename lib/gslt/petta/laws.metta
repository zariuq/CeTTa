; Constructors with laws.
;
; A constructor over a bag can join what it contains (flatten) and have a unit.
; An equation C(p, ...) = x whose right side is a variable of its left side
; lets C disappear. An equation C(x, ...) = t over different variables defines
; C, if t does not lead back to C. Such a term is built in its normal form by a
; function PREFIX:new-C, and every other place holds normal forms already. So terms
; that are equal by the laws are the same expression, and matching needs no
; search for them. That the members of a bag have no order is a law too. A term
; in the place of a variable can change what stands around it, so what
; binding:at and binding:close give is built again by PREFIX:normal-form.
;
; For that, two laws may not give one term two values, and a law may not look
; for a constructor that another law takes apart. Neither may a pattern of an
; inference: it would miss terms that are equal to the ones it finds.
;
; (Laws CARRIERS REDUCTIONS): (Carrier LABEL LAW) for a constructor over a bag,
; LAW plain or (Joins UNIT); (Reduction LABEL PATTERNS RESULT) for an equation.
; Any other law is refused.

(= (petta:carriers LNil) LNil)
(= (petta:carriers (LCons (grule $label $category $fields $law $notation) $rest))
   (let $more (petta:carriers $rest)
     (case $fields
       (((LCons (psimple $name (tcoll $kind $element)) LNil)
         (LCons (if (== $kind bag)
                    (case $law
                      (((algebra True $unit) (Carrier (repr $label) (Joins (case $unit (((some $zero) (some (repr $zero))) ($_ none))))))
                       ((algebra $_1 $_2) (gslt:bad "no equation for this law of a collection yet" $label))
                       ($_3 (Carrier (repr $label) plain))))
                    (gslt:bad "no equation for this kind of collection yet" ($label $kind)))
           $more))
        ($_4 (if (petta:any-bag (gslt:parameter-types $fields)) (LCons (Carrier "HashBag" plain) $more) $more))))))
; A bag can also be one of several fields, or what a judgment is about.
(= (petta:any-bag LNil) False)
(= (petta:any-bag (LCons $type $types)) (if (petta:bag-in $type) True (petta:any-bag $types)))
(= (petta:bag-in $type)
   (case $type
     (((some $inner) (petta:bag-in $inner))
      ((tcoll $_ $_1) True)
      ((tarrow $a $b) (if (petta:bag-in $a) True (petta:bag-in $b)))
      ((tmulti $c) (petta:bag-in $c))
      ($_2 False))))
(= (gslt:parameter-types LNil) LNil)
(= (gslt:parameter-types (LCons $field $fields)) (LCons (gslt:parameter-type $field) (gslt:parameter-types $fields)))
(= (petta:port-carriers LNil) LNil)
(= (petta:port-carriers (LCons (JudgmentPorts $name $telescope $_ $_1 $_2) $ports))
   (case $telescope
     (((PortTelescope $names $types) (if (petta:any-bag $types) (LCons (Carrier "HashBag" plain) LNil) (petta:port-carriers $ports)))
      ($_3 (petta:port-carriers $ports)))))
(= (petta:carrier $label LNil) none)
(= (petta:carrier $label (LCons (Carrier $name $law) $rest)) (if (== $name $label) (some $law) (petta:carrier $label $rest)))
(= (petta:carrier-names LNil) LNil)
(= (petta:carrier-names (LCons (Carrier $name $law) $rest)) (LCons $name (petta:carrier-names $rest)))
; A bag that a rewrite writes without a constructor stands for the one that joins.
(= (petta:joining LNil) LNil)
(= (petta:joining (LCons (Carrier $name $law) $rest))
   (case $law (((Joins $unit) (LCons $name (petta:joining $rest))) ($_ (petta:joining $rest)))))

(= (petta:reductions $carriers LNil) LNil)
(= (petta:reductions $carriers (LCons (equation $name $context $conditions $left $right $binding) $rest))
   (LCons
     (case ($conditions $left)
       (((LNil (apply $label $fields))
         (case (petta:arities-in 0 $fields LNil)
           (((Arities $arities)
             (let* (($sides (Sides $arities $carriers)) ($patterns (petta:sides $sides LNil $fields)) ($result (petta:side $sides LNil $right)))
               (case (gslt:bad-in (LCons $result $patterns))
                 (((some (gslt:bad $why $what)) (gslt:bad $why ($name $what)))
                  (none
                   (if (or (petta:projects $right $arities) (petta:defines $patterns LNil)) (Reduction (repr $label) $patterns $result)
                       (gslt:bad "no equation for this law yet" $name)))))))
            ($bad (gslt:bad "no equation for this law yet" $name)))))
        ($_2 (gslt:bad "no equation for this law yet" $name))))
     (petta:reductions $carriers $rest)))
(= (petta:projects $right $arities)
   (case $right (((fvar $name) (== (gslt:lookup-type $arities $name) (some 0))) ($_ False))))
; Different variables, each a field of its own or the body of a binder.
(= (petta:defines LNil $seen) True)
(= (petta:defines (LCons $pattern $patterns) $seen)
   (case (case (petta:binder $pattern) (((Binder $name $body) (petta:whole-scope $name $body)) ($_ (some $pattern))))
     (((some (token $text))
       (if (and (petta:formal? $text) (not (gslt:member $text $seen))) (petta:defines $patterns (LCons $text $seen)) False))
      ($_2 False))))

; A definition may use only what does not lead back to it.
(= (petta:labels-in $term)
   (case $term (((token $text) (LCons $text LNil)) ((form $fields) (gslt:collect-fields petta:labels-in $fields)))))
(= (petta:leads-to $reductions $label LNil $seen) False)
(= (petta:leads-to $reductions $label (LCons $here $more) $seen)
   (if (== $here $label) True
       (if (gslt:member $here $seen) (petta:leads-to $reductions $label $more $seen)
           (petta:leads-to $reductions $label (gslt:append (petta:used-by $reductions $here) $more) (LCons $here $seen)))))
(= (petta:used-by LNil $label) LNil)
(= (petta:used-by (LCons (Reduction $name $patterns $result) $rest) $label)
   (gslt:append (if (== $name $label) (petta:labels-in $result) LNil) (petta:used-by $rest $label)))
(= (petta:circular $reductions LNil) none)
(= (petta:circular $reductions (LCons (Reduction $label $patterns $result) $rest))
   (if (petta:leads-to $reductions $label (petta:labels-in $result) LNil)
       (gslt:bad "this law leads back to itself" $label) (petta:circular $reductions $rest)))

; What two laws say about one term. Their patterns are unified, with their
; formals apart, and the results have to be the same then. (Same PAIRS) unifies,
; none if nothing does, and open if a scope stands in the way.
(= (petta:apart $mark $term)
   (case $term
     (((token $text) (token (if (petta:formal? $text) (gslt:format "{}{}" $text $mark) $text)))
      ((form $fields) (form (petta:all-apart $mark $fields))))))
(= (petta:all-apart $mark LNil) LNil)
(= (petta:all-apart $mark (LCons $x $xs)) (LCons (petta:apart $mark $x) (petta:all-apart $mark $xs)))
(= (petta:filled-in $pairs $term)
   (case $term
     (((token $text)
       (case (if (petta:formal? $text) (gslt:lookup-type $pairs $text) none)
         (((some $value) (petta:filled-in $pairs $value)) ($_ (token $text)))))
      ((form $fields) (form (petta:all-filled-in $pairs $fields))))))
(= (petta:all-filled-in $pairs LNil) LNil)
(= (petta:all-filled-in $pairs (LCons $x $xs)) (LCons (petta:filled-in $pairs $x) (petta:all-filled-in $pairs $xs)))
(= (petta:unified $a $b $pairs)
   (case ((petta:filled-in $pairs $a) (petta:filled-in $pairs $b))
     ((((token $x) (token $y))
       (if (== $x $y) (Same $pairs)
           (if (petta:formal? $x) (Same (LCons ($x (token $y)) $pairs)) (if (petta:formal? $y) (Same (LCons ($y (token $x)) $pairs)) none))))
      (((form (LCons (token "binding:at") $_)) $_1) open)
      (($_2 (form (LCons (token "binding:at") $_3))) open)
      (((token $x2) $term) (if (petta:formal? $x2) (if (gslt:member $x2 (petta:formals $term)) none (Same (LCons ($x2 $term) $pairs))) none))
      (($term2 (token $y2)) (if (petta:formal? $y2) (if (gslt:member $y2 (petta:formals $term2)) none (Same (LCons ($y2 $term2) $pairs))) none))
      (((form $xs) (form $ys)) (petta:all-unified $xs $ys $pairs)))))
(= (petta:all-unified $xs $ys $pairs)
   (case ($xs $ys)
     (((LNil LNil) (Same $pairs))
      (((LCons $x $more) (LCons $y $rest))
       (case (petta:unified $x $y $pairs) (((Same $now) (petta:all-unified $more $rest $now)) ($other $other))))
      ($_ none))))
(= (petta:agree $first $second)
   (let* (((Reduction $label $patterns $result) $first) ((Reduction $name $others $value) $second))
     (if (not (== $label $name)) True
         (case (petta:all-unified (petta:all-apart ".1" (petta:values LNil $patterns)) (petta:all-apart ".2" (petta:values LNil $others)) LNil)
           ((none True)
            ((Same $pairs)
             (== (Key (petta:filled-in $pairs (petta:apart ".1" (petta:value LNil $result))))
                 (Key (petta:filled-in $pairs (petta:apart ".2" (petta:value LNil $value))))))
            ($_ False))))))
(= (petta:disagreeing LNil) none)
(= (petta:disagreeing (LCons $reduction $rest))
   (if (petta:agrees-with $reduction $rest) (petta:disagreeing $rest)
       (let (Reduction $label $_ $_1) $reduction (gslt:bad "two laws may give this constructor different values" $label))))
(= (petta:agrees-with $reduction LNil) True)
(= (petta:agrees-with $reduction (LCons $other $rest)) (if (petta:agree $reduction $other) (petta:agrees-with $reduction $rest) False))
(= (petta:entangled $lawful LNil) none)
(= (petta:entangled $lawful (LCons (Reduction $label $patterns $_) $rest))
   (case (petta:only (gslt:collect-fields petta:labels-in $patterns) $lawful)
     ((LNil (petta:entangled $lawful $rest))
      ((LCons $inner $_1) (gslt:bad "a law looks for a constructor that has a law itself" ($label $inner))))))

; The sides of a law or a rewrite have to be terms of the language, as they are
; for transforms.
(= (petta:ill-sorted $language LNil) none)
(= (petta:ill-sorted $language (LCons $rule $rules))
   (case (case $rule
           (((equation $_ $_1 $_2 $_3 $_4 $_5) (gslt:law-readings $language LNil $rule))
            ($_6 (case (gslt:rewrite-readings $language $rule) (((Readings LNil LNil) (gslt:missing-formation $rule)) ($fine $fine))))))
     (((gslt:invalid $why $what) (gslt:bad $why $what))
      ((gslt:bad $why2 $what2) (gslt:bad $why2 $what2))
      ((Readings $_7 $instances) (case (gslt:bad-in $instances) (((some $bad) $bad) ($_8 (petta:ill-sorted $language $rules)))))
      ($_9 (petta:ill-sorted $language $rules)))))
(= (petta:laws $language $ports)
   (let (language $_ $_1 $terms $equations $rewrites) $language
     (case (petta:ill-sorted $language (gslt:append $equations $rewrites))
       ((none (petta:laws-of $terms $ports $equations)) ($bad $bad)))))
(= (petta:laws-of $terms $ports $equations)
   (let* (($carriers (gslt:dedup (gslt:append (petta:carriers $terms) (petta:port-carriers $ports)))) ($reductions (petta:reductions $carriers $equations)))
     (case (gslt:bad-in (gslt:append $carriers $reductions))
       (((some $bad) $bad)
        (none
         (case (gslt:bad-in (LCons (petta:circular $reductions $reductions)
                              (LCons (petta:entangled (gslt:append (petta:joining $carriers) (petta:reduced-labels $reductions)) $reductions)
                                (LCons (petta:disagreeing $reductions) LNil))))
           (((some $bad2) $bad2) (none (Laws $carriers $reductions)))))))))
; PATTERNS of an inference, as (Patterns TERMS STEPS KNOWN), or what is wrong.
(= (petta:lawful-patterns (Laws $carriers $reductions) $patterns)
   (case $patterns
     (((Patterns $terms $steps $known)
       (case (petta:only (gslt:append (gslt:collect-fields petta:labels-in $terms) (petta:step-labels $steps)) (petta:reduced-labels $reductions))
         ((LNil (Patterns $terms $steps $known))
          ((LCons $label $_) (gslt:bad "a pattern has a constructor that a law takes apart" $label)))))
      ($bad $bad))))
(= (petta:step-labels LNil) LNil)
(= (petta:step-labels (LCons $step $steps))
   (gslt:append (case $step (((Let $pattern $value) (petta:labels-in $pattern)) ($_ LNil))) (petta:step-labels $steps)))
(= (petta:lawless? (Laws $carriers $reductions)) (and (== $reductions LNil) (== $carriers LNil)))
; The laws that throw a part of a term away, by constructor.
(= (petta:dropping (Laws $carriers $reductions)) (petta:dropping-in $reductions))
(= (petta:dropping-in LNil) LNil)
(= (petta:dropping-in (LCons (Reduction $label $patterns $result) $rest))
   (let $more (petta:dropping-in $rest)
     (if (== (gslt:filter-out (gslt:collect-fields petta:formals $patterns) (petta:kept $result)) LNil) $more (LCons $label $more))))
; What a scope is applied to may be thrown away, if its variable is not used.
(= (petta:kept $term)
   (case $term
     (((token $text) (petta:formals (token $text)))
      ((form (LCons (token "@apply") (LCons $scope $_))) (petta:kept $scope))
      ((form $fields) (gslt:collect-fields petta:kept $fields)))))
(= (petta:abbreviated-type $laws $rules)
   (if (== (petta:dropping $laws) LNil) none
       (let (Laws $carriers $reductions) $laws (petta:type-among (petta:reduced-labels $reductions) $rules))))
(= (petta:type-among $labels LNil) none)
(= (petta:type-among $labels (LCons (grule $label $category $_ $_1 $_2) $rules))
   (if (and (== $category "Sort") (gslt:member (repr $label) $labels)) (some $label) (petta:type-among $labels $rules)))
(= (petta:reduced-labels LNil) LNil)
(= (petta:reduced-labels (LCons (Reduction $label $_ $_1) $rest)) (LCons $label (petta:reduced-labels $rest)))

; ---- bags in a goal ----
; A constructor over a bag has the members as its fields and (@rest R) at the
; end. As (@bag LABEL (MEMBER ...) R HOW) patterns and values know it. R is none
; or a formal.
; HOW says what a pattern takes for the members: plain, the fields of LABEL, or
; what a constructor that joins has for one, with its unit or none.
(= (petta:bag $label $members $rest $how)
   (form (LCons (token "@bag") (LCons (token $label) (LCons (form $members) (LCons (token $rest) (LCons (token $how) LNil)))))))
(= (petta:how $carriers $label)
   (case (petta:carrier $label $carriers)
     (((some (Joins (some $unit))) (gslt:format "(some ({}))" $unit))
      ((some (Joins none)) "none")
      ($_ "plain"))))
; The members without the unit, which adds nothing.
(= (petta:without-unit $carriers $label $members)
   (case (petta:carrier $label $carriers)
     (((some (Joins (some $unit))) (gslt:remove-name (form (LCons (token $unit) LNil)) $members))
      ($_ $members))))
(= (petta:marked-bags $carriers $term)
   (case $term
     (((token $text) (token $text))
      ((form (LCons (token $head) $fields))
       (if (gslt:member $head (petta:carrier-names $carriers)) (petta:marked-bag $carriers $head $fields)
           (form (LCons (token $head) (petta:marked-all $carriers $fields)))))
      ((form (LCons (form (LCons (token "HashBag") $_)) $fields2)) (petta:marked-bag $carriers "HashBag" $fields2))
      ((form $fields3) (form (petta:marked-all $carriers $fields3))))))
(= (petta:marked-all $carriers LNil) LNil)
(= (petta:marked-all $carriers (LCons $x $xs)) (LCons (petta:marked-bags $carriers $x) (petta:marked-all $carriers $xs)))
(= (petta:marked-bag $carriers $label $fields)
   (let $how (petta:how $carriers $label)
     (case (petta:split-last $fields)
       (((Last $front (form (LCons (token "@rest") (LCons (token $rest) LNil))))
         (petta:bag $label (petta:marked-all $carriers (petta:without-unit $carriers $label $front)) $rest $how))
        ($_ (petta:bag $label (petta:marked-all $carriers (petta:without-unit $carriers $label $fields)) "none" $how))))))

(= (petta:bag-value $bound $members $rest)
   (case $members
     ((LNil (if (== $rest "none") (form (LCons (token "HashBag") LNil)) (token $rest)))
      ((LCons $member $more)
       (petta:form2 "collection:with" (petta:value $bound $member) (petta:bag-value $bound $more $rest))))))

; In a bag that joins, a variable for a member can also stand for several
; members, or for none, and a member with the same constructor for its own
; members. A pattern with one is refused.
(= (petta:open-members $joining $term)
   (case $term
     (((token $_) LNil)
      ((form (LCons (token "@bag") (LCons (token $label) (LCons (form $members) $rest))))
       (if (gslt:member $label $joining) (gslt:append (petta:open-among $label $members) (petta:open-members-in $joining $members))
           (petta:open-members-in $joining $members)))
      ((form $fields) (petta:open-members-in $joining $fields)))))
(= (petta:open-members-in $joining LNil) LNil)
(= (petta:open-members-in $joining (LCons $term $terms)) (gslt:append (petta:open-members $joining $term) (petta:open-members-in $joining $terms)))
(= (petta:open-among $label LNil) LNil)
(= (petta:open-among $label (LCons $member $members))
   (let $more (petta:open-among $label $members)
     (case $member
       (((token $text) (if (petta:formal? $text) (LCons $text $more) $more))
        ((form (LCons (token "@apply") (LCons (token $formal) $_))) (LCons $formal $more))
        ((form (LCons (token "@bag") (LCons (token $inner) $_1))) (if (== $inner $label) (LCons $inner $more) $more))
        ($_2 $more)))))
(= (petta:closed-members (Env $prefix $ports $deep $dialect $types (Laws $carriers $reductions)) $judgment $patterns)
   (if (gslt:member (petta:step-port $judgment) $ports) none
       (case (petta:open-members-in (petta:joining $carriers) $patterns)
         ((LNil none) ((LCons $name $_) (gslt:bad "a member of a bag that joins can stand for several" $name))))))

; The members are taken out one after the other, in every way.
(= (petta:bag-pattern $label $members $rest $how $bound $fresh $known)
   (if (and (not (== $rest "none")) (not (and (== $bound LNil) (== $fresh LNil))))
       (gslt:bad "no equation for a remainder under a binder yet" $rest)
       (let* (($raw (petta:spare "$_bag" $known)) ($items (gslt:format "{}.items" $raw)))
         (case (petta:members $members $items $raw 1 $bound $fresh (LCons $raw (LCons $items $known)))
           (((Members $steps $last $now)
             (Pattern (token $raw)
               (LCons (Bind (token $items)
                        (if (== $how "plain") (petta:form2 "collection:items" (token $label) (token $raw))
                            (petta:form3 "collection:parts" (token $label) (token $how) (token $raw))))
                 (gslt:append $steps (LCons (petta:remainder $rest $last $now) LNil)))
               (if (== $rest "none") $now (LCons $rest $now))))
            ($bad $bad))))))
(= (petta:members LNil $items $raw $n $bound $fresh $known) (Members LNil $items $known))
(= (petta:members (LCons $member $more) $items $raw $n $bound $fresh $known)
   (let $left (gslt:format "{}.{}" $raw $n)
     (case (petta:pattern $bound $fresh (LCons $left $known) $member)
       (((Pattern $term $steps $now)
         (case (petta:members $more $left $raw (+ $n 1) $bound $fresh $now)
           (((Members $others $last $then)
             (Members (LCons (Let (petta:form2 "picked" $term (token $left)) (petta:form1 "collection:pick" (token $items)))
                        (gslt:append $steps $others)) $last $then))
            ($bad $bad))))
        ($bad2 $bad2)))))
(= (petta:remainder $rest $last $known)
   (if (== $rest "none") (Must (petta:form2 "==" (token $last) (form LNil)))
       (if (gslt:member $rest $known)
           (Must (petta:form2 "binding:same" (petta:form2 "collection:of" (token "HashBag") (token $rest))
                   (petta:form2 "collection:of" (token "HashBag") (petta:form1 "collection:bag" (token $last)))))
           (Bind (token $rest) (petta:form1 "collection:bag" (token $last))))))

; ---- values built in their normal form ----
; The value says (@built LABEL BAG) for a bag. The rest is decided here.
(= (petta:lawful $prefix (Laws $carriers $reductions) $term)
   (let $lawful (not (petta:lawless? (Laws $carriers $reductions)))
     (petta:lawful-in $prefix $carriers (petta:reduced-labels $reductions) $lawful $term)))
(= (petta:lawful-in $prefix $carriers $reduced $lawful $term)
   (case $term
     (((token $text) (token $text))
      ((form (LCons (token "@built") (LCons (token $label) (LCons $bag LNil))))
       (let $inner (petta:lawful-in $prefix $carriers $reduced $lawful $bag)
         (case (petta:carrier $label $carriers)
           (((some (Joins $unit)) (petta:form1 (petta:builder $prefix $label) $inner))
            ((some plain) (petta:form2 "collection:of" (token $label) $inner))
            ($_ $inner)))))
      ((form (LCons (token $head) $fields))
       (let $new (petta:lawful-all $prefix $carriers $reduced $lawful $fields)
         (if (gslt:member $head $reduced) (form (LCons (token (petta:builder $prefix $head)) $new))
             (if (and $lawful (gslt:member $head (LCons "binding:at" (LCons "binding:close" LNil))))
                 (petta:form1 (petta:normal-form $prefix) (form (LCons (token $head) $new)))
                 (form (LCons (token $head) $new))))))
      ((form $fields2) (form (petta:lawful-all $prefix $carriers $reduced $lawful $fields2))))))
(= (petta:lawful-all $prefix $carriers $reduced $lawful LNil) LNil)
(= (petta:lawful-all $prefix $carriers $reduced $lawful (LCons $x $xs))
   (LCons (petta:lawful-in $prefix $carriers $reduced $lawful $x) (petta:lawful-all $prefix $carriers $reduced $lawful $xs)))
(= (petta:builder $prefix $label) (gslt:format "{}:new-{}" $prefix (str:char-slice $label 1 (- (str:char-length $label) 1))))
(= (petta:normal-form $prefix) (gslt:format "{}:normal-form" $prefix))

(= (petta:lawful-step $prefix $laws $step)
   (case $step
     ((($kind $pattern $value) ($kind $pattern (petta:lawful $prefix $laws $value)))
      (($kind2 $condition) ($kind2 (petta:lawful $prefix $laws $condition))))))
(= (petta:lawful-steps $prefix $laws LNil) LNil)
(= (petta:lawful-steps $prefix $laws (LCons $step $steps))
   (LCons (petta:lawful-step $prefix $laws $step) (petta:lawful-steps $prefix $laws $steps)))

; ---- the functions that build ----
(= (petta:builders $prefix (Laws $carriers $reductions))
   (if (petta:lawless? (Laws $carriers $reductions)) LNil
       (let* (($labels (gslt:dedup (petta:reduced-labels $reductions)))
              ($by-carrier (petta:carrier-builders $prefix $carriers))
              ($by-equation (petta:equation-builders $prefix (Laws $carriers $reductions) $labels $reductions))
              ($arms (petta:build-arms $prefix (gslt:append (petta:carrier-names $carriers) $labels) $carriers $reductions)))
         (gslt:append $by-carrier (gslt:append $by-equation
           (LCons (gslt:format "(= ({}:new-term $head $fields) (case $head ({} ($other (cons-atom $head $fields)))))" $prefix (str:join " " (gslt:list-to-tuple $arms)))
             (LCons (gslt:format "(= ({} $term) (collection:rebuild {}:new-term $term))" (petta:normal-form $prefix) $prefix) LNil)))))))
(= (petta:builder-names $prefix (Laws $carriers $reductions))
   (if (petta:lawless? (Laws $carriers $reductions)) LNil
       (LCons (petta:normal-form $prefix) (LCons (gslt:format "{}:new-term" $prefix)
         (petta:names-of-builders $prefix (gslt:append (petta:joining $carriers) (gslt:dedup (petta:reduced-labels $reductions))))))))
(= (petta:names-of-builders $prefix LNil) LNil)
(= (petta:names-of-builders $prefix (LCons $label $labels)) (LCons (petta:builder $prefix $label) (petta:names-of-builders $prefix $labels)))
(= (petta:carrier-builders $prefix LNil) LNil)
(= (petta:carrier-builders $prefix (LCons (Carrier $label $law) $rest))
   (let $more (petta:carrier-builders $prefix $rest)
     (case $law
       (((Joins $unit)
         (LCons (gslt:format "(= ({} $bag) (collection:algebra {} {} $bag))" (petta:builder $prefix $label) $label
                  (case $unit (((some $zero) (gslt:format "(some ({}))" $zero)) ($_ "none")))) $more))
        ($_1 $more)))))
(= (petta:arity-of $label (LCons (Reduction $name $patterns $_) $rest))
   (if (== $name $label) (gslt:length $patterns) (petta:arity-of $label $rest)))
(= (petta:equation-builders $prefix $laws LNil $reductions) LNil)
(= (petta:equation-builders $prefix $laws (LCons $label $labels) $reductions)
   (let* (($operands (petta:places (petta:arity-of $label $reductions) 1))
          ($plain (form (LCons (token $label) $operands)))
          ($asked (petta:one-or-many $operands))
          ($arms (gslt:append (petta:reduction-arms $prefix $laws $label $reductions) (LCons (form (LCons (token "$other") (LCons $plain LNil))) LNil))))
     (LCons (gslt:transform-text (petta:form2 "=" (form (LCons (token (petta:builder $prefix $label)) $operands))
                                   (petta:form2 "case" $asked (form $arms))))
       (petta:equation-builders $prefix $laws $labels $reductions))))
(= (petta:one-or-many $fields) (case $fields (((LCons $only LNil) $only) ($several (form (LCons (token (repr "fields")) $several))))))
(= (petta:reduction-arms $prefix $laws $label LNil) LNil)
(= (petta:reduction-arms $prefix $laws $label (LCons (Reduction $name $patterns $result) $rest))
   (let $more (petta:reduction-arms $prefix $laws $label $rest)
     (if (== $name $label)
         (case (petta:patterns LNil LNil LNil $patterns)
           (((Patterns $terms LNil $_) (LCons (form (LCons (petta:one-or-many $terms) (LCons (petta:lawful $prefix $laws (petta:deepened 0 (petta:value LNil $result))) LNil))) $more))
            ($_1 (LCons (gslt:bad "no equation for this law yet" $label) $more))))
         $more)))
; A term is built anew under its binders too, and then its parts have variables
; that are bound outside. Under more binders of RESULT they are counted from there.
(= (petta:deepened $count $term)
   (case $term
     (((token $text)
       (if (and (> $count 0) (petta:formal? $text)) (petta:form2 "binding:deeper" (petta:number $count) (token $text)) (token $text)))
      ((form (LCons (token "binding:scope") (LCons $body LNil))) (petta:form1 "binding:scope" (petta:deepened (+ $count 1) $body)))
      ((form $fields) (form (petta:all-deepened $count $fields))))))
(= (petta:all-deepened $count LNil) LNil)
(= (petta:all-deepened $count (LCons $x $xs)) (LCons (petta:deepened $count $x) (petta:all-deepened $count $xs)))
(= (petta:build-arms $prefix LNil $carriers $reductions) LNil)
(= (petta:build-arms $prefix (LCons $label $labels) $carriers $reductions)
   (LCons
     (case (petta:carrier $label $carriers)
       (((some plain)
         (if (== $label "HashBag") "(HashBag (collection:bag $fields))"
             (gslt:format "({} (let $bag (collection:bag $fields) (collection:of {} $bag)))" $label $label)))
        ((some $law) (gslt:format "({} (let $bag (cons-atom HashBag $fields) ({} $bag)))" $label (petta:builder $prefix $label)))
        ($_ (let $operands (petta:places (petta:arity-of $label $reductions) 1)
              (gslt:format "({} (let {} $fields {}))" $label (gslt:transform-text (form $operands))
                (gslt:transform-text (form (LCons (token (petta:builder $prefix $label)) $operands))))))))
     (petta:build-arms $prefix $labels $carriers $reductions)))
