; A rewrite is an inference of the judgment step(t, u): t goes to u in one step.
;
;    Beta : App(Lam(^x.b), a) ~> b[a]          step(App(Lam(b), a), b[a])
;    if s ~> t then Lam(^x.s) ~> Lam(^x.t)     fresh x { step(s[x], t[x]) }  |-  step(Lam(s), Lam(t))
;
; In a rewrite a variable depends on the binders around the place where the
; left side has it, or on the ones that it names there, ?p[x]. ARITIES holds
; how many these are, (NAME COUNT).

(= (petta:binder-name $depth) (gslt:format "v{}" (+ $depth 1)))

; ---- how many binders a variable depends on ----
(= (petta:arities $depth $pattern $known)
   (case $pattern
     (((fvar $name) (petta:arity $name $depth $known))
      ((apply invoke (LCons (fvar $function) $spine)) (petta:arity $function (gslt:length $spine) $known))
      ((apply $label $fields) (petta:arities-in $depth $fields $known))
      ((lambda $hint $body) (petta:arities (+ $depth 1) $body $known))
      ((bvar $index) (Arities $known))
      ((coll bag $members $rest)
       (case (petta:arities-in $depth $members $known)
         (((Arities $now) (case $rest (((some $name2) (petta:arities $depth (fvar $name2) $now)) ($_2 (Arities $now)))))
          ($bad $bad))))
      ($_ (gslt:bad "no equation for a left side of this form yet" $pattern)))))
(= (petta:arity $name $count $known)
   (case (gslt:lookup-type $known $name)
     ((none (Arities (LCons ($name $count) $known)))
      ((some $before) (if (== $before $count) (Arities $known)
                          (gslt:bad "a variable stands under different binders on the left" $name))))))
(= (petta:arities-in $depth LNil $known) (Arities $known))
(= (petta:arities-in $depth (LCons $field $fields) $known)
   (case (petta:arities $depth $field $known)
     (((Arities $now) (petta:arities-in $depth $fields $now)) ($bad $bad))))

; ---- a side as a tree ----
; SCOPE holds the names of the binders around it, nearest first. (Sides ARITIES
; CARRIERS) also knows the constructors over bags.
(= (petta:side $sides $scope $pattern)
   (case $pattern
     (((fvar $name)
       (case (let (Sides $arities $carriers) $sides (gslt:lookup-type $arities $name))
         ((none (gslt:bad "the right side has a variable that nothing determines" $name))
          ((some $count)
           (if (== $count 0) (token (gslt:format "${}" $name))
               (if (== $count (gslt:length $scope))
                   (form (LCons (token "@apply") (LCons (token (gslt:format "${}" $name)) (petta:name-tokens (gslt:reverse $scope)))))
                   (gslt:bad "a variable stands under other binders than on the left" $name)))))))
      ((apply invoke (LCons (fvar $function) $spine))
       (let $arguments (petta:sides $sides $scope $spine)
         (case (gslt:bad-in $arguments)
           (((some $bad5) $bad5)
            (none (case (let (Sides $arities5 $carriers5) $sides (gslt:lookup-type $arities5 $function))
                    ((none (gslt:bad "the right side has a variable that nothing determines" $function))
                     ($_5 (form (LCons (token "@apply") (LCons (token (gslt:format "${}" $function)) $arguments)))))))))))
      ((apply $label $fields)
       (case $fields
         (((LCons (coll bag $members $rest) LNil) (petta:side-bag $sides $scope (repr $label) $members $rest))
          ($_1 (let $trees (petta:sides $sides $scope $fields)
                 (case (gslt:bad-in $trees)
                   (((some $bad) $bad) (none (form (LCons (token (repr $label)) $trees))))))))))
      ((coll bag $members2 $rest2)
       (let (Sides $arities2 $carriers2) $sides
         (case (petta:joining $carriers2)
           (((LCons $only LNil) (petta:side-bag $sides $scope $only $members2 $rest2))
            ($_3 (gslt:bad "a bag without the constructor it belongs to" $pattern))))))
      ((lambda $hint $body) (petta:side-under $sides $scope $body))
      ((bvar $index)
       (case (gslt:nth $scope $index) (((some $name2) (token $name2)) (none (gslt:bad "a loose variable" $index)))))
      ((subst $body $value)
       (let* (($scoped (petta:side-under $sides $scope $body)) ($put (petta:side $sides $scope $value)))
         (case (gslt:bad-in (LCons $scoped (LCons $put LNil)))
           (((some $bad2) $bad2) (none (petta:form2 "@apply" $scoped $put))))))
      ($_ (gslt:bad "no equation for a side of this form yet" $pattern)))))
(= (petta:side-bag $sides $scope $label $members $rest)
   (let $trees (petta:sides $sides $scope $members)
     (case (gslt:bad-in $trees)
       (((some $bad) $bad)
        (none
         (let (Sides $arities $carriers) $sides
           (petta:bag $label (petta:without-unit $carriers $label $trees) (case $rest (((some $name) (gslt:format "${}" $name)) ($_ "none")))
             (petta:how $carriers $label))))))))
(= (petta:side-under $sides $scope $body)
   (let $name (petta:binder-name (gslt:length $scope))
     (case (petta:side $sides (LCons $name $scope) $body)
       (((gslt:bad $why $what) (gslt:bad $why $what))
        ($tree (petta:form1 (gslt:format "{}." $name) $tree))))))
(= (petta:sides $sides $scope LNil) LNil)
(= (petta:sides $sides $scope (LCons $pattern $patterns))
   (LCons (petta:side $sides $scope $pattern) (petta:sides $sides $scope $patterns)))
(= (petta:name-tokens LNil) LNil)
(= (petta:name-tokens (LCons $name $names)) (LCons (token $name) (petta:name-tokens $names)))

; ---- conditions ----
; "if s ~> t" where s depends on binders asks for a step under new names, and
; t depends on the same ones.
(= (petta:conditions $carriers $step $arities LNil) (Conditions LNil $arities))
(= (petta:conditions $carriers $step $arities (LCons $condition $rest))
   (case (petta:condition $carriers $step $arities $condition)
     (((Condition $premise $now)
       (case (petta:conditions $carriers $step $now $rest)
         (((Conditions $premises $last) (Conditions (LCons $premise $premises) $last)) ($bad $bad))))
      ($bad2 $bad2))))
(= (petta:condition $carriers $step $arities $condition)
   (case $condition
     (((step (fvar $from) (fvar $to))
       (case ((gslt:lookup-type $arities $from) (gslt:lookup-type $arities $to))
         ((((some $count) none)
           (let $names (petta:opened $count 1)
             (Condition (petta:opening $names
                          (petta:form2 $step (petta:at-names $from $names) (petta:at-names $to $names)))
                        (LCons ($to $count) $arities))))
          ($_ (petta:asked-condition $carriers $arities $step (LCons (fvar $from) (LCons (fvar $to) LNil)))))))
      ((step $from2 $to2) (petta:asked-condition $carriers $arities $step (LCons $from2 (LCons $to2 LNil))))
      ((judgment $name $arguments) (petta:asked-condition $carriers $arities $name $arguments))
      ((query $name2 $arguments2) (petta:asked-condition $carriers $arities $name2 $arguments2))
      ($_2 (gslt:bad "no equation for a condition of this form yet" $condition)))))
; "if J(s, t)" asks the judgment J. What it answers has new variables.
(= (petta:asked-condition $carriers $arities $name $arguments)
       (case (petta:new-variables $arities $arguments)
         (((Arities $now)
           (let $trees (petta:sides (Sides $now $carriers) LNil $arguments)
             (case (gslt:bad-in $trees)
               (((some $bad) $bad) (none (Condition (form (LCons (token $name) $trees)) $now))))))
          ($bad2 $bad2))))
(= (petta:new-variables $arities LNil) (Arities $arities))
(= (petta:new-variables $arities (LCons $argument $arguments))
   (case (petta:arities 0 $argument $arities)
     (((Arities $now) (petta:new-variables $now $arguments)) ($bad $bad))))
(= (petta:opened $count $n) (if (> $n $count) LNil (LCons (gslt:format "$_v{}" $n) (petta:opened $count (+ $n 1)))))
(= (petta:opening LNil $premise) $premise)
(= (petta:opening (LCons $name $names) $premise)
   (petta:form2 "fresh" (form (LCons (token $name) (LCons (token (repr "bound")) LNil))) (petta:opening $names $premise)))
(= (petta:at-names $variable $names)
   (let $formal (token (gslt:format "${}" $variable))
     (if (== $names LNil) $formal (form (LCons (token "@apply") (LCons $formal (petta:name-tokens $names)))))))

(= (petta:variable-names LNil) LNil)
(= (petta:variable-names (LCons ($name $count) $rest)) (LCons $name (petta:variable-names $rest)))
(= (petta:step-goal $carriers $step (rewrite $name $context $conditions $left $right $binding))
   (case (petta:arities 0 $left LNil)
     (((Arities $here)
       (case (petta:conditions $carriers $step $here $conditions)
         (((Conditions $premises $arities)
           (let* (($sides (Sides $arities $carriers)) ($from (petta:side $sides LNil $left)) ($to (petta:side $sides LNil $right)))
             (case (gslt:bad-in (LCons $from (LCons $to LNil)))
               (((some (gslt:bad $why $what)) (gslt:bad $why ($name $what)))
                (none (GoalClause $name (petta:variable-names $arities) (petta:form2 $step $from $to) $premises))))))
          ((gslt:bad $why2 $what2) (gslt:bad $why2 ($name $what2))))))
      ((gslt:bad $why3 $what3) (gslt:bad $why3 ($name $what3))))))
; ---- a step of a member ----
; "if s ~> t then {s, ...rest} ~> {t, ...rest}" lets any member of a bag take a
; step. If the bag joins, several members together are a member as well, and so
; is the unit. What these do is found without trying them, if every other rewrite
; of such a bag puts its remainder back into the same bag, unchanged, and none
; rewrites the unit or every term.
(= (petta:whole-bag $carriers $side)
   (case $side
     (((apply $label (LCons (coll bag $members $rest) LNil))
       (case (petta:carrier (repr $label) $carriers) (((some (Joins $unit)) (Whole (repr $label) $members $rest)) ($_1 none))))
      ((coll bag $members2 $rest2)
       (case (petta:joining $carriers) (((LCons $only LNil) (Whole $only $members2 $rest2)) ($_3 none))))
      ($_2 none))))
(= (petta:member-step? $carriers (rewrite $name $context $conditions $left $right $binding))
   (case ($conditions (petta:whole-bag $carriers $left) (petta:whole-bag $carriers $right))
     ((((LCons (step (fvar $s) (fvar $t)) LNil) (Whole $label (LCons (fvar $s2) LNil) (some $rest)) (Whole $label2 (LCons (fvar $t2) LNil) (some $rest2)))
       (and (and (== $s $s2) (== $t $t2)) (and (== $label $label2) (== $rest $rest2))))
      ($_ False))))
(= (petta:any-member-step $carriers LNil) False)
(= (petta:any-member-step $carriers (LCons $rule $rules))
   (if (petta:member-step? $carriers $rule) True (petta:any-member-step $carriers $rules)))
(= (petta:beside-member-steps $carriers LNil) none)
(= (petta:beside-member-steps $carriers (LCons $rule $rules))
   (if (petta:member-step? $carriers $rule) (petta:beside-member-steps $carriers $rules)
       (let (rewrite $name $context $conditions $left $right $binding) $rule
         (if (case ((petta:whole-bag $carriers $left) (petta:whole-bag $carriers $right))
               ((((Whole $label $members (some $rest)) (Whole $label2 $members2 (some $rest2)))
                 (and (and (== $label $label2) (== $rest $rest2)) (not (gslt:member $rest (petta:variables-in $members2)))))
                (((Whole $_ $_1 $_2) $_3) False)
                (($_4 $_5) (not (petta:any-or-unit $carriers $left)))))
             (petta:beside-member-steps $carriers $rules)
             (gslt:bad "beside a step of any member, a rewrite of the bag has to keep the other members" $name)))))
(= (petta:any-or-unit $carriers $left)
   (case $left
     (((fvar $_) True)
      ((apply $label LNil) (gslt:member (repr $label) (petta:units $carriers)))
      ($_1 False))))
(= (petta:units LNil) LNil)
(= (petta:units (LCons (Carrier $name $law) $rest))
   (case $law (((Joins (some $unit)) (LCons $unit (petta:units $rest))) ($_ (petta:units $rest)))))
(= (petta:variables-in LNil) LNil)
(= (petta:variables-in (LCons $side $sides))
   (gslt:append
     (case $side
       (((fvar $name) (LCons $name LNil))
        ((apply $_ $fields) (petta:variables-in $fields))
        ((lambda $_1 $body) (petta:variables-in (LCons $body LNil)))
        ((subst $body2 $value) (petta:variables-in (LCons $body2 (LCons $value LNil))))
        ((coll $_2 $members $rest) (gslt:append (petta:variables-in $members) (case $rest (((some $name2) (LCons $name2 LNil)) ($_3 LNil)))))
        ($_4 LNil)))
     (petta:variables-in $sides)))

(= (petta:step-port $judgment) (JudgmentPorts $judgment step (LCons 0 LNil) (LCons 1 LNil) ordinary))
(= (petta:checked-steps $carriers $step $rules)
   (case (if (petta:any-member-step $carriers $rules) (petta:beside-member-steps $carriers $rules) none)
     (((gslt:bad $why $what) (LCons (gslt:bad $why $what) LNil))
      ($_ (petta:step-goals $carriers $step $rules)))))
; In a step of any member the members are the ones that stand there. Other
; patterns may not have a variable for one.
(= (petta:members-of-step $carriers $rule $goal)
   (let (GoalClause $name $formals (form (LCons $step (LCons $from (LCons $to LNil)))) $premises) $goal
     (if (petta:member-step? $carriers $rule)
         (let (form (LCons $bag (LCons $label (LCons $members (LCons $rest $_))))) $from
           (GoalClause $name $formals
             (form (LCons $step (LCons (form (LCons $bag (LCons $label (LCons $members (LCons $rest (LCons (token "plain") LNil)))))) (LCons $to LNil)))) $premises))
         (case (petta:open-members (petta:joining $carriers) $from)
           ((LNil $goal) ((LCons $member $_1) (gslt:bad "a member of a bag that joins can stand for several" ($name $member))))))))
(= (petta:step-goals $carriers $step LNil) LNil)
(= (petta:step-goals $carriers $step (LCons $rule $rules))
   (LCons
     (let $goal (petta:step-goal $carriers $step $rule)
       (case $goal (((GoalClause $_ $_1 $_2 $_3) (petta:members-of-step $carriers $rule $goal)) ($bad $bad))))
     (petta:step-goals $carriers $step $rules)))
