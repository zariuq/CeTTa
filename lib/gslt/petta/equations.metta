; One inference, one equation.
;
; A judgment J with inputs and outputs is a function PREFIX:J of its inputs.
; An inference is an equation of that function. Its conclusion gives the
; pattern of the inputs, its premises follow one after the other, and its
; answer is the outputs of the conclusion. A judgment without outputs
; answers True, one with several answers ("J" OUTPUT ...).
;
; A premise fresh x:A in { ... } opens the name (binding:name DEPTH A). Only a
; judgment that can come to such a premise carries DEPTH, the number of names
; that are open around it, as its first operand. So names never meet, and a
; question asked twice opens the same names.
;
; An inference gives (Equation JUDGMENT INPUTS STEPS ANSWER NAME). What has no
; equation is refused as (gslt:bad REASON (NAME DETAIL)).
;
; Names that are added here begin with $_ or hold a point. No variable of a
; definition does.

; (Env PREFIX PORTS DEEP DIALECT TYPES LAWS): the judgments in DEEP carry the
; depth, TYPES are the type constructors without fields.
; (Place FRESH DEPTH COUNT): the open names, the operand and how many more.

; ---- names ----
; PREFIX:J is what others ask. If J carries the depth, or if terms have laws
; and J takes them in their normal form, its equations belong to a function of
; their own, which PREFIX:J asks. The names of such functions have a hyphen, so
; they are free, except where a definition quotes one.
(= (petta:function (Env $prefix $ports $deep $dialect $types $laws) $judgment)
   (token (gslt:format (if (gslt:member $judgment $deep) "{}:{}-under" (if (petta:lawless? $laws) "{}:{}" "{}:{}-normal")) $prefix $judgment)))
(= (petta:public (Env $prefix $ports $deep $dialect $types $laws) $judgment) (token (gslt:format "{}:{}" $prefix $judgment)))
(= (petta:open? (Env $prefix $ports $deep $dialect $types $laws) $judgment) (and (petta:lawless? $laws) (not (gslt:member $judgment $deep))))
(= (petta:names $env LNil) LNil)
(= (petta:names $env (LCons $judgment $rest))
   (let* (((token $a) (petta:public $env $judgment)) ((token $b) (petta:function $env $judgment)) ((token $c) (petta:defined $env $judgment)))
     (gslt:append (gslt:dedup (LCons $a (LCons $b (LCons $c LNil)))) (petta:names $env $rest))))
(= (petta:twice LNil) none)
(= (petta:twice (LCons $name $names)) (if (gslt:member $name $names) (some $name) (petta:twice $names)))
(= (petta:depth (Place $fresh $depth $count))
   (if (== $count 0) (token $depth) (petta:form2 "+" (token $depth) (petta:number $count))))
(= (petta:call (Env $prefix $ports $deep $dialect $types $laws) $place $judgment $inputs)
   (form (LCons (petta:function (Env $prefix $ports $deep $dialect $types $laws) $judgment)
           (if (gslt:member $judgment $deep) (LCons (petta:depth $place) $inputs) $inputs))))
(= (petta:answer $judgment $outputs)
   (case $outputs
     ((LNil (token "True"))
      ((LCons $only LNil) $only)
      ($several (form (LCons (token (repr $judgment)) $several))))))
(= (petta:ports $judgment LNil) none)
(= (petta:ports $judgment (LCons (JudgmentPorts $name $telescope $inputs $outputs $_) $rest))
   (if (== $name $judgment) (some (Ports $inputs $outputs)) (petta:ports $judgment $rest)))
(= (petta:without-value $known $terms)
   (gslt:filter-out (gslt:dedup (gslt:collect-fields petta:formals $terms)) $known))

; ---- premises ----
; (Steps STEPS KNOWN) or what is wrong.

(= (petta:asked $env $place $known $word $operands) (petta:asked-judgment $env $place $known (petta:judgment-name $word) $operands))
(= (petta:asked-judgment $env (Place $fresh $depth $count) $known $judgment $operands)
   (let (Env $prefix $ports $deep $dialect $types $laws) $env
     (case (petta:ports $judgment $ports)
       ((none (gslt:bad "no judgment of this name" $judgment))
        ((some (Ports $inputs $outputs))
         (let $given (gslt:select-ports $inputs $operands)
           (case (case (petta:closed-members $env $judgment (gslt:select-ports $outputs $operands))
                   (((gslt:bad $why $what) (gslt:bad $why $what)) ($_1 (petta:without-value $known $given))))
             (((gslt:bad $why2 $what2) (gslt:bad $why2 $what2))
              (LNil
               (case (petta:lawful-patterns $laws (petta:patterns LNil $fresh $known (gslt:select-ports $outputs $operands)))
                 (((Patterns $terms $steps $now)
                   (Steps (LCons ((petta:kind $known $terms) (petta:answer $judgment $terms)
                                      (petta:call $env (Place $fresh $depth $count) $judgment (petta:values LNil $given)))
                            $steps) $now))
                  ($bad $bad))))
              ((LCons $name $_) (gslt:bad "a premise asks with something that has no value yet" $name))))))))))

; What a premise answers is compared where it has a value already. Bind says
; that it is one formal without a value.
(= (petta:kind $known $terms)
   (case $terms
     (((LCons (token $text) LNil)
       (if (and (petta:formal? $text) (not (gslt:member $text $known))) Bind Let))
      ($_ Let))))

(= (petta:compared $known $left $right $yes $condition)
   (case (petta:without-value $known (LCons $left (LCons $right LNil)))
     ((LNil (Steps (LCons ($yes (petta:form2 $condition (petta:value LNil $left) (petta:value LNil $right))) LNil) $known))
      ((LCons $name $_) (gslt:bad "a comparison needs something that has no value yet" $name)))))

; not, once and collect read the answers of one question. (Question TREE BOUND):
; TREE gives a value for each answer, that of the formal or the formals in BOUND,
; which nothing has determined before.
(= (petta:question $env $place $known $judgment $operands)
   (case (petta:asked $env $place $known $judgment $operands)
     (((Steps $steps $now)
       (let $bound (petta:only (gslt:dedup (gslt:collect-fields petta:formals $operands)) (gslt:filter-out $now $known))
         (Question (petta:tree $steps (petta:tuple $bound)) $bound)))
      ($bad $bad))))
(= (petta:tuple $formals)
   (case $formals
     ((LNil (token "found"))
      ((LCons $only LNil) (token $only))
      ($several (form (LCons (token (repr "values")) (petta:name-tokens $several)))))))
(= (petta:taken $bound $answer)
   (case $bound (((LCons $only LNil) (Bind (token $only) $answer)) ($_ (Let (petta:tuple $bound) $answer)))))
; not leaves the outputs open that it does not write.
(= (petta:whatever (Env $prefix $ports $deep $dialect $types $laws) $word $operands)
   (case (petta:ports (petta:judgment-name $word) $ports)
     (((some (Ports $inputs $outputs))
       (petta:filled $operands (gslt:range-from 0 (+ (gslt:length $inputs) (gslt:length $outputs)))))
      ($_ $operands))))
(= (petta:filled $operands LNil) LNil)
(= (petta:filled $operands (LCons $i $more))
   (case $operands
     ((LNil (LCons (token (gslt:format "$_any{}" $i)) (petta:filled LNil $more)))
      ((LCons (token "$_") $rest) (LCons (token (gslt:format "$_any{}" $i)) (petta:filled $rest $more)))
      ((LCons $operand $rest2) (LCons $operand (petta:filled $rest2 $more))))))

(= (petta:premise $env (Place $fresh $depth $count) $known $premise)
   (case $premise
     (((form (LCons (token "fresh") (LCons (form (LCons (token $name) (LCons $sort LNil))) $inside)))
       (case (petta:premises $env (Place (LCons $name $fresh) $depth (+ $count 1)) (LCons $name $known) $inside)
         (((Steps $steps $now)
           (Steps (LCons (Let (token $name)
                              (petta:form2 "binding:name" (petta:depth (Place $fresh $depth $count))
                                           (let (Env $prefix $ports $deep $dialect $types $laws) $env (petta:value LNil (petta:sort-term $types $sort)))))
                         $steps)
                  (gslt:remove-name $name $now)))
          ($bad $bad))))
      ((form (LCons (token "absent") (LCons (form (LCons (token $judgment) $operands)) LNil)))
       (case (petta:question $env (Place $fresh $depth $count) $known $judgment (petta:whatever $env $judgment $operands))
         (((Question $answers $bound)
           (Steps (LCons (Must (petta:form2 "==" (petta:form1 "collapse" (petta:body $answers)) (form LNil))) LNil) $known))
          ($bad $bad))))
      ((form (LCons (token "once") (LCons (form (LCons (token $judgment2) $operands2)) LNil)))
       (case (petta:question $env (Place $fresh $depth $count) $known $judgment2 $operands2)
         (((Question $answers2 $bound2)
           (Steps (LCons (petta:taken $bound2 (petta:form1 "once" (petta:body $answers2))) LNil) (gslt:append $bound2 $known)))
          ($bad2 $bad2))))
      ((form (LCons (token "collect") (LCons (token $all) (LCons (token $each) (LCons (form (LCons (token $judgment3) $operands3)) LNil)))))
       (case (petta:question $env (Place $fresh $depth $count) $known $judgment3 $operands3)
         (((Question $answers3 $bound3)
           (if (== $bound3 (LCons $each LNil))
               (Steps (LCons (Bind (token $all) (petta:form1 "collection:bag" (petta:form1 "collapse" (petta:body $answers3)))) LNil) (LCons $all $known))
               (gslt:bad "what is collected leaves more open than the value" $bound3)))
          ($bad3 $bad3))))
      ((form (LCons (token "check") (LCons (form (LCons (token "apart") (LCons $left (LCons $right LNil)))) LNil)))
       (petta:compared $known $left $right MustNot "binding:same"))
      ((form (LCons (token "prove") (LCons $sort (LCons $left (LCons (token $relation) (LCons $right LNil))))))
       (case $relation
         (("=" (petta:compared $known $left $right Must "binding:same"))
          ("/=" (petta:compared $known $left $right MustNot "binding:same"))
          ($_ (petta:asked $env (Place $fresh $depth $count) $known $relation (LCons $left (LCons $right LNil)))))))
      ((form (LCons (token $judgment) $operands))
       (petta:asked $env (Place $fresh $depth $count) $known $judgment $operands))
      ($other (gslt:bad "no equation for a premise of this form yet" $other)))))
(= (petta:premises $env $place $known LNil) (Steps LNil $known))
(= (petta:premises $env $place $known (LCons $premise $rest))
   (case (petta:premise $env $place $known $premise)
     (((Steps $first $now)
       (case (petta:premises $env $place $now $rest)
         (((Steps $more $last) (Steps (gslt:append $first $more) $last)) ($bad $bad))))
      ($bad2 $bad2))))

; ---- an inference ----

(= (petta:equation $env (GoalClause $name $formals (form (LCons (token $word) $operands)) $premises))
   (let* (((Env $prefix $ports $deep $dialect $types $laws) $env) ($judgment (petta:judgment-name $word))
          ($depth (petta:unused "$depth" (petta:marked $formals) 1)))
     (case (petta:ports $judgment $ports)
       ((none (gslt:bad "no judgment of this name" ($name $judgment)))
        ((some (Ports $inputs $outputs))
         (case (case (petta:closed-members $env $judgment (gslt:select-ports $inputs $operands))
                 (((gslt:bad $why $what) (gslt:bad $why $what))
                  ($_1 (petta:input-patterns $env $judgment (petta:patterns LNil LNil LNil (gslt:select-ports $inputs $operands))))))
           (((Patterns $terms $checks $given)
             (case (petta:premises $env (Place LNil $depth 0) $given $premises)
               (((Steps $steps $known)
                 (let $answers (gslt:select-ports $outputs $operands)
                   (case (petta:without-value $known $answers)
                     ((LNil
                       (let $here (petta:laws-for $env $judgment)
                         (Equation $judgment (if (gslt:member $judgment $deep) (LCons (token $depth) $terms) $terms)
                           (petta:lawful-steps $prefix $here (gslt:append $checks $steps))
                           (petta:lawful $prefix $here (petta:answer $judgment (petta:values LNil $answers))) $name)))
                      ((LCons $formal $_) (gslt:bad "nothing determines a part of the answer" ($name $formal)))))))
                ((gslt:bad $reason $detail) (gslt:bad $reason ($name $detail))))))
            ((gslt:bad $reason2 $detail2) (gslt:bad $reason2 ($name $detail2))))))))))
; The sort judgment has to see every part of a term. If a law throws one away,
; it looks at terms as they are given.
(= (petta:laws-for $env $judgment)
   (let (Env $prefix $ports $deep $dialect $types $laws) $env
     (if (and (gslt:member (petta:sort-port $judgment) $ports) (not (== (petta:dropping $laws) LNil))) (Laws LNil LNil) $laws)))
(= (petta:input-patterns (Env $prefix $ports $deep $dialect $types $laws) $judgment $patterns)
   (if (gslt:member (petta:sort-port $judgment) $ports) $patterns (petta:lawful-patterns $laws $patterns)))
(= (petta:marked LNil) LNil)
(= (petta:marked (LCons $name $names)) (LCons (gslt:format "${}" $name) (petta:marked $names)))
(= (petta:unused $name $names $n)
   (if (gslt:member $name $names) (petta:unused (gslt:format "{}.{}" $name $n) $names (+ $n 1)) $name))
(= (petta:each-equation $env LNil) LNil)
(= (petta:each-equation $env (LCons $clause $clauses))
   (LCons (petta:equation $env (petta:marked-goal $env $clause)) (petta:each-equation $env $clauses)))
(= (petta:marked-goal (Env $prefix $ports $deep $dialect $types (Laws $carriers $reductions)) (GoalClause $name $formals $goal $premises))
   (let $own (petta:own-names (petta:formals $goal) $premises)
     (GoalClause $name $formals (petta:marked-bags $carriers $goal) (petta:marked-all $carriers $own))))
; A judgment that is called like a word of transform programs, such as once,
; comes with quotes. The word itself has none.
(= (petta:judgment-name $word)
   (if (str:starts-with $word "\"") (str:char-slice $word 1 (- (str:char-length $word) 1)) $word))
; The variable that fresh or collect gives has a value only inside of it. If
; the name stands anywhere else, it gets another one.
(= (petta:own-names $taken LNil) LNil)
(= (petta:own-names $taken (LCons $premise $rest))
   (let $here (petta:own-name (gslt:append (gslt:collect-fields petta:formals $rest) $taken) $premise)
     (LCons $here (petta:own-names (gslt:append (petta:formals $here) $taken) $rest))))
(= (petta:own-name $others $premise)
   (case $premise
     (((form (LCons (token "fresh") (LCons (form (LCons (token $x) $sort)) $inside)))
       (let (Own $name $within) (petta:own-scope $others $x $inside)
         (form (LCons (token "fresh") (LCons (form (LCons (token $name) $sort)) $within)))))
      ((form (LCons (token "collect") (LCons (token $all) (LCons (token $y) $inside2))))
       (let (Own $name2 $within2) (petta:own-scope (LCons $all $others) $y $inside2)
         (form (LCons (token "collect") (LCons (token $all) (LCons (token $name2) $within2))))))
      ($_ $premise))))
(= (petta:own-scope $others $x $inside)
   (let* (($within (petta:own-names (LCons $x $others) $inside)) ($names (gslt:append (gslt:collect-fields petta:formals $within) $others)))
     (if (gslt:member $x $others) (let $name (petta:unused $x $names 1) (Own $name (petta:exchanged $x $name $within))) (Own $x $within))))
(= (petta:exchanged $from $to LNil) LNil)
(= (petta:exchanged $from $to (LCons $term $terms))
   (LCons (case $term
            (((token $text) (token (if (== $text $from) $to $text)))
             ((form $fields) (form (petta:exchanged $from $to $fields)))))
     (petta:exchanged $from $to $terms)))

; ---- the judgments that open names ----

(= (petta:judgments-asked LNil) LNil)
(= (petta:judgments-asked (LCons $premise $rest))
   (gslt:append
     (case $premise
       (((form (LCons (token "fresh") (LCons $_ $inside))) (LCons "fresh" (petta:judgments-asked $inside)))
        ((form (LCons (token "absent") $inside)) (petta:judgments-asked $inside))
        ((form (LCons (token "once") $inside)) (petta:judgments-asked $inside))
        ((form (LCons (token "collect") (LCons $_1 (LCons $_2 $inside)))) (petta:judgments-asked $inside))
        ((form (LCons (token $word) $_)) (LCons (petta:judgment-name $word) LNil))
        ($_ LNil)))
     (petta:judgments-asked $rest)))
(= (petta:deep $clauses $deep)
   (let $more (petta:deeper $clauses $deep)
     (if (== (gslt:length $more) (gslt:length $deep)) (gslt:remove-name "fresh" $deep) (petta:deep $clauses $more))))
(= (petta:deeper LNil $deep) $deep)
(= (petta:deeper (LCons (GoalClause $name $formals (form (LCons (token $word) $_)) $premises) $rest) $deep)
   (let $judgment (petta:judgment-name $word)
     (petta:deeper $rest
       (if (or (gslt:member $judgment $deep) (not (gslt:any-member (petta:judgments-asked $premises) $deep))) $deep
           (LCons $judgment $deep)))))

; ---- as text ----

(= (petta:body $tree)
   (case $tree
     (((Leaf $answer) $answer)
      ((Do (Let $pattern $value) $rest) (petta:form3 "let" $pattern $value (petta:body $rest)))
      ((Do (Bind $formal $value2) $rest2)
       (if (== (Key $rest2) (Key (Leaf $formal))) $value2 (petta:form3 "let" $formal $value2 (petta:body $rest2))))
      ((Do (Must $condition) $rest3) (petta:form3 "if" $condition (petta:body $rest3) (petta:nothing)))
      ((Do (MustNot $condition2) $rest4) (petta:form3 "if" $condition2 (petta:nothing) (petta:body $rest4)))
      ((Choose $value3 $arms) (petta:form2 "case" $value3 (form (petta:arms $arms))))
      ((Test $condition3 $yes $no) (petta:form3 "if" $condition3 (petta:body $yes) (petta:body $no)))
      ((Each LNil) (petta:nothing))
      ((Each $trees) (petta:form1 "superpose" (form (petta:bodies $trees))))
      ((Meet $value4 $arms2)
       (let $seen (token (petta:unused "$_answer" (gslt:collect-fields petta:arm-formals $arms2) 1))
         (petta:form3 "let" $seen $value4 (petta:form1 "superpose" (form (petta:met $seen $arms2)))))))))
(= (petta:bodies LNil) LNil)
(= (petta:bodies (LCons $tree $trees)) (LCons (petta:body $tree) (petta:bodies $trees)))
(= (petta:arms LNil) LNil)
(= (petta:arms (LCons (Arm $pattern $tree) $rest))
   (LCons (form (LCons $pattern (LCons (petta:body $tree) LNil))) (petta:arms $rest)))
(= (petta:met $seen LNil) LNil)
(= (petta:met $seen (LCons (Arm $pattern $tree) $rest))
   (LCons (petta:form3 "let" $pattern $seen (petta:body $tree)) (petta:met $seen $rest)))
(= (petta:arm-formals (Arm $pattern $tree)) (petta:formals (petta:form2 "arm" $pattern (petta:body $tree))))
(= (petta:nothing) (form (LCons (token "empty") LNil)))
(= (petta:written $env (Joined $judgment $inputs $tree))
   (let (Env $prefix $ports $deep $dialect $types $laws) $env
     (petta:form2 "=" (form (LCons (petta:defined $env $judgment) $inputs))
       (if (== $dialect he) (petta:answer-first (petta:body $tree)) (petta:body $tree)))))
; Where a question has no answer, case goes on with the answer Empty in HE, and
; an arm for every other value would take it. let does not go on. If there is an
; arm for Empty, that is what is wanted.
(= (petta:answer-first $term)
   (case $term
     (((form (LCons (token "case") (LCons $value (LCons (form $arms) LNil))))
       (let* (($asked (petta:answer-first $value)) ($then (form (petta:all-answer-first $arms))))
         (if (if (petta:for-no-answer $arms) False (petta:for-any-value $arms))
             (let $seen (token (petta:unused "$_value" (gslt:append (petta:formals $asked) (petta:formals $then)) 1))
               (petta:form3 "let" $seen $asked (petta:form2 "case" $seen $then)))
             (petta:form2 "case" $asked $then))))
      ((form $fields) (form (petta:all-answer-first $fields)))
      ($token $token))))
(= (petta:all-answer-first LNil) LNil)
(= (petta:all-answer-first (LCons $term $terms)) (LCons (petta:answer-first $term) (petta:all-answer-first $terms)))
(= (petta:for-no-answer $arms) (case $arms (((LCons (form (LCons (token "Empty") $_)) $_1) True) ($_2 False))))
(= (petta:for-any-value LNil) False)
(= (petta:for-any-value (LCons (form (LCons $pattern $_)) $arms))
   (case $pattern (((token $text) (if (petta:formal? $text) True (petta:for-any-value $arms))) ($_1 (petta:for-any-value $arms)))))

; HE answers a call that no equation takes with the call itself. So there the
; equations belong to one more function, NAME-raw, and NAME asks it and drops
; such an answer.
(= (petta:defined (Env $prefix $ports $deep $dialect $types $laws) $judgment)
   (let (token $name) (petta:function (Env $prefix $ports $deep $dialect $types $laws) $judgment)
     (token (if (== $dialect he) (gslt:format "{}-raw" $name) $name))))
(= (petta:guards (Env $prefix $ports $deep $dialect $types $laws) $judgments)
   (case $dialect
     ((he (petta:each-guard (Env $prefix $ports $deep $dialect $types $laws) $judgments))
      (relay (petta:each-last (Env $prefix $ports $deep $dialect $types $laws) $judgments))
      ($_ LNil))))
; Relay keeps such a call as well, and there one more equation without an answer does.
(= (petta:each-last $env LNil) LNil)
(= (petta:each-last $env (LCons $judgment $rest))
   (LCons (relay:no-other (petta:function $env $judgment) (petta:operands $env $judgment)) (petta:each-last $env $rest)))
; Whatever a run by the definition uses is written here: an equation, or a question
; without an equation around it. relay_definitions.metta says what is written in another
; way in Relay.
(= (petta:in-dialect $dialect $form)
   (if (== $dialect relay)
       (case $form (((form (LCons (token "=") (LCons $head (LCons $body LNil)))) (relay:defined-equation $form)) ($_ (relay:defined LNil $form)))) $form))
(= (petta:text-in $dialect $form) (gslt:transform-text (petta:in-dialect $dialect $form)))
(= (petta:texts-in $dialect LNil) LNil)
(= (petta:texts-in $dialect (LCons $form $forms)) (LCons (petta:text-in $dialect $form) (petta:texts-in $dialect $forms)))
(= (petta:dialect-of (Env $prefix $ports $deep $dialect $types $laws)) $dialect)
(= (petta:each-guard $env LNil) LNil)
(= (petta:each-guard $env (LCons $judgment $rest))
   (let* (($operands (petta:operands $env $judgment)) ($inner (petta:defined $env $judgment)))
     (LCons (gslt:transform-text
              (petta:form2 "=" (form (LCons (petta:function $env $judgment) $operands))
                (petta:form2 "binding:answered" $inner (form (LCons $inner $operands)))))
            (petta:each-guard $env $rest))))
(= (petta:places $count $n)
   (if (> $n $count) LNil (LCons (token (gslt:format "${}" $n)) (petta:places $count (+ $n 1)))))
(= (petta:texts $env LNil) LNil)
(= (petta:texts $env (LCons $equation $equations))
   (LCons (petta:text-in (petta:dialect-of $env) (petta:written $env $equation)) (petta:texts $env $equations)))

; The program for the goals of a definition: (MeTTa COUNT EQUATIONS). COUNT is
; the number of its inferences with the sorts of its terms. An equation is a text. The other equations are
; the entries for the PUBLIC judgments, those that the definition declares.
;
; Run asks a judgment with its inputs. Check asks with a proof. What comes from
; outside has to be a proof first: a term of the sort Proof, without loose
; variables and names. Then the public judgment, which has no depth, asks the
; one that has it.
; The judgments and rewrites of a definition as (Definition ENV COUNT JOINED), before they are text.
(= (petta:definition $dialect $prefix $goals)
   (case $goals
     (((Goals $language $ports $clauses $items $ordinary)
       (let* (((language $n $types $terms $equations $rewrites) $language)
              ($laws (petta:laws $language $ports)) ($step (petta:unused "step" (petta:port-names $ports) 1)) ($path (petta:unused "steps" (petta:port-names $ports) 1))
              ($asking (petta:named-steps $step $path $clauses)) ($paths (petta:asks-for? $path $asking)))
         (case $laws
           (((Laws $carriers $reductions)
             (let $all (gslt:append $asking (gslt:append (petta:checked-steps $carriers $step $rewrites) (if $paths (petta:path-clauses $step $path) LNil)))
               (case (gslt:bad-in $all)
                 (((some $bad) (gslt:diagnostic $bad))
                  (none
                   (let* (($stepping (or $paths (petta:asks-for? $step $asking)))
                          ($asked (gslt:append $ports
                                    (gslt:append (if (and (== $rewrites LNil) (not $stepping)) LNil (LCons (petta:step-port $step) LNil))
                                      (if $paths (LCons (petta:step-port $path) LNil) LNil))))
                          ($env (Env $prefix $asked (petta:deep $all (LCons "fresh" LNil)) $dialect (petta:type-names (gslt:language-terms $language)) $laws)))
                     (petta:equations-of $env $all)))))))
            ($unlawful (gslt:diagnostic $unlawful))))))
      ($bad2 $bad2))))
; A premise "[S] a ~> b" asks for a step, and "[S] a ~>* b" for any number of them.
(= (petta:named-steps $step $path LNil) LNil)
(= (petta:named-steps $step $path (LCons $clause $rest))
   (LCons (case $clause (((GoalClause $name $formals $goal $premises) (GoalClause $name $formals $goal (petta:each-named-step $step $path $premises))) ($_ $clause)))
     (petta:named-steps $step $path $rest)))
(= (petta:each-named-step $step $path LNil) LNil)
(= (petta:each-named-step $step $path (LCons $form $forms))
   (LCons
     (case $form
       (((form (LCons (token "prove") (LCons $sort (LCons $a (LCons (token "~>") (LCons $b LNil)))))) (petta:form2 $step $a $b))
        ((form (LCons (token "prove") (LCons $sort2 (LCons $a2 (LCons (token "~>*") (LCons $b2 LNil)))))) (petta:form2 $path $a2 $b2))
        ((form $fields) (form (petta:each-named-step $step $path $fields)))
        ($_ $form)))
     (petta:each-named-step $step $path $forms)))
(= (petta:asks-for? $judgment LNil) False)
(= (petta:asks-for? $judgment (LCons $clause $rest))
   (if (case $clause (((GoalClause $name $formals $goal $premises) (petta:any-head? $judgment $premises)) ($_ False))) True (petta:asks-for? $judgment $rest)))
(= (petta:any-head? $word LNil) False)
(= (petta:any-head? $word (LCons $form $forms))
   (if (case $form (((form (LCons (token $head) $fields)) (if (== $head $word) True (petta:any-head? $word $fields))) ((form $fields2) (petta:any-head? $word $fields2)) ($_ False)))
       True (petta:any-head? $word $forms)))
(= (petta:path-clauses $step $path)
   (let* (($x (token "$x")) ($y (token "$y")) ($z (token "$z")))
     (LCons (GoalClause "NoStep" (LCons "x" LNil) (petta:form2 $path $x $x) LNil)
       (LCons (GoalClause "OneMoreStep" (LCons "x" (LCons "y" (LCons "z" LNil))) (petta:form2 $path $x $z) (LCons (petta:form2 $step $x $y) (LCons (petta:form2 $path $y $z) LNil))) LNil))))
(= (petta:equations-of $env $clauses)
   (let $equations (petta:each-equation $env $clauses)
     (case (gslt:bad-in $equations)
       (((some $bad) (gslt:diagnostic $bad))
        (none
         (let* (($judgments (petta:asked-judgments $env))
                ($answerless (petta:answerless $env (gslt:filter-out $judgments (petta:equation-judgments $equations)))))
           (Definition $env (gslt:length $equations) (gslt:append (petta:shared $judgments $equations) $answerless))))))))
(= (petta:program $use $public $dialect $prefix $goals)
   (case $goals
     (((Goals $language $ports $clauses $items $ordinary)
       (let $rules (gslt:language-terms $language)
         (case $use
           ((run
             (case (petta:definition $dialect $prefix $goals)
               (((Definition $env $count $joined)
                 (let* (((Env $p $asked $deep $d $t $laws) $env) ($unanswered (petta:unanswered $joined)))
                   (petta:assembled (Definition $env $count (petta:asking-outside $env $unanswered $joined))
                     (gslt:append (petta:builders $prefix $laws) (petta:outside $env $unanswered (petta:port-names $asked))))))
                ($refused $refused))))
            (check
             (let* (((language $n2 $types2 $terms2 $equations2 $rewrites2) $language)
                    ($laws2 (petta:laws $language $ports))
                    ($sort (petta:unused "sort" (petta:port-names $ports) 1))
                    ($types3 (petta:type-names $rules))
                    ($all2 (gslt:append $clauses (petta:sort-goals $sort $types3 $rules)))
                    ($env2 (Env $prefix (LCons (petta:sort-port $sort) $ports) (LCons $sort (petta:port-names $ports)) $dialect $types3 $laws2)))
               (case (gslt:bad-in (LCons $laws2 $all2))
                 (((some $bad3) (gslt:diagnostic $bad3))
                  (none
                   (case (petta:abbreviated-type $laws2 $rules)
                     (((some $type) (gslt:invalid "a type has a law, and another law throws a part of its term away" $type))
                      ($_ (petta:assembled (petta:equations-of $env2 $all2)
                            (gslt:append (petta:builders $prefix $laws2) (petta:entries $env2 $sort $public)))))))))))))))
      ($bad2 $bad2))))
; Terms from texts have names for their bound variables. NAME:J takes and gives
; such terms, and NAME-terms:J has the equations. If no term binds anything,
; both are the same.
(= (petta:program-called $use $public $dialect $called $goals)
   (case $called
     (((texts $name)
       (if (petta:binds-nothing? $goals) (petta:program $use $public $dialect $name $goals)
           (case (petta:program $use $public $dialect (gslt:format "{}-terms" $name) $goals)
             (((MeTTa $count $equations)
               (MeTTa $count (gslt:append $equations (petta:text-entries $name (petta:asked-with $use $public $goals)))))
              ($bad $bad)))))
      ($_ (petta:program $use $public $dialect $called $goals)))))
(= (petta:binds-nothing? $goals)
   (case $goals
     (((Goals (language $_ $_1 $terms $_2 $_3) $ports $clauses $items $ordinary)
       (if (petta:any-binder $terms) False (not (petta:any-arrow $ports))))
      ($_4 True))))
(= (petta:any-binder LNil) False)
(= (petta:any-binder (LCons (grule $label $category $fields $law $notation) $rest))
   (if (petta:arrow-among (gslt:parameter-types $fields)) True (petta:any-binder $rest)))
(= (petta:any-arrow LNil) False)
(= (petta:any-arrow (LCons (JudgmentPorts $name $telescope $_ $_1 $_2) $ports))
   (if (case $telescope (((PortTelescope $names $types) (petta:arrow-among $types)) ($_3 False))) True (petta:any-arrow $ports)))
(= (petta:arrow-among LNil) False)
(= (petta:arrow-among (LCons $type $types))
   (if (case $type (((some (tarrow $_ $_1)) True) ((tarrow $_2 $_3) True) ($_4 False))) True (petta:arrow-among $types)))
; Each judgment that is asked from outside, with the number of its operands.
(= (petta:asked-with $use $public $goals)
   (let (Goals (language $_ $_1 $terms $_2 $rewrites) $ports $clauses $items $ordinary) $goals
     (if (== $use check) (petta:each-with-one $public)
         (gslt:append (petta:each-with-inputs $ports)
           (if (== $rewrites LNil) LNil (LCons (Asked (petta:unused "step" (petta:port-names $ports) 1) 1) LNil))))))
(= (petta:each-with-one LNil) LNil)
(= (petta:each-with-one (LCons $name $names)) (LCons (Asked $name 1) (petta:each-with-one $names)))
(= (petta:each-with-inputs LNil) LNil)
(= (petta:each-with-inputs (LCons (JudgmentPorts $name $_ $inputs $_1 $_2) $ports))
   (LCons (Asked $name (gslt:length $inputs)) (petta:each-with-inputs $ports)))
(= (petta:text-entries $name LNil) LNil)
(= (petta:text-entries $name (LCons (Asked $judgment $count) $rest))
   (let $operands (petta:places $count 1)
     (LCons (gslt:transform-text
              (petta:form2 "=" (form (LCons (token (gslt:format "{}:{}" $name $judgment)) $operands))
                (petta:form1 "binding:with-names"
                  (form (LCons (token (gslt:format "{}-terms:{}" $name $judgment)) (petta:each-unnamed $operands))))))
       (petta:text-entries $name $rest))))
(= (petta:each-unnamed LNil) LNil)
(= (petta:each-unnamed (LCons $x $xs)) (LCons (petta:form1 "binding:without-names" $x) (petta:each-unnamed $xs)))
(= (petta:port-names LNil) LNil)
(= (petta:port-names (LCons (JudgmentPorts $name $_1 $_2 $_3 $_4) $rest)) (LCons $name (petta:port-names $rest)))
; From outside a judgment is asked without the depth, which is 0 there. If the
; terms have laws, what comes in is built in its normal form.
; For one without inferences it has no answers. The program that uses the
; definition can add an equation for it, and the inner function asks that.
(= (petta:outside $env $unanswered LNil) LNil)
(= (petta:outside $env $unanswered (LCons $judgment $rest))
   (if (petta:open? $env $judgment) (petta:outside $env $unanswered $rest)
       (let* (((Env $prefix $ports $deep $dialect $types $laws) $env)
              ((some (Ports $inputs $outputs)) (petta:ports $judgment $ports))
              ($operands (petta:places (gslt:length $inputs) 1))
              ($taken (if (petta:lawless? $laws) $operands (petta:each-normal $prefix $operands))))
         (LCons (gslt:transform-text (petta:form2 "=" (form (LCons (petta:public $env $judgment) $operands))
                                       (if (gslt:member $judgment $unanswered) (petta:nothing)
                                           (form (LCons (petta:function $env $judgment)
                                                   (if (gslt:member $judgment $deep) (LCons (token "0") $taken) $taken))))))
                (petta:outside $env $unanswered $rest)))))
(= (petta:unanswered LNil) LNil)
(= (petta:unanswered (LCons (Joined $judgment $inputs $tree) $rest))
   (let $more (petta:unanswered $rest) (case $tree (((Each LNil) (LCons $judgment $more)) ($_ $more)))))
(= (petta:asking-outside $env $unanswered LNil) LNil)
(= (petta:asking-outside $env $unanswered (LCons (Joined $judgment $inputs $tree) $rest))
   (LCons
     (if (and (gslt:member $judgment $unanswered) (not (petta:open? $env $judgment)))
         (let* (((Env $prefix $ports $deep $dialect $types $laws) $env) ($given (if (gslt:member $judgment $deep) (let (LCons $_ $others) $inputs $others) $inputs))
                ($asked (form (LCons (petta:public $env $judgment) $given))) ($answer (token "$_answer")))
           (Joined $judgment $inputs
             (if (petta:lawless? $laws) (Leaf $asked) (Do (Bind $answer $asked) (Leaf (petta:form1 (petta:normal-form $prefix) $answer))))))
         (Joined $judgment $inputs $tree))
     (petta:asking-outside $env $unanswered $rest)))
(= (petta:each-normal $prefix LNil) LNil)
(= (petta:each-normal $prefix (LCons $x $xs)) (LCons (petta:form1 (petta:normal-form $prefix) $x) (petta:each-normal $prefix $xs)))
(= (petta:asked-judgments (Env $prefix $ports $deep $dialect $types $laws)) (petta:port-names $ports))
(= (petta:assembled $definition $entries)
   (case $definition
     (((Definition $env $count $joined)
       (let* (((Env $prefix $ports $deep $dialect $types $laws) $env) ($judgments (petta:asked-judgments $env)))
         (case (petta:twice (gslt:append (petta:names $env $judgments) (petta:builder-names $prefix $laws)))
           (((some $name) (gslt:invalid "two functions would have the same name" $name))
            ($_ (MeTTa $count (gslt:append (petta:guards $env $judgments) (gslt:append (petta:texts $env $joined) $entries))))))))
      ($bad $bad))))
(= (petta:equation-judgments LNil) LNil)
(= (petta:equation-judgments (LCons (Equation $judgment $inputs $steps $answer $name) $rest))
   (LCons $judgment (petta:equation-judgments $rest)))
; A judgment without inferences has no answers. PeTTa would take the call itself
; for one.
(= (petta:answerless $env LNil) LNil)
(= (petta:answerless $env (LCons $judgment $rest))
   (LCons (Joined $judgment (petta:operands $env $judgment) (Each LNil)) (petta:answerless $env $rest)))
(= (petta:operands (Env $prefix $ports $deep $dialect $types $laws) $judgment)
   (let (some (Ports $inputs $outputs)) (petta:ports $judgment $ports)
     (petta:places (+ (gslt:length $inputs) (if (gslt:member $judgment $deep) 1 0)) 1)))

(= (petta:entries $env $sort LNil)
   (let (token $function) (petta:defined $env $sort)
     (LCons (gslt:format "(= ({} $depth (binding:name $level $sort)) $sort)" $function) LNil)))
(= (petta:entries $env $sort (LCons $judgment $rest))
   (let* (((Env $prefix $ports $deep $dialect $types $laws) $env)
          ((token $function) (petta:function $env $judgment)) ((token $formed) (petta:function $env $sort))
          ((token $entry) (petta:public $env $judgment)) ($normal (petta:normal-form $prefix)))
     (LCons (if (petta:lawless? $laws)
                (gslt:format "(= ({} $proof) (if (binding:plain $proof) (let \"Proof\" ({} 0 $proof) ({} 0 $proof)) (empty)))" $entry $formed $function)
                (if (== (petta:dropping $laws) LNil)
                    (gslt:format "(= ({} $given) (if (binding:plain $given) (let $proof ({} $given) (let \"Proof\" ({} 0 $proof) ({} 0 $proof))) (empty)))"
                      $entry $normal $formed $function)
                    (gslt:format "(= ({} $given) (if (binding:plain $given) (let \"Proof\" ({} 0 $given) (let $proof ({} $given) ({} 0 $proof))) (empty)))"
                      $entry $formed $normal $function)))
            (petta:entries $env $sort $rest))))
