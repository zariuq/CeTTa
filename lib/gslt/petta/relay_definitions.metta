; A definition as a program of Relay.
;
; The equations are those for PeTTa and HE, see equations.metta. This says what is
; written in another way there:
;
; | PeTTa | Relay |
; | --- | --- |
; | (collapse X) | (definition:all (work:live X)): the answers can have variables, and what is asked can change something |
; | (once X) | (work:once X) |
; | (if (== (collapse X) ()) A B), for a judgment that does not hold | (case (work:once X) ((Empty A) ($_ B))): the first answer decides |
; | (== (collapse X) ()) as a value | (case (work:once X) ((Empty True) ($_ False))) |
; | a case with an arm for any value and none for Empty | this arm would take the word Empty if there is no answer, so (Empty (empty)) comes before it |
; | an arm for Empty beside others | it would take an answer that is a variable without a value, so an answer V comes as (definition:answer V) |
; | a variable that has a value is compared in a pattern | let and case would make a new one, so unify compares it |
; | a call that no equation fits has no answer | it stays as it is, so each function has a last equation without an answer |
; | (idx N) for a bound variable | (binding:index N): Relay has idx for the variables of its own scopes |
;
; An equation can give a variable of its call a value there, as in PeTTa, so a judgment
; can ask with a variable that has no value yet.

(= (relay:defined-equation $equation)
   (let (form (LCons $equals (LCons $head (LCons $body LNil)))) $equation
     (petta:form2 "=" (relay:indexed $head) (relay:defined (gslt:dedup (petta:formals $head)) $body))))
; KNOWN are the variables that have a value where FORM stands.
(= (relay:defined $known $form)
   (case $form
     (((form (LCons (token "if") (LCons (form (LCons (token "==") (LCons (form (LCons (token "collapse") (LCons $asked0 LNil))) (LCons (form LNil) LNil)))) (LCons $none (LCons $some LNil)))))
       (relay:case-of (petta:form1 "work:once" (relay:defined $known $asked0)) (relay:defined $known $none) (LCons (form (LCons (token "$_") (LCons (relay:defined $known $some) LNil))) LNil)))
      ((form (LCons (token "==") (LCons (form (LCons (token "collapse") (LCons $asked1 LNil))) (LCons (form LNil) LNil))))
       (relay:case-of (petta:form1 "work:once" (relay:defined $known $asked1)) (token "True") (LCons (form (LCons (token "$_") (LCons (token "False") LNil))) LNil)))
      ((form (LCons (token "collapse") (LCons $all LNil))) (petta:form1 "definition:all" (petta:form1 "work:live" (relay:defined $known $all))))
      ((form (LCons (token "once") (LCons $one LNil))) (petta:form1 "work:once" (relay:defined $known $one)))
      ((form (LCons (token "let") (LCons $pattern (LCons $value (LCons $rest LNil)))))
       (let* (($now (relay:defined $known $value)) ($then (relay:defined (gslt:append (petta:formals $pattern) $known) $rest)))
         (if (relay:any-known? $known $pattern)
             (let $seen (relay:new-name $form) (petta:form3 "let" $seen $now (relay:unified $pattern $seen $then (petta:nothing))))
             (petta:form3 "let" (relay:indexed $pattern) $now $then))))
      ((form (LCons (token "case") (LCons $value1 (LCons (form $arms) LNil))))
       (let $asked (relay:defined $known $value1)
         (if (relay:any-arm-known? $known $arms)
             (let $seen1 (relay:new-name $form)
               (relay:case-of $asked (relay:for-none $known $arms) (LCons (form (LCons $seen1 (LCons (relay:in-turn $known $seen1 $arms) LNil))) LNil)))
             (if (if (petta:for-no-answer $arms) True (petta:for-any-value $arms)) (relay:case-of $asked (relay:for-none $known $arms) (relay:each-arm $known (relay:for-answers $arms)))
                 (petta:form2 "case" $asked (form (relay:each-arm $known $arms)))))))
      ((form $fields) (form (relay:each-defined $known $fields)))
      ((token "idx") (token "binding:index"))
      ($token $token))))
(= (relay:each-defined $known LNil) LNil)
(= (relay:each-defined $known (LCons $form $forms)) (LCons (relay:defined $known $form) (relay:each-defined $known $forms)))
(= (relay:indexed $form)
   (case $form (((token "idx") (token "binding:index")) ((form $fields) (form (relay:each-indexed $fields))) ($token $token))))
(= (relay:each-indexed LNil) LNil)
(= (relay:each-indexed (LCons $form $forms)) (LCons (relay:indexed $form) (relay:each-indexed $forms)))
(= (relay:any-known? $known $pattern) (relay:one-of? $known (petta:formals $pattern)))
(= (relay:one-of? $known LNil) False)
(= (relay:one-of? $known (LCons $name $names)) (if (gslt:member $name $known) True (relay:one-of? $known $names)))
(= (relay:any-arm-known? $known LNil) False)
(= (relay:any-arm-known? $known (LCons (form (LCons $pattern $_)) $arms)) (if (relay:any-known? $known $pattern) True (relay:any-arm-known? $known $arms)))
(= (relay:each-arm $known LNil) LNil)
(= (relay:each-arm $known (LCons (form (LCons $pattern (LCons $body LNil))) $arms))
   (LCons (form (LCons (relay:indexed $pattern) (LCons (relay:defined (gslt:append (petta:formals $pattern) $known) $body) LNil))) (relay:each-arm $known $arms)))
; What stands after the arm Empty, which is the first one, and the arms after it.
(= (relay:for-none $known $arms)
   (if (petta:for-no-answer $arms) (let (LCons (form (LCons $_ (LCons $body LNil))) $_1) $arms (relay:defined $known $body)) (petta:nothing)))
(= (relay:for-answers $arms) (if (petta:for-no-answer $arms) (let (LCons $_ $rest) $arms $rest) $arms))
; The case of ASKED with NONE for no answer and ARMS for an answer.
(= (relay:case-of $asked $none $arms)
   (let $first (form (LCons (token "Empty") (LCons $none LNil)))
     (if (or (relay:never-open? $asked) (relay:only-true? $arms)) (petta:form2 "case" $asked (form (LCons $first $arms)))
         (let $answer (token (petta:unused "$_answer" (petta:formals $asked) 1))
           (petta:form2 "case" (petta:form3 "let" $answer $asked (petta:form1 "definition:answer" $answer)) (form (LCons $first (relay:each-for-answer $arms))))))))
(= (relay:each-for-answer LNil) LNil)
(= (relay:each-for-answer (LCons (form (LCons $pattern $body)) $arms)) (LCons (form (LCons (petta:form1 "definition:answer" $pattern) $body)) (relay:each-for-answer $arms)))
; Whether FORM shows that its answer is no variable without a value.
(= (relay:never-open? $form)
   (case $form
     (((token $text) (not (petta:formal? $text)))
      ((form (LCons (token "let") (LCons $_ (LCons $_1 (LCons $rest LNil))))) (relay:never-open? $rest))
      ((form (LCons (token "work:once") (LCons $one LNil))) (relay:never-open? $one))
      ((form (LCons (token $head) $_2)) (str:starts-with $head "\""))
      ($_3 False))))
(= (relay:only-true? LNil) True)
(= (relay:only-true? (LCons (form (LCons $pattern $_)) $arms)) (if (== $pattern (token "True")) (relay:only-true? $arms) False))
; The arms for a value that has the name SEEN, one after the other.
(= (relay:in-turn $known $seen LNil) (petta:nothing))
(= (relay:in-turn $known $seen (LCons (form (LCons $pattern (LCons $body LNil))) $arms))
   (if (== $pattern (token "Empty")) (relay:in-turn $known $seen $arms)
       (relay:unified $pattern $seen (relay:defined (gslt:append (petta:formals $pattern) $known) $body) (relay:in-turn $known $seen $arms))))
; unify compares what has a value, and gives a value to what has none, on both sides.
(= (relay:unified $pattern $seen $then $else) (form (LCons (token "unify") (LCons (relay:indexed $pattern) (LCons $seen (LCons $then (LCons $else LNil)))))))
(= (relay:new-name $form) (token (petta:unused "$_seen" (petta:formals $form) 1)))
; The last equation of a function with COUNT operands.
(= (relay:no-other $function $operands) (gslt:transform-text (petta:form2 "=" (form (LCons $function $operands)) (petta:nothing))))

; ---- what comes with it ----
; All answers are asked for, so their order is free: depth first keeps one alternative
; at a time, and a first answer inside of the work does not start all the others. Work
; that has given everything ends there, so it keeps no memory until the question ends.
; (NAME EQUATIONS) for the functions of binding.metta and collection.metta that a
; definition calls, and those that they call.
(= (relay:definition-support)
   (LCons ("definition:all" "(= (definition:all $work) (let $_ (work:schedule $work dfs) (definition:all-of $work)))")
   (LCons ("definition:all-of" "(= (definition:all-of $work) (let (Page $xs $how) (take $work 1000000) (case $how ((complete (let $_ (work:cancel $work) $xs)) ((fault $e) (definition:raised $e)) (waiting (definition:waits $never)) ($_ (let $more (definition:all-of $work) (union-atom $xs $more)))))))")
   ; An error of the program's own: it ends the work that asks for it, and the one who asked
   ; gets (fault E). Relay refuses to add an atom to what is no space, and E has X in it.
   (LCons ("definition:raised" "(= (definition:raised $x) (add-atom $x ()))")
   (LCons ("definition:waits" "(= (definition:waits $never) (let $_ (+ $never 0) ()))")
   (LCons ("definition:composed?" "(= (definition:composed? $x) (if (== (get-metatype $x) Expression) (if (== $x ()) False True) False))")
   ; Atoms with variables have no order, and they stay in the one they came in.
   (LCons ("definition:sorted" "(= (definition:sorted $xs) (if (== (copy_term $xs) $xs) (sequence:sort $xs) $xs))")
   (LCons ("binding:same" "(= (binding:same $a $b) (== $a $b))")
   (LCons ("binding:key" "(= (binding:key $x) $x)")
   (LCons ("binding:at" "(= (binding:at $scope $term) (let (binding:scope $body) $scope (binding:put 0 $term $body)))")
   ; A term can have variables of the run in it. A pattern would give them a value, so the
   ; head is compared, and the elements of a term are looked at one by one.
   (LCons ("binding:put" "(= (binding:put $n $term $x)
   (if (definition:composed? $x)
     (let ($head $rest) (decons-atom $x)
       (if (== $head binding:index) (let ($i) $rest (if (== $i $n) (binding:shifted $n 0 $term) (if (< $n $i) (binding:index (- $i 1)) $x)))
         (if (== $head binding:scope) (let ($b) $rest (let $c (binding:put (+ $n 1) $term $b) (binding:scope $c))) (binding:put-each $n $term $x)))) $x))")
   (LCons ("binding:put-each" "(= (binding:put-each $n $term $xs)
   (if (== $xs ()) () (let ($f $r) (decons-atom $xs) (let $a (binding:put $n $term $f) (let $m (binding:put-each $n $term $r) (cons-atom $a $m))))))")
   (LCons ("binding:deeper" "(= (binding:deeper $count $term) (binding:shifted $count 0 $term))")
   (LCons ("binding:shifted" "(= (binding:shifted $by $below $x)
   (if (definition:composed? $x)
     (let ($head $rest) (decons-atom $x)
       (if (== $head binding:index) (let ($i) $rest (if (< $i $below) $x (binding:index (+ $i $by))))
         (if (== $head binding:scope) (let ($b) $rest (let $c (binding:shifted $by (+ $below 1) $b) (binding:scope $c))) (binding:shifted-each $by $below $x)))) $x))")
   (LCons ("binding:shifted-each" "(= (binding:shifted-each $by $below $xs)
   (if (== $xs ()) () (let ($f $r) (decons-atom $xs) (let $a (binding:shifted $by $below $f) (let $m (binding:shifted-each $by $below $r) (cons-atom $a $m))))))")
   (LCons ("binding:close" "(= (binding:close $name $term) (let $body (binding:bound $name 0 $term) (binding:scope $body)))")
   ; NAME becomes the variable of the scope that is DEPTH scopes away.
   (LCons ("binding:bound" "(= (binding:bound $name $depth $x)
   (if (== $x $name) (binding:index $depth)
     (if (definition:composed? $x)
       (let ($head $rest) (decons-atom $x)
         (if (== $head binding:index) (let ($i) $rest (if (< $i $depth) $x (binding:index (+ $i 1))))
           (if (== $head binding:scope) (let ($b) $rest (let $c (binding:bound $name (+ $depth 1) $b) (binding:scope $c))) (binding:bound-each $name $depth $x)))) $x)))")
   (LCons ("binding:bound-each" "(= (binding:bound-each $name $depth $xs)
   (if (== $xs ()) () (let ($f $r) (decons-atom $xs) (let $a (binding:bound $name $depth $f) (let $m (binding:bound-each $name $depth $r) (cons-atom $a $m))))))")
   (LCons ("binding:without" "(= (binding:without $name $term) (== (binding:bound $name 0 $term) (binding:shifted 1 0 $term)))")
   (LCons ("binding:closed" "(= (binding:closed $term) (binding:closed-below 0 $term))")
   (LCons ("binding:closed-below" "(= (binding:closed-below $depth $x)
   (if (definition:composed? $x)
     (let ($head $rest) (decons-atom $x)
       (if (== $head binding:index) (let ($i) $rest (< $i $depth))
         (if (== $head binding:scope) (let ($b) $rest (binding:closed-below (+ $depth 1) $b)) (binding:closed-each $depth $x)))) True))")
   (LCons ("binding:closed-each" "(= (binding:closed-each $depth $xs)
   (if (== $xs ()) True (let ($f $r) (decons-atom $xs) (if (binding:closed-below $depth $f) (binding:closed-each $depth $r) False))))")
   (LCons ("binding:plain" "(= (binding:plain $term) (if (binding:closed $term) (if (binding:named $term) False True) False))")
   (LCons ("binding:named" "(= (binding:named $x) (if (definition:composed? $x) (let ($head $rest) (decons-atom $x) (if (== $head binding:name) True (binding:named-each $x))) False))")
   (LCons ("binding:named-each" "(= (binding:named-each $xs)
   (if (== $xs ()) False (let ($f $r) (decons-atom $xs) (if (binding:named $f) True (binding:named-each $r)))))")
   (LCons ("collection:bag" "(= (collection:bag $items) (let $sorted (definition:sorted $items) (cons-atom HashBag $sorted)))")
   (LCons ("collection:with" "(= (collection:with $element $bag) (let ($_ $items) (decons-atom $bag) (let $more (cons-atom $element $items) (collection:bag $more))))")
   (LCons ("collection:of" "(= (collection:of $head $bag) (let ($_ $items) (decons-atom $bag) (let $sorted (definition:sorted $items) (cons-atom $head $sorted))))")
   (LCons ("collection:items" "(= (collection:items $head $term) (if (definition:composed? $term) (let ($first $items) (decons-atom $term) (if (== $first $head) $items (empty))) (empty)))")
   (LCons ("collection:parts" "(= (collection:parts $head $unit $term) (if (== (some $term) $unit) () (case (collection:items $head $term) ((Empty (cons-atom $term ())) ($items $items)))))")
   (LCons ("collection:pick" "(= (collection:pick $items) (if (== $items ()) (empty) (let ($first $rest) (decons-atom $items) (superpose ((picked $first $rest) (collection:pick-later $first $rest))))))")
   (LCons ("collection:pick-later" "(= (collection:pick-later $first $rest) (let (picked $element $others) (collection:pick $rest) (let $stay (cons-atom $first $others) (picked $element $stay))))")
   (LCons ("collection:algebra" "(= (collection:algebra $head $unit $bag)
   (let ($_ $items) (decons-atom $bag)
     (let $flat (collection:flat $head $unit $items ())
       (if (== $flat ()) (case $unit (((some $term) $term) ($_1 (cons-atom $head ()))))
         (let ($first $rest) (decons-atom $flat) (if (== $rest ()) $first (let $sorted (definition:sorted $flat) (cons-atom $head $sorted))))))))")
   (LCons ("collection:flat" "(= (collection:flat $head $unit $items $done)
   (if (== $items ()) $done
     (let ($first $rest) (decons-atom $items)
       (if (== (some $first) $unit) (collection:flat $head $unit $rest $done)
         (case (collection:items $head $first)
           ((Empty (let $more (cons-atom $first $done) (collection:flat $head $unit $rest $more)))
            ($parts (let $now (collection:flat $head $unit $parts $done) (collection:flat $head $unit $rest $now)))))))))")
   (LCons ("collection:rebuild" "(= (collection:rebuild $build $term)
   (if (definition:composed? $term) (let ($head $fields) (decons-atom $term) (let $new (collection:rebuild-all $build $fields) ($build $head $new))) $term))")
   (LCons ("collection:rebuild-all" "(= (collection:rebuild-all $build $terms)
   (if (== $terms ()) () (let ($first $rest) (decons-atom $terms) (let $here (collection:rebuild $build $first) (let $more (collection:rebuild-all $build $rest) (cons-atom $here $more))))))")
     LNil))))))))))))))))))))))))))))))))))))
; The equations of ALL that the texts use, with what these use themselves.
(= (relay:support-from $all $texts $so-far)
   (let $now (relay:used $all (gslt:append $so-far $texts)) (if (== (gslt:length $now) (gslt:length $so-far)) $now (relay:support-from $all $texts $now))))
(= (relay:used LNil $texts) LNil)
(= (relay:used (LCons ($name $equation) $rest) $texts)
   (let $more (relay:used $rest $texts) (if (relay:any-says? (str:concat "(" $name) $texts) (LCons $equation $more) $more)))
(= (relay:any-says? $part LNil) False)
(= (relay:any-says? $part (LCons $text $texts)) (if (== (str:find-index $part $text) -1) (relay:any-says? $part $texts) True))
; (definition:all (work:live QUESTION)) is how a program asks for all answers, so it is
; there in any case.
(= (relay:with-support $texts) (gslt:append (relay:support-from (relay:definition-support) (LCons "(definition:all " $texts) LNil) $texts))
