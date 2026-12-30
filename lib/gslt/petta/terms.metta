; The terms of a goal as an equation writes them.
;
; A goal names the variables under a binder. An equation holds a scope
; (binding:scope BODY) instead, with (idx N) for the variable that N scopes
; separate from its binder. A formal applied to bound variables, (@apply S x),
; stands for a scope, and binding:at gives its body with a term in the place
; of the variable. So each formal has a value without loose variables, and
; two terms that differ only in bound names are equal.
;
; BOUND holds the names of the binders around a term, nearest first. FRESH
; holds the names that a premise has opened. KNOWN holds the formals that
; have a value already.

(= (petta:form1 $head $a) (form (LCons (token $head) (LCons $a LNil))))
(= (petta:form2 $head $a $b) (form (LCons (token $head) (LCons $a (LCons $b LNil)))))
(= (petta:form3 $head $a $b $c) (form (LCons (token $head) (LCons $a (LCons $b (LCons $c LNil))))))
(= (petta:number $n) (token (gslt:format "{}" $n)))
(= (petta:formal? $text) (if (str:starts-with $text "$") (not (== $text "$")) False))

; (x. BODY) is a binder, (Binder x BODY). A quoted constructor ends with its quote.
(= (petta:binder $form)
   (case $form
     (((form (LCons (token $head) (LCons $body LNil)))
       (if (str:ends-with $head ".")
           (Binder (str:char-slice $head 0 (- (str:char-length $head) 1)) $body) none))
      ($_ none))))

; ---- values ----

(= (petta:value $bound $term)
   (case (petta:binder $term)
     (((Binder $name $body)
       (case (petta:whole-scope $name $body)
         (((some $formal) (petta:value $bound $formal))
          (none (petta:form1 "binding:scope" (petta:value (LCons $name $bound) $body))))))
      ($_ (case $term
            (((token $text)
              (case (gslt:index-of $text $bound 0)
                (((some $i) (petta:form1 "idx" (petta:number $i)))
                 (none (token $text)))))
             ((form (LCons (token "@apply") (LCons $formal $arguments)))
              (petta:applied (petta:value $bound $formal) (petta:values $bound $arguments)))
             ((form (LCons (token "@bag") (LCons $label (LCons (form $members) (LCons (token $rest) $_1)))))
              (petta:form2 "@built" $label (petta:bag-value $bound $members $rest)))
             ((form $fields) (form (petta:values $bound $fields)))))))))
(= (petta:values $bound LNil) LNil)
(= (petta:values $bound (LCons $term $terms))
   (LCons (petta:value $bound $term) (petta:values $bound $terms)))
(= (petta:applied $scope LNil) $scope)
(= (petta:applied $scope (LCons $argument $arguments))
   (petta:applied (petta:form2 "binding:at" $scope $argument) $arguments))

; (x. (@apply S x)) is S itself.
(= (petta:whole-scope $name $body)
   (case $body
     (((form (LCons (token "@apply") (LCons (token $formal) $arguments)))
       (case (petta:split-last $arguments)
         (((Last $front (token $last))
           (if (and (== $last $name) (not (petta:mentions-any (LCons $name LNil) $front)))
               (some (if (== $front LNil) (token $formal)
                         (form (LCons (token "@apply") (LCons (token $formal) $front)))))
               none))
          ($_ none))))
      ($_ none))))
(= (petta:split-last LNil) none)
(= (petta:split-last (LCons $x $xs))
   (case (petta:split-last $xs)
     (((Last $front $last) (Last (LCons $x $front) $last))
      ($_ (Last LNil $x)))))
(= (petta:mentions-any $names LNil) False)
(= (petta:mentions-any $names (LCons $term $terms))
   (or (petta:mentions $names $term) (petta:mentions-any $names $terms)))
(= (petta:mentions $names (token $text)) (gslt:member $text $names))
(= (petta:mentions $names (form $fields)) (petta:mentions-any $names $fields))

; The formals of a term, in the order in which they stand there.
(= (petta:formals (token $text)) (if (petta:formal? $text) (LCons $text LNil) LNil))
(= (petta:formals (form $fields)) (gslt:collect-fields petta:formals $fields))

; ---- patterns ----
;
; A pattern gives (Pattern TERM STEPS KNOWN). TERM is matched. The STEPS
; follow the match: (Let PATTERN VALUE) and (Must CONDITION). Afterwards the
; formals in KNOWN have values.

(= (petta:pattern $bound $fresh $known $term)
   (case (petta:binder $term)
     (((Binder $name $body)
       (case (petta:whole-scope $name $body)
         (((some $formal)
           (if (== $bound LNil) (petta:pattern $bound $fresh $known $formal)
               (petta:under $name $body $bound $fresh $known)))
          (none (petta:under $name $body $bound $fresh $known)))))
      ($_ (case $term
            (((token $text)
              (if (petta:formal? $text) (petta:leaf $text LNil $bound $fresh $known)
                  (Pattern (petta:value $bound (token $text)) LNil $known)))
             ((form (LCons (token "@apply") (LCons (token $formal) $arguments)))
              (petta:leaf $formal $arguments $bound $fresh $known))
             ((form (LCons (token "@bag") (LCons (token $label) (LCons (form $members) (LCons (token $rest) (LCons (token $how) LNil))))))
              (petta:bag-pattern $label $members $rest $how $bound $fresh $known))
             ((form $fields)
              (case (petta:patterns $bound $fresh $known $fields)
                (((Patterns $terms $steps $now) (Pattern (form $terms) $steps $now))
                 ($bad $bad))))))))))
(= (petta:under $name $body $bound $fresh $known)
   (case (petta:pattern (LCons $name $bound) $fresh $known $body)
     (((Pattern $term $steps $now) (Pattern (petta:form1 "binding:scope" $term) $steps $now))
      ($bad $bad))))
(= (petta:patterns $bound $fresh $known LNil) (Patterns LNil LNil $known))
(= (petta:patterns $bound $fresh $known (LCons $term $terms))
   (case (petta:pattern $bound $fresh $known $term)
     (((Pattern $here $first $now)
       (case (petta:patterns $bound $fresh $now $terms)
         (((Patterns $rest $more $last) (Patterns (LCons $here $rest) (gslt:append $first $more) $last))
          ($bad $bad))))
      ($bad2 $bad2))))

; A formal applied to ARGUMENTS. What is matched can contain the variables
; bound here and the names opened here, but the value of the formal only
; those among the arguments. A formal with a value is compared.
(= (petta:leaf $formal $arguments $bound $fresh $known)
   (if (gslt:member $formal $known)
       (if (== $arguments LNil) (Pattern (token $formal) LNil $known)
           (let $seen (petta:spare $formal $known)
             (Pattern (token $seen)
               (LCons (Must (petta:form2 "==" (token $seen)
                              (petta:value $bound (form (LCons (token "@apply") (LCons (token $formal) $arguments))))))
                      LNil)
               (LCons $seen $known))))
       (case (petta:split-arguments $arguments $bound $fresh)
         (((Split $opened $inner)
           (let* (($away (gslt:filter-out $fresh $opened))
                  ($raw (if (and (== $opened LNil) (== $inner none)) $formal (petta:spare $formal $known)))
                  ($checks (gslt:append (petta:absent-names $away (token $raw))
                             (if (or (== $bound LNil) (not (== $inner none))) LNil
                                 (LCons (Must (petta:form1 "binding:closed" (token $raw))) LNil))))
                  ($steps (if (== $raw $formal) LNil
                              (LCons (Let (token $formal)
                                          (petta:closing $opened (petta:scopes $inner (token $raw)))) LNil))))
             (Pattern (token $raw) (gslt:append $checks $steps)
               (LCons $formal (if (== $raw $formal) $known (LCons $raw $known))))))
          ($bad $bad)))))
(= (petta:absent-names LNil $term) LNil)
(= (petta:absent-names (LCons $name $names) $term)
   (LCons (Must (petta:form2 "binding:without" (token $name) $term)) (petta:absent-names $names $term)))
(= (petta:closing LNil $term) $term)
(= (petta:closing (LCons $name $names) $term)
   (petta:form2 "binding:close" (token $name) (petta:closing $names $term)))
(= (petta:scopes none $term) $term)
(= (petta:scopes (some $count) $term)
   (if (== $count 0) $term (petta:form1 "binding:scope" (petta:scopes (some (- $count 1)) $term))))

; The arguments are names opened by premises, each once, and then either all
; the variables bound around the formal, outermost first, or none of them.
(= (petta:split-arguments $arguments $bound $fresh)
   (let $names (petta:argument-names $arguments)
     (let* (($opened (petta:only $names $fresh)) ($inner (gslt:filter-out $names $opened)))
       (if (and (== (gslt:dedup $names) $names) (== $names (gslt:append $opened $inner)))
           (if (== $inner LNil) (Split $opened none)
               (if (== $inner (gslt:reverse $bound)) (Split $opened (some (gslt:length $bound)))
                   (gslt:bad "a variable is applied to other terms than the binders around it" $arguments)))
           (gslt:bad "a variable is applied to other terms than the binders around it" $arguments)))))
(= (petta:argument-names LNil) LNil)
(= (petta:argument-names (LCons $argument $arguments))
   (LCons (case $argument (((token $text) $text) ($other $other))) (petta:argument-names $arguments)))
(= (petta:only LNil $wanted) LNil)
(= (petta:only (LCons $x $xs) $wanted)
   (if (gslt:member $x $wanted) (LCons $x (petta:only $xs $wanted)) (petta:only $xs $wanted)))

; A name beside FORMAL that nothing has yet.
(= (petta:spare $formal $known) (petta:spare-at $formal $known 1))
(= (petta:spare-at $formal $known $n)
   (let $name (gslt:format "{}.{}" $formal $n)
     (if (gslt:member $name $known) (petta:spare-at $formal $known (+ $n 1)) $name)))
