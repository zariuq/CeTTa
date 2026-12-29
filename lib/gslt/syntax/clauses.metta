; ---- the head of a clause ----
;   Comm: L ~> R;    Trans: if s = t, t = u then s = u;    Read, Write: n ~> pred n;    Same[A](x:A): x = x;
; Equations, rewrites and inferences begin in the same way: with a name or several, one clause for each of them, with the
; sort parameters and the declarations that the clause needs. (clause:head NAME PARAMETERS CONTEXT), PARAMETERS the word
; telescope if the sorts of the declarations depend on each other: then CONTEXT is as it was read
(= (clause:heads $list) (clause:each-head (gslt:items $list)))
(= (clause:each-head LNil) LNil)
(= (clause:each-head (LCons $head $heads)) (let $rest (clause:each-head $heads) (LCons (clause:head-of $head) $rest)))
(= (clause:head-of $head)
   (let $name (gslt:token (gslt:child $head 0))
     (case (gslt:label $head)
       (("CSorts" (clause:head $name (gslt:sort-parameters $head) LNil))
        ("CDeclares" (clause:head $name LNil (gslt:bindings (gslt:items (gslt:child $head 1)))))
        ("CBoth" (clause:head $name (gslt:sort-parameters $head) (gslt:bindings (gslt:items (gslt:child $head 2)))))
        ("CTelescope" (clause:head $name telescope (gslt:items (gslt:child $head 1))))
        ("CQuotedDeclares" (clause:head $name LNil (gslt:bindings (gslt:items (gslt:child $head 1)))))
        ($plain (clause:head $name LNil LNil))))))

; An equation or rewrite for each head, KIND equation or rewrite. What a name is declared with here is its sort: a name of a
; sort that is no function mentions no binder around it. A last condition (as-declared) keeps this until the terms
; are read (clause:settled).
(= (clause:rewritings $kind $heads $premises $left $right)
   (case $heads
     ((LNil LNil)
      ((LCons (clause:head $name3 telescope $context3) $more3)
       (LCons (telescoped $kind $name3 $context3 $premises $left $right)
              (clause:rewritings $kind $more3 $premises $left $right)))
      ((LCons (clause:head $name $vars $context) $more)
       (LCons ($kind $name $context (if (clause:declares-plain $context) (gslt:append $premises (LCons as-declared LNil)) $premises) $left $right
                (if (== $vars LNil) none (parameters $vars)))
              (clause:rewritings $kind $more $premises $left $right))))))
(= (clause:declares-plain LNil) False)
(= (clause:declares-plain (LCons ($x $type) $context)) (if (clause:is-function $type) (clause:declares-plain $context) True))
(= (clause:is-function $type) (case $type (((tarrow $a $b) True) ((tpi $x $c $d) True) ($plain False))))

; A clause can supply its own text as a name. An explicit name can also
; contain characters which terminate a Transform word.
(= (gslt:contains-delimiter $name $separator)
   (let $parts (str:split $separator $name) (> (size-atom $parts) 1)))
(= (gslt:inference-text? $name)
   (if (== (gslt:tuple-list (str:split-whitespace $name)) (LCons $name LNil))
       (gslt:contains-delimiter $name "(") True))
(= (gslt:inference-word $name)
   (if (or (gslt:inference-text? $name)
           (or (gslt:contains-delimiter $name ")")
               (or (gslt:contains-delimiter $name "\"") (gslt:contains-delimiter $name ";"))))
       (repr $name) $name))
