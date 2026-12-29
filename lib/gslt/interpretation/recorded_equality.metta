; The equality of a page as a judgment with inferences of its own.
;
; The equations of a page connect two terms in any number of steps, in both
; directions and below binders. A checker of a premise [A] l == r has to
; search for these steps. Here equality is one more judgment, ==, and a
; proof of it states the steps:
;
;   ==:by:E    the sides of the equation E are equal, given its premises
;   ==:refl  ==:symm  ==:trans
;   ==:in:F    equal arguments of the operation F give equal results
;   ==:apply   equal arguments of a function give equal values. The function
;              can be a term with one place left open.
;
; Afterwards the page has no equations, and its claims ask for the judgment.
; A page with neither equations nor claims stays as it is.

; ---- claims ----

; The value of a function at the variable of one more binder.
(= (gslt:value-below-binder $function)
   (case $function
     (((lambda $hint $body) $body)
      ((apply invoke $fields)
       (apply invoke (gslt:append (gslt:edit-patterns (ShiftIndices 1) 0 $fields) (LCons (bvar 0) LNil))))
      ($other (apply invoke (LCons (gslt:lift-pattern 0 1 $other) (LCons (bvar 0) LNil)))))))

; A field that binds takes an abstraction.
(= (gslt:abstracted $type $term)
   (case $type
     (((tarrow $domain $result)
       (lambda (some "x") (gslt:abstracted $result (gslt:value-below-binder $term))))
      ($other $term))))

; Two functions are equal when their values at a new variable are.
(= (gslt:equal-at $type $l $r)
   (case $type
     (((tarrow (tmulti $domain) $result) (gslt:bad "no inference compares functions of any number of variables" $type))
      ((tarrow $domain $result)
       (opening "x" $domain
         (LCons (gslt:equal-at $result (gslt:value-below-binder $l) (gslt:value-below-binder $r)) LNil)))
      ((tcoll $kind $element) (gslt:bad "no inference compares collections" $type))
      ((tpi $name $domain $result) (gslt:bad "no inference compares functions with a dependent result" $type))
      ($plain (judgment "==" (LCons $l (LCons $r LNil)))))))

(= (gslt:prove-claims LNil) LNil)
(= (gslt:prove-claims (LCons $premise $rest))
   (LCons (gslt:prove-claim $premise) (gslt:prove-claims $rest)))
(= (gslt:prove-claim $premise)
   (case $premise
     (((proving "=" $a $b $l $r) (gslt:equal-at $a $l $r))
      ((judgment $head $arguments) (judgment $head $arguments))
      ((query (absence $judgment) $inputs) (absent (judgment $judgment $inputs)))
      ((query (condition:comparison $sign $sort) (LCons $l2 (LCons $r2 LNil))) (gslt:prove-claim (proving $sign $sort $sort $l2 $r2)))
      ((query $head $arguments) (judgment $head $arguments))
      ((absent $call) $premise)
      ((opening $hint $type $body) (opening $hint $type (gslt:prove-claims $body)))
      ((assuming $fact $body) (assuming $fact (gslt:prove-claims $body)))
      ($other (gslt:bad "a premise that is read up to the equations" $other)))))

(= (gslt:has-claim LNil) False)
(= (gslt:has-claim (LCons $premise $rest))
   (case $premise
     (((proving "=" $a $b $l $r) True)
      ((opening $hint $type $body) (gslt:has-claim (gslt:append $body $rest)))
      ((assuming $fact $body) (gslt:has-claim (gslt:append $body $rest)))
      ($other (gslt:has-claim $rest)))))
(= (gslt:compares-terms LNil) False)
(= (gslt:compares-terms (LCons (item $origin $label $body) $rest))
   (case $body
     (((dequation $equation) True)
      ((dinference $name $context $premises $conclusion)
       (if (gslt:has-claim $premises) True (gslt:compares-terms $rest)))
      ($other (gslt:compares-terms $rest)))))

; ---- the inferences of equality ----

(= (gslt:equality-inference $instance $name $sorts $context $premises $l $r)
   (gslt:new-item $instance inference $name
     (dinference $name (if (== $sorts LNil) $context (scheme $sorts $context)) $premises
       (judgment "==" (LCons $l (LCons $r LNil))))))

(= (gslt:equality-laws)
   (let* (($s (tbase "S")) ($a (fvar "a")) ($b (fvar "b")) ($c (fvar "c"))
          ($sorts (LCons "S" LNil))
          ($pair (LCons ("a" $s) (LCons ("b" $s) LNil)))
          ($given (LCons (gslt:equal-at $s $a $b) LNil)))
     (LCons (gslt:equality-inference equality "==:refl" $sorts (LCons ("a" $s) LNil) LNil $a $a)
       (LCons (gslt:equality-inference equality "==:symm" $sorts $pair $given $b $a)
         (LCons (gslt:equality-inference equality "==:trans" $sorts (gslt:append $pair (LCons ("c" $s) LNil))
                  (gslt:append $given (LCons (gslt:equal-at $s $b $c) LNil)) $a $c)
           (LCons (gslt:equality-inference equality "==:apply" (LCons "S" (LCons "T" LNil))
                    (LCons ("f" (tarrow $s (tbase "T"))) $pair) $given
                    (apply invoke (LCons (fvar "f") (LCons $a LNil)))
                    (apply invoke (LCons (fvar "f") (LCons $b LNil))))
             LNil))))))

; The unknown ln is the n-th argument on the left, rn the one on the right.
(= (gslt:paired-arguments $n LNil) (Paired LNil LNil LNil LNil))
(= (gslt:paired-arguments $n (LCons $type $types))
   (let* (((Paired $context $premises $left $right) (gslt:paired-arguments (+ $n 1) $types))
          ($l (format-args "l{}" ($n)))
          ($r (format-args "r{}" ($n))))
     (Paired (LCons ($l $type) (LCons ($r $type) $context))
             (LCons (gslt:equal-at $type (fvar $l) (fvar $r)) $premises)
             (LCons (gslt:abstracted $type (fvar $l)) $left)
             (LCons (gslt:abstracted $type (fvar $r)) $right))))
(= (gslt:sorts-as-types LNil) LNil)
(= (gslt:sorts-as-types (LCons $sort $sorts)) (LCons (tbase $sort) (gslt:sorts-as-types $sorts)))
(= (gslt:congruence $instance $operation $sorts $types)
   (let* (((Paired $context $premises $left $right) (gslt:paired-arguments 1 $types))
          ($head (if (== $sorts LNil) $operation (instantiated $operation (gslt:sorts-as-types $sorts)))))
     (gslt:equality-inference $instance (format-args "==:in:{}" ($operation)) $sorts $context $premises
       (apply $head $left) (apply $head $right))))

; ---- the page ----

(= (gslt:prove-equations LNil) LNil)
(= (gslt:prove-equations (LCons (item (origin $instance $kind $known) $label $body) $rest))
   (let* (($others (gslt:prove-equations $rest))
          ($same (item (origin $instance $kind $known) $label $body)))
     (case $body
       (((dequation (equation $name $context $premises $l $r $_))
         (LCons (gslt:equality-inference $instance (format-args "==:by:{}" ($name)) (scheme:binders $body)
                  $context (gslt:prove-claims $premises) $l $r)
           $others))
        ((dinference $name $context $premises $conclusion)
         (LCons (item (origin $instance $kind $known) $label
                  (dinference $name $context (gslt:prove-claims $premises) $conclusion))
           $others))
        ((dterm (grule $name $sort LNil $_2 $_3)) (LCons $same $others))
        ((dterm (grule $name $sort $parameters $_4 $_5))
         (LCons $same
           (LCons (gslt:congruence $instance $name (scheme:binders $body) (gslt:argument-types $parameters)) $others)))
        ((drewrite $_6) (LCons (gslt:bad "a rewrite is read up to the equations" $label) $others))
        ((dformation $_7 $_8) (LCons (gslt:bad "a formation judgment restricts the equations" $label) $others))
        ($other (LCons $same $others))))))

(= (gslt:with-recorded-equality $value) (gslt:record-equality (gslt:qualify-rule-names $value)))
(= (gslt:record-equality (gvalue $items $exports $origins $collections $bare))
   (if (not (gslt:compares-terms $items)) (Ok (gvalue $items $exports $origins $collections $bare))
       (if (not (== $collections LNil)) (gslt:bad "a collection stands for a binary operation" $collections)
           (let $proved (gslt:prove-equations $items)
             (case (gslt:bad-in $proved)
               (((some $bad) $bad)
                (none
                 (let* (($sort (tbase "S"))
                        ($ports (scheme (LCons "S" LNil) (LCons $sort (LCons $sort LNil))))
                        ($equality (gslt:new-item equality judgment "==" (djudgment "==" $ports 2 ordinary))))
                   (Ok (gvalue (LCons $equality (gslt:append $proved (gslt:equality-laws)))
                         $exports $origins $collections $bare))))))))))

(= (gslt:compile-with-recorded-equality $path $theory $library)
   (gslt:compile-checker gslt:with-recorded-equality $path $theory $library))
