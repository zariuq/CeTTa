; ---- refusals: every construct the reading does not have, with its reason ----
(= (gslt:bad-in $t)
   (case $t
     (((gslt:bad $why $what) (some (gslt:bad $why $what)))
      ($other
        (if (== (get-metatype $t) Expression)
            (gslt:bad-in-items $t)
            none)))))
; What is wrong at several places is one refusal. A single place is told as it is.
(= (gslt:all-bad $wrong)
   (case $wrong (((LCons $one LNil) $one) ($more (gslt:bad "several clauses are refused" (gslt:reasons $more))))))
(= (gslt:reasons LNil) LNil)
(= (gslt:reasons (LCons $bad $rest))
   (let $more (gslt:reasons $rest) (LCons (case $bad (((gslt:bad $why $what) ($why $what)) ($other $other))) $more)))
; The rest of (prove S A = B) is (= B), a wrong call of = in HE. The
; type Atom hands on the rest of a tuple without evaluating it.
(: gslt:bad-in-items (-> Atom %Undefined%))
(= (gslt:bad-in-items $t)
   (if (== (size-atom $t) 0)
       none
       (let ($h $rest) (decons-atom $t)
         (case (gslt:bad-in $h) (((some $b) (some $b)) (none (gslt:bad-in-items $rest)))))))
