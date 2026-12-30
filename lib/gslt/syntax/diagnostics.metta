; ---- refusals: every construct the reading does not have, with its reason ----
; Inspect each child in order, never presenting a tuple suffix such
; as (= B) in (prove S A = B) to an evaluator as a fresh application.
(= (gslt:bad-in $t)
   (case (get-metatype $t)
     ((Expression
        (case $t
          (((gslt:bad $why $what) (some $t))
           ((LCons $item $tail)
             (case (gslt:bad-in $item)
               ((none (gslt:bad-in $tail)) ($problem $problem))))
           ($other (foldl-atom $t none $prior $child
                     (case $prior ((none (gslt:bad-in $child)) ($found $found))))))))
      ($atom none))))
; What is wrong at several places is one refusal. A single place is told as it is.
(= (gslt:all-bad $wrong)
   (case $wrong (((LCons $one LNil) $one) ($more (gslt:bad "several clauses are refused" (gslt:reasons $more))))))
(= (gslt:reasons LNil) LNil)
(= (gslt:reasons (LCons $bad $rest))
   (let $more (gslt:reasons $rest) (LCons (case $bad (((gslt:bad $why $what) ($why $what)) ($other $other))) $more)))
