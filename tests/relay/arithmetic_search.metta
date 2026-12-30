!(include "../../examples/relay/observations/score_program.metta")
!(bind! &numbers (plan:book &self ()))

; Keep the same search when the caller offers another visit. Apply
; the same budget policy to every question, including false equations.
(= (seek-law $lhs $rhs $laws $fuel $more)
   (let* (($claim (quote (theorem equation (k m n : Nat) (== $lhs $rhs) $laws)))
          ($job (auto &self &numbers $claim))
          ($first (take $job 1 $fuel))
          ($answer (case $first
             (((Page () paused)
                (if (== $more 0) Paused
                   (Resumed (read-law $lhs $rhs (take $job 1 $more)))))
              ($page (read-law $lhs $rhs $page)))))
          ($_ (work:cancel $job)))
     $answer))

; Recheck the proof against the question, ignoring the type attached
; to the answer, then change just the right side.
(= (read-law $lhs $rhs $page)
     (case $page
       (((Page ((Proved (Definition $_type $p))) $_end)
          ; Form the Pi binders after inserting the two open operands.
          (let* (($pi Pi)
                 ((Contextual 0 (Claims $a $b))
                  (scope:read (__cetta_abt_print (AbtSignatures) (quote (Claims
                     ($pi k Nat ($pi m Nat ($pi n Nat (Id Nat $lhs $rhs))))
                     ($pi k Nat ($pi m Nat ($pi n Nat (Id Nat $lhs (succ $rhs)))))))))))
             (Proof (car-atom (type:check $p $a)) (car-atom (type:check $p $b)))))
        ((Page () paused) Paused)
        ((Page () complete) Exhausted)
        ($other $other))))
