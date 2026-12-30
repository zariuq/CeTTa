; A malformed declaration names both the violated condition and the
; offending source data. A term with no applicable equation stays a term.
(= (gslt:diagnostic $answer)
   (case $answer (((gslt:bad $why $what) (gslt:invalid $why $what)) ($other $other))))

; Construct the original application as data in either host. This case is
; reserved for a well-formed input belonging to another interpretation.
; Only the result is evaluated. A leading symbol such as first in
; the argument tuple may itself name a host operation.
(: gslt:reply-or-hold (-> %Undefined% Atom Atom %Undefined%))
(= (gslt:reply-or-hold $result $head $arguments)
   (case $result
     (((gslt:no-reading $_) (cons-atom $head $arguments))
      ($other $other))))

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
; Report every issue in source order. Keep a single diagnosis as written.
(= (gslt:all-bad $wrong)
   (case $wrong (((LCons $one LNil) $one) ($more (gslt:bad "several clauses are invalid" (gslt:reasons $more))))))
(= (gslt:reasons LNil) LNil)
(= (gslt:reasons (LCons $bad $rest))
   (let $more (gslt:reasons $rest) (LCons (case $bad (((gslt:bad $why $what) ($why $what)) ($other $other))) $more)))
