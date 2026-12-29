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

(= (gslt:bad-in $t)
   (case $t
     (((gslt:bad $why $what) (some (gslt:bad $why $what)))
      ($other
        (if (== (get-metatype $t) Expression)
            (gslt:bad-in-items $t)
            none)))))
; Report every issue in source order. Keep a single diagnosis as written.
(= (gslt:all-bad $wrong)
   (case $wrong (((LCons $one LNil) $one) ($more (gslt:bad "several clauses are invalid" (gslt:reasons $more))))))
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
