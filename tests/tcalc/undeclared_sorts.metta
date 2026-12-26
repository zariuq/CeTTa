; A rule or a declaration that uses a sort without a declaration is refused,
; whichever way the theory is compiled. An answer is never lost: every way has
; exactly one.
!(import! &self "../../lib/tcalc_gslt_proofs.metta")

(= (sorts:compile $way $theory)
   (let $page "tests/tcalc/undeclared_sorts.module"
     (case $way
       ((plain (gslt:compile-transform $page $theory LNil))
        (proofs (gslt:compile-with-proofs $page $theory LNil))
        (recorded (gslt:compile-with-recorded-equality $page $theory LNil))))))
(= (sorts:outcome $answer)
   (case $answer
     (((Compiled $rules $frames $text) compiled) ((gslt:refused $why $where) refused) ($other $other))))
(= (sorts:outcomes $way $theory)
   (gslt:tuple-list (collapse (let $answer (sorts:compile $way $theory) (sorts:outcome $answer)))))
(= (sorts:wrong $expected $theory LNil) LNil)
(= (sorts:wrong $expected $theory (LCons $way $ways))
   (let* (($found (sorts:outcomes $way $theory)) ($more (sorts:wrong $expected $theory $ways)))
     (if (== $found (LCons $expected LNil)) $more (LCons (unexpected $theory $way $found) $more))))
(= (sorts:all-wrong $expected $ways LNil) LNil)
(= (sorts:all-wrong $expected $ways (LCons $theory $theories))
   (gslt:append (sorts:wrong $expected $theory $ways) (sorts:all-wrong $expected $ways $theories)))
(= (sorts:ask $expected $ways $theories)
   (case (sorts:all-wrong $expected (gslt:tuple-list $ways) (gslt:tuple-list $theories))
     ((LNil (as-expected $expected $theories)) ($found $found))))

; Recorded equalities are for theories without steps.
!(println! (sorts:ask compiled (plain proofs recorded)
  ("Fresh" "Unknown" "Claim" "Field" "Port" "Law" "FreshMore" "UnknownMore" "ClaimMore" "FieldMore" "PortMore" "LawMore")))
!(println! (sorts:ask compiled (plain proofs) ("Step" "StepMore")))
!(println! (sorts:ask refused (plain proofs recorded)
  ("FreshNut" "FreshFin" "FreshArrow" "FreshNutMore" "FreshFinMore" "FreshArrowMore")))
!(println! (sorts:ask refused (plain proofs recorded)
  ("UnknownNut" "UnknownFin" "UnknownArrow" "UnknownNutMore" "UnknownFinMore" "UnknownArrowMore")))
!(println! (sorts:ask refused (plain proofs recorded) ("ClaimNut" "ClaimFin" "ClaimNutMore" "ClaimFinMore")))
!(println! (sorts:ask refused (plain)
  ("FieldNut" "FieldFin" "FieldArrow" "FieldNutMore" "FieldFinMore" "FieldArrowMore")))
!(println! (sorts:ask refused (plain) ("PortNut" "PortFin" "PortArrow" "PortNutMore" "PortFinMore" "PortArrowMore")))
!(println! (sorts:ask refused (plain) ("LawNut" "LawFin" "LawArrow" "LawNutMore" "LawFinMore" "LawArrowMore")))
!(println! (sorts:ask refused (plain) ("StepNut" "StepFin" "StepArrow" "StepNutMore" "StepFinMore" "StepArrowMore")))
; A sort of a family needs all its parameters.
!(println! (sorts:ask compiled (plain proofs recorded) ("ClaimTwo")))
!(println! (sorts:ask refused (plain proofs recorded) ("ClaimOne" "UnknownOne")))
; A constructor introduces its result sort.
!(println! (sorts:ask compiled (plain proofs) ("Introduced" "IntroducedMore")))
!(println! (sorts:ask refused (plain) ("Mixed" "MixedMore")))
