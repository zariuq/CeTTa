; A short proof that uses two library functions. Read its named form
; once, then ask for the expanded claim and its proof.
!(include "proof_inputs.metta")
!(import! &self article)
!(import! &self theory)
!(bind! &claim (article:question &self (quote (Ref circle)) 3))
!(article:question &self (quote (Ref circle)) 2)

!(let* (((Elaborated $T $body) (type:elaborate (Ref circle)))
        ((has $opened $A) &claim))
   (Expansion (== $T $A) (== $body $opened)
      (car-atom (type:equal $T $body $opened))
      (theory:check ExplicitPaths (quote (has $body $T)) 100000)
      (theory:check Dependent &claim 100000)))

!(bind! &cert (article:certify ExplicitPaths &claim 100000))
!(let* (((Certified $checker (has $proof $term $type)) &cert)
        ((Inferred $name (has $p $x $a)) (theory:infer $checker (quote (has $proof)) 100000)))
   (Recovered $checker (== $x $term) (== $a $type)))

; Reflexivity has the same type. The proof of circle does not certify it.
!(let* (((Certified $checker (has $proof $term $type)) &cert)
        ($other (quote (fn A (fn x (fn y (fn p (Refl x))))))))
   (Alternative (car-atom (type:check $other $type))
      (car-atom (type:equal $type $other $term))
      (theory:check $checker (quote (has $proof $other $type)) 100000)))
