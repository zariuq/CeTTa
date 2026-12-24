; Simple types with prefix polymorphism. A term variable, a hypothesis and
; a type variable each extend a different part of the context. The parts of
; a former are formal here, so a question about a part stays a question. The
; kernel asks it in the context where the clause has put it.
(= (type-of $t) (proof:ask infer $t))
(= (theorem-of $p) (proof:ask prove $p))
(= (theorem-body $body) (under (|-> ($x) (theorem-of ($body $x)))))

(= (infer (Local $x)) (Lookup $x))
(= (infer (Named $h)) (Declared $h))
(= (infer (Primitive $i)) (BuiltinType $i))
(= (infer (App $f $x))
   (let $function (type-of $f)
     (Expect (Domain $function) (type-of $x) (Range $function))))
(= (infer (Lam $a $body))
   (let $domain (Plain $a) (Arrow $domain (over $domain $body))))
(= (infer (Imp $p $q))
   (Expect Prop (type-of $p) (Expect Prop (type-of $q) Prop)))
(= (infer (All $a $body)) (Expect Prop (over (Plain $a) $body) Prop))
(= (infer (TypeApp $f $a)) (Specialize (Plain $a) (closed-type $f)))
(= (infer (TypeLam $body))
   (Polymorphic (under (|-> ($a) (closed-type ($body $a))))))
(= (infer (TypeAll $body)) PrefixOnly)

; The type of a body over a variable of the given type.
(= (over $domain $body)
   (UnderTerm $domain (under (|-> ($x) (type-of ($body $x))))))
; A term next to a type variable or a type argument has no term variables.
(= (closed-type $t) (CheckClosed $t (type-of $t)))

; The eliminations expose only the head needed by the application.
(= (prove (Hyp $x)) (Assumption $x))
(= (prove (Known $h)) (Citation $h))
(= (prove (Hole $h)) (MissingProof $h))
(= (prove (TermApp $p $x))
   (let $family (Head (theorem-of $p))
     (CheckType (DomainOf $family) (type-of $x) (OpenTerm $family $x))))
(= (prove (ProofApp $p $q))
   (let $arrow (Head (theorem-of $p))
     (CheckConversion (theorem-of $q) (Antecedent $arrow) (Consequent $arrow))))
(= (prove (ProofLam $t $body))
   (CheckType Prop (type-of $t) (Discharge $t (theorem-body $body))))
(= (prove (TermLam $a $body)) (Generalize (Plain $a) (theorem-body $body)))
(= (prove (ProofTypeApp $p $a)) (OpenType (Plain $a) (Head (theorem-of $p))))
(= (prove (ProofTypeLam $body))
   (ClosedContext (GeneralizeType (theorem-body $body))))
