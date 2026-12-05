; Introduce the identity in Dedukti source and apply its issued typing in MeTTa.
!(import! &self (library dk_source))

!(let* (($parser (dk:source-parser)) ($session (dk:tcalc))
        ((dk:checked $identity) (dk:read-text $session $parser
          "A : Type. a : A. thm id (x : A) : A := x. #ASSERT id : A -> A."))
        ((dk:checked $arg) (dk:read-text $session $parser "#INFER a."))
        ($_ (langdef:close-parser $parser))
        ($flat (tcalc:view $session flat))
        ($_f (tcalc:reg-set $flat 0 $identity)) ($_a (tcalc:reg-set $flat 1 $arg))
        ($result (tcalc:reg-infer $flat 2 APPLY (0 1)))
        ($A (tcalc:node $session CONST ("A"))))
   (source-identity
     (right-type (tcalc:same (tcalc:inspect $session TYPEOF ($result)) $A))
     (issued-parents (case (tcalc:inspect $session PARENTS ($result))
        ((($fn $x) (and (tcalc:same $fn $identity) (tcalc:same $x $arg))))))))
