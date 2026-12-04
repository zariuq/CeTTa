; Run under the pinned Egal universe manifest. UnivOf_In justifies the
; membership itself. Its named grant remains visible through specialization.
!(import! &self tcalc)

!(let* (($s (mg:tcalc)) ($v (tcalc:view $s dag)) ($f (tcalc:view $s frames))
        ($g (tcalc:node $s EMPTY ()))
        ($grant (tcalc:inspect $s NAMED ("64ad93d240a001e91d619642c36f7ea8387780b9860b748f282d12bc22d4a677")))
        ($law (tcalc:infer $v KNOWN ($g $grant)))
        ($e (tcalc:node $s PRIM (2))) ($at-e (tcalc:infer $f PTMAP ($g $law $e)))
        ($in (tcalc:node $s PRIM (1))) ($univ (tcalc:node $s PRIM (6)))
        ($u (tcalc:node $s APP ($univ $e))) ($contains (tcalc:node $s APP ($in $e)))
        ($goal (tcalc:node $s APP ($contains $u))))
   (hotg-universe (checked (tcalc:inspect $s CHECK ($at-e $g $goal)))
     (cited-grant (case (tcalc:inspect $s SUPPORT ($at-e))
        ((($used) (tcalc:same $used $grant)))))
     (specialized-law (case (tcalc:inspect $s PARENTS ($at-e))
        ((($parent) (tcalc:same $parent $law)))))))
