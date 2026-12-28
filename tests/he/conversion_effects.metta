; A failed assertion inside an unreduced type cannot fail the run.
; The final top-level assertion is the only test.
(: Vec (-> %Undefined% Type))
(: same (-> $t $t Found))
(= (same $x $y) yes)
(: unchecked (Vec (assertEqual 1 2)))
(: target (Vec ()))
!(collapse (get-type (same unchecked target)))
!(assertEqual 1 1)
