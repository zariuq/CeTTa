; Needs --profile extended: an authored alternative of a builtin, which plain
; PeTTa refuses.  An alternative whose guard reads such a builtin is reached
; after the alternatives ahead of it ran; its guard is read then, not when
; the call was entered (P-DEF-4).
(= (guard28 $x) (let $u (add-atom &self (= (< $a $b) True)) first))
(= (guard28 $x) (if (< $x 0) second (empty)))
!(GuardRead (collapse (guard28 5)))
