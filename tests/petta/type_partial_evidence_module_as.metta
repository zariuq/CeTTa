; Imported by type_partial_evidence_spaces.metta under a prefix.  While it
; loads it makes two typed partial values and stores them in its own space:
; (as-three as-mark) while (: as-mark A) stands, which it then removes, so
; only the value's evidence still establishes A; and (as-three as-late)
; before it declares as-late, so the value's evidence never does.
(: as-mark A)
(: as-witness A)
(: as-three (-> $t $t Number Number))
(= (as-three $x $y $n) 9)
!(let $p (as-three as-mark) (add-atom &self (as-held-mark $p)))
!(let $p (as-three as-late) (add-atom &self (as-held-late $p)))
!(remove-atom &self (: as-mark A))
!(add-atom &self (: as-late A))
