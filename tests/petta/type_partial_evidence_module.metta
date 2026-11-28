; Imported by type_partial_evidence_spaces.metta.  While it loads it makes
; two typed partial values and stores them in its own space:
; (mod-three mod-mark) while (: mod-mark A) stands, which it then removes, so
; only the value's evidence still establishes A; and (mod-three mod-late)
; before it declares mod-late, so the value's evidence never does.
(: mod-mark A)
(: mod-witness A)
(: mod-three (-> $t $t Number Number))
(= (mod-three $x $y $n) 9)
!(let $p (mod-three mod-mark) (add-atom &self (mod-held-mark $p)))
!(let $p (mod-three mod-late) (add-atom &self (mod-held-late $p)))
!(remove-atom &self (: mod-mark A))
!(add-atom &self (: mod-late A))
