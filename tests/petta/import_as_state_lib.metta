; Imported by import_as.metta under two prefixes: its loading runs once, and
; its own code writes its own space.
!(add-atom &self (loaded once))
(= (known) 0)
(= (learn $x) (add-atom &self (= (known) $x)))
(= (forget $x) (remove-atom &self (= (known) $x)))
(= (teach-later) (add-atom &self (= (later) taught)))
(= (home) &self)
