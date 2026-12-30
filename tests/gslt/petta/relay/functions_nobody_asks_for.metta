; helper cannot be translated, because the definition does not know its word. No question
; comes to it, so the others are translated without it.
(= (helper $x) (import_prolog_function $x))
(= (also-unused $x) (helper $x))
(= (used $x) (+ $x 1))
(= (through $f $x) ($f $x))
!(used 1)
!(through used 2)
