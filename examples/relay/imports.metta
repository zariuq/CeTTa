; Libraries keep their names, and you keep yours. The word in an import line
; is the prefix; a list of names brings those names as they are.
!(import-as! &self relay r)
!(import! &self memory (keep gaps))

; length is not taken: the library's is r:length.
(= (length $xs) mine)
!(length (a b))
!(r:length (a b))

; Imported functions in a new definition: one is called, one is passed on.
(= (sizes $xs) (r:map r:length $xs))
!(sizes ((a b) (c) ()))

; What memory uses for itself (cl:append, eq, ...) does not arrive. You may
; call something eq, and memory still answers as before.
(= (eq $x $y) mine)
(= (rules) (quote ((= (back (go $x)) $x))))
!(cl:append (a) (b))
!(gaps (keep (rules) (quote ((go here))) s 20))

; The same names under a second prefix: equal, and loaded once.
!(import-as! &self memory m)
!(== (quote (keep x)) (quote (m:keep x)))
