; A lookup headed by a symbol, over a space from which nothing was removed.
;
; A head without arguments has its atoms: not the bare symbol, not those with
; arguments, and those of a variable that stands alone in its parentheses.
!(bind! &s (new-space))
!(add-atom &s (F))
!(add-atom &s (F 1))
!(add-atom &s (G 2))
!(add-atom &s F)
!(collapse (match &s (F) here))
!(collapse (match &s (, (F) (G $x)) $x))
!(collapse (match &s (, (G $x) (F)) $x))
!(collapse (match &s (F $x) $x))
!(collapse (match &s (H) here))
!(add-atom &s ($o))
!(collapse (match &s (F) here))
!(collapse (match &s (H) here))
!(collapse (match &s (, (H) (G $x)) $x))

; In PeTTa a list whose first element is not known is met by every head, and
; one whose end is not known by every length.  HE has no such lists: there
; (cons $h $t) is an atom like any other.
!(bind! &t (new-space))
!(add-atom &t (H 5))
!(let $l (cons $h $t) (add-atom &t $l))
!(collapse (match &t (F $x) here))
!(collapse (match &t (F) here))
!(collapse (match &t (H $x) here))
!(bind! &u (new-space))
!(add-atom &u (H 5))
!(let $l (cons $h (7)) (add-atom &u $l))
!(collapse (match &u (F $x) $x))
!(collapse (match &u (F) here))
!(collapse (match &u (H $x) $x))
!(collapse (match &u (, (F $x) (H $y)) ($x $y)))
