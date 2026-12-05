; A removal takes every atom its instance meets, an atom holding a variable
; too: (q $z) meets both (q 7), which the removal names, and (q 5), which a
; later pattern reads, though no instance of one is an instance of the other.
(p 1)
(p 2)
(q $z)
(q 5)
!(sort-atom (collapse (match &self (p $x) (match &self (q 5) (remove-atom &self (q 7))))))
!(collapse (match &self (q $v) $v))
; A conjunction reads its space as it stood at the call, so (q $z) answers
; its second leg for both (p 1) and (p 2), and the second removal finds
; nothing (SWI-PeTTa reads the leg after the first removal: (true); the
; PeTTa spec, [DIFF-20]).
!(bind! &c (new-space))
!(add-atom &c (p 1))
!(add-atom &c (p 2))
!(add-atom &c (q $z))
!(sort-atom (collapse (match &c (, (p $x) (q 5)) (remove-atom &c (q 7)))))
!(collapse (match &c (q $v) $v))
; A removal whose head holds no atom with a variable reads its atoms on the
; snapshot as before: the rules of (= ...) are under another head.
(= (twice $n) (* 2 $n))
(edge 1 2)
(edge 2 3)
(edge 3 1)
(seen 1)
(seen 2)
!(size-atom (collapse (match &self (edge $x $y) (match &self (edge $y $z) (remove-atom &self (seen $x))))))
!(collapse (match &self (seen $s) $s))
!(sort-atom (collapse (match &self (edge $x $y) (pair $x $y))))
!(twice 4)

; Counted, a removal's answers are only numbered, so the native path may
; make it: it still declines where the removal can take an atom holding a
; variable that a leg reads, as removing (q 7) takes (q $z).
!(bind! &n (new-space))
!(add-atom &n (p 1))
!(add-atom &n (p 2))
!(add-atom &n (q $z))
!(add-atom &n (q 5))
!(size-atom (collapse (match &n (p $x) (match &n (q 5) (remove-atom &n (q 7))))))
!(collapse (match &n (q $v) $v))
