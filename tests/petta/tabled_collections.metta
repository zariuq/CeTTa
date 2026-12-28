!(import! &self (library lib_tabling))

; The table's value is itself a collection. Both cold and already
; computed children must supply their values to that collection.
!(tabled (levels $n))
(= (levels 0) zero)
(= (levels 1) (collapse (levels 0)))
(= (levels 2) (collapse (levels 1)))
!(collapse (levels 1))
!(collapse (levels 0))
!(collapse (levels 2))

; A collection used as a condition, across different tables.
!(tabled (present $x))
!(tabled (missing $x))
(= (present c) found)
(= (missing $x) (if (== (collapse (present $x)) ()) yes no))
!(collapse (missing d))
!(collapse (missing c))

; A finite chain. The only possible moves from c and e win.
(move c d)
(move d e)
(move e f)
!(tabled (win $x))
(= (win $x)
    (let $y (match &self (move $x $z) $z)
      (if (== (collapse (win $y)) ()) yes (empty))))
!((collapse (win c)) (collapse (win d)) (collapse (win e)) (collapse (win f)))
!((collapse (win f)) (collapse (win e)) (collapse (win d)) (collapse (win c)))
