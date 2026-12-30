;; A tabled relation whose answers are applications headed by a number, a
;; string or the empty expression: such a head names no function, so the
;; application is data and the relation is tabled as one without it, in
;; both profiles.  Cyclic recursion through the table ends.
!(import! &self (library lib_tabling))
;; positive: number-, string- and ()-headed answers, each with a variant
;; call of itself
!(tabled (pairs $x))
(= (pairs $x) (1 2))
(= (pairs $x) (pairs $x))
!(Pairs (collapse (pairs a)))
!(tabled (named $x))
(= (named $x) ("s" 3))
(= (named $x) (named $x))
!(Named (collapse (named a)))
!(tabled (empty-headed $x))
(= (empty-headed $x) (() 1))
(= (empty-headed $x) (empty-headed $x))
!(EmptyHeaded (collapse (empty-headed a)))
;; positive: shortest paths over arcs stored as number-headed answers, on a
;; cycle
(= (narc 0) (1 2))
(= (narc 0) (2 5))
(= (narc 1) (0 1))
(= (narc 2) (0 1))
!(tabled-lattice (nshort $x $y) min)
(= (nshort $x $y) (let ($y $w) (narc $x) $w))
(= (nshort $x $y) (let ($z $w) (narc $x) (let $d (nshort $z $y) (+ $w $d))))
!(Short (msort (collapse (let $c (nshort 0 $y) ($y $c)))))
;; positive: a quoted call given as an argument stays the call that it is
!(tabled (kept $x))
(= (kept $x) (got $x))
(= (one) 1)
!(Kept (kept (quote (one))))
;; negative: the head stays data, its application never runs
(= (2 $x) applied)
!(Data (collapse (2 5)) (collapse (narc 1)))
