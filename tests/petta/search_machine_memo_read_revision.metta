!(import! &self (library lib_memo))
!(bind! &read-edges (new-space))
!(bind! &unrelated-edges (new-space))
!(add-atom &read-edges (edge a b))
!(add-atom &unrelated-edges (edge seed witness))

(= (memo-neighbors $x) (collapse (match &read-edges (edge $x $y) $y)))
!(memoize memo-neighbors 1)
!(memo-neighbors a)
!(add-atom &unrelated-edges (edge a unrelated))
!(memo-neighbors a)

!(add-atom &read-edges (edge a c))
!(memo-neighbors a)
!(remove-atom &read-edges (edge a b))
!(memo-neighbors a)

;; The ordinary lookup sees the rows added through the rebound name.
!(bind! &read-edges (new-space))
!(add-atom &read-edges (edge a replacement))
!(memo-neighbors a)
!(get-memoize-stats)

;; A memo hit of a callee still gives the enclosing call its read dependency.
(= (memo-neighbor-wrapper $x) (Wrapped (memo-neighbors $x)))
!(memoize memo-neighbor-wrapper 1)
!(memo-neighbor-wrapper a)
!(add-atom &read-edges (edge a next))
!(memo-neighbor-wrapper a)

;; A computed location needs the conservative world revision.
(= (memo-computed-neighbors $space $x)
  (collapse (match $space (edge $x $y) $y)))
!(memoize memo-computed-neighbors 2)
!(memo-computed-neighbors &unrelated-edges a)
!(add-atom &unrelated-edges (edge a new))
!(memo-computed-neighbors &unrelated-edges a)

;; Resume the entered bag after a write and a call at the new revision.
!(clear-memoize-stats)
!(add-atom &memo-live-edges (edge first))
!(add-atom &memo-live-edges (edge second))
(= (memo-live-order) (match &memo-live-edges (edge $x) $x))
!(memoize memo-live-order 0)
!(collapse (let $x (memo-live-order)
  (if (== $x first)
    (let $_ (add-atom &memo-live-edges (edge third))
      (Old $x (collapse (memo-live-order))))
    (Old $x))))
!(collapse (memo-live-order))
!(get-memoize-stats)

;; The footprint includes both literal reads, including the read in a callee.
!(clear-memoize-stats)
!(config-memoize (strategy lru) (unique-limit 2))
!(add-atom &memo-left-edges (edge a l1))
!(add-atom &memo-right-edges (edge a r1))
(= (memo-left-values $x) (collapse (match &memo-left-edges (edge $x $y) $y)))
(= (memo-two-spaces $x)
  (Pair (memo-left-values $x) (collapse (match &memo-right-edges (edge $x $z) $z))))
!(memoize memo-two-spaces 1)
!(memo-two-spaces a)
!(add-atom &unrelated-edges (edge a outside-both))
!(memo-two-spaces a)

;; Evict b with a's dependency stamps still live in the compacted table.
!(memo-two-spaces b)
!(memo-two-spaces a)
!(memo-two-spaces c)
!(memo-two-spaces a)

!(add-atom &memo-left-edges (edge a l2))
!(memo-two-spaces a)
!(add-atom &memo-right-edges (edge a r2))
!(memo-two-spaces a)
!(memo-two-spaces a)
!(get-memoize-stats)
