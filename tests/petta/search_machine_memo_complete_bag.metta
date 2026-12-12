!(import! &self (library lib_memo))

(= (memo-bag-list $n $items)
  (if (== $n 0) $items
    (memo-bag-list (- $n 1) (cons-atom hit $items))))
(= (memo-bag $n)
  (let $items (memo-bag-list $n ()) (superpose $items)))
!(memoize memo-bag 1)

;; The default budget retains a completed bag at the boundary.
!(size-atom (collapse (memo-bag 2048)))
!(size-atom (collapse (memo-bag 2048)))

;; A larger bag still answers in full on each invocation.
!(size-atom (collapse (memo-bag 2050)))
!(size-atom (collapse (memo-bag 2050)))
!(size-atom (collapse (memo-bag 2048)))
!(get-memoize-stats)

;; The fixed point can read its working rows even if its completed bag
;; will be too large to retain. Repeated rounds do not add to cache size.
!(clear-memoize-stats)
(= (memo-cycle $n)
  (let $items (memo-bag-list $n (seed)) (superpose $items)))
(= (memo-cycle $n) (let seed (memo-cycle $n) extra))
!(memoize memo-cycle 1)
!(size-atom (collapse (memo-cycle 2046)))
!(size-atom (collapse (memo-cycle 2046)))
!(size-atom (collapse (memo-cycle 2050)))
!(size-atom (collapse (memo-cycle 2050)))
!(size-atom (collapse (memo-cycle 2046)))
!(get-memoize-stats)
