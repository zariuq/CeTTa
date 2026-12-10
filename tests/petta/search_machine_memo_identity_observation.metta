!(import! &self (library lib_memo))
(= (memo-render $x) (repra $x))
(= (memo-render-fresh) (repra (Cell $z)))
(= (memo-render-literal) (repra stone))
!(memoize memo-render 1)
!(memoize memo-render-fresh 0)
!(memoize memo-render-literal 0)

;; repra turns variable identities into symbols. Renaming is observable
;; both in an open argument and when a closed call opens an equation.
!(== (memo-render $left) (memo-render $right))
!(== (memo-render-fresh) (memo-render-fresh))
!(memo-render-literal)
!(memo-render-literal)
!(get-memoize-stats)

;; Ordering variables by age also observes identities. Turning a variant
;; key back into a call can otherwise reverse the caller's variables.
!(clear-memoize-stats)
(= (memo-order $left $right) (sort-atom (quote ($left $right))))
(= (memo-order-literal) (sort-atom (quote (z a))))
!(memoize memo-order 2)
!(memoize memo-order-literal 0)
!(let $written (quote ($older $newer))
   (let $sorted (memo-order $newer $older)
     (let $older first (let $newer second (Observed $written $sorted)))))
!(let $written (quote ($older $newer))
   (let $sorted (memo-order $older $newer)
     (let $older first (let $newer second (Observed $written $sorted)))))
!(memo-order-literal)
!(memo-order-literal)
!(get-memoize-stats)
