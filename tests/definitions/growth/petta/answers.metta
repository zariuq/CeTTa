(= (fill $n) (if (== $n 0) (size-atom (collapse (match &self (item $x) $x))) (let $_ (add-atom &self (item $n)) (fill (- $n 1)))))
!(fill 30000)
