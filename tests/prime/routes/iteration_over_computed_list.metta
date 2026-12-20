; A fold or a map over a computed list answers as it does for a list written
; out: its starting value and its template are evaluated.
(= (total $data)
   (let (Data $items) $data
     (foldl-atom $items (+ 0 0) $sum $item (+ $sum $item))))
!(total (Data (1 2 3)))
(= (nested $items)
   (let $all $items
     (foldl-atom $all (if True 0 5) $left $right (pair $left $right))))
!(nested (1 2))
!(+ 1 (total (Data (4 5))))
!(let $items () (foldl-atom $items (+ 0 7) $sum $item (+ $sum $item)))
(= (bump $data) (let (Data $items) $data (map-atom $items $item (+ $item (+ 0 1)))))
!(bump (Data (1 2)))
(= (colour) red)
(= (colour) green)
!(let $items ((colour) blue) (foldl-atom $items () $row $item (cons-atom $item $row)))
