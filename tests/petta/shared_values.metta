; Values that hold a part many times (tests/shared_values.metta), in steps of
; PeTTa's own.
(= (diamond $n) (if (== $n 0) leaf (let $d (diamond (- $n 1)) (d $d $d))))

; Lists that it is an element of.
!(let $d (diamond 40) (size-atom (cons $d (1 2))))
!(let $d (diamond 40) (length (append ($d) ($d))))
!(let $d (diamond 40) (is-member 1 ($d 1)))
!(let $d (diamond 40) (is-member $d (1 $d)))
!(let $d (diamond 40) (length (msort ($d $d 1))))
!(let $d (diamond 40) (length (sort ($d $d 1))))
!(let $d (diamond 40) (size-atom (last (1 $d))))
!(let $d (diamond 40) (length (exclude-item $d ($d 1))))
(= (k $a $b) 1)
!(let $d (diamond 40) (foldl k (1 $d) 0))

; Functions that take it and that hold it.
!(let $d (diamond 40) (let $f (|-> ($x) 1) ($f $d)))
!(let $d (diamond 40) (let $f (|-> ($x) (size-atom $d)) ($f 1)))
(= (pair $a $b) (size-atom $a))
!(let $d (diamond 40) (let $f (pair $d) ($f 1)))

; Control.
!(let $d (diamond 40) (size-atom (once (superpose ($d 1)))))
!(let $d (diamond 40) (progn (id $d) done))
