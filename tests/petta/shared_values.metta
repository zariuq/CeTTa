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

; An atom of a space that is the pattern itself.
!(bind! &s (new-space))
!(let $d (diamond 40) (let $a (add-atom &s $d) (collapse (match &s $d here))))

; Functions that take it and that hold it.
!(let $d (diamond 40) (let $f (|-> ($x) 1) ($f $d)))
!(let $d (diamond 40) (let $f (|-> ($x) (size-atom $d)) ($f 1)))
(= (pair $a $b) (size-atom $a))
!(let $d (diamond 40) (let $f (pair $d) ($f 1)))

; Control.
!(let $d (diamond 40) (size-atom (once (superpose ($d 1)))))
!(let $d (diamond 40) (progn (id $d) done))

; Branches that run in threads of their own: what they are given and what they
; answer, and a branch whose function calls others ten times each, twelve deep.
!(let $d (diamond 40) (size-atom (collapse (hyperpose (1 $d)))))
!(let $d (diamond 40) (size-atom (collapse (hyperpose ((id $d) (size-atom $d))))))
(= (reach0 $n) done)
(= (reach1 $n) (if (== $n 0) done (ten (reach0 0) (reach0 0) (reach0 0) (reach0 0) (reach0 0) (reach0 0) (reach0 0) (reach0 0) (reach0 0) (reach0 0))))
(= (reach2 $n) (if (== $n 0) done (ten (reach1 0) (reach1 0) (reach1 0) (reach1 0) (reach1 0) (reach1 0) (reach1 0) (reach1 0) (reach1 0) (reach1 0))))
(= (reach3 $n) (if (== $n 0) done (ten (reach2 0) (reach2 0) (reach2 0) (reach2 0) (reach2 0) (reach2 0) (reach2 0) (reach2 0) (reach2 0) (reach2 0))))
(= (reach4 $n) (if (== $n 0) done (ten (reach3 0) (reach3 0) (reach3 0) (reach3 0) (reach3 0) (reach3 0) (reach3 0) (reach3 0) (reach3 0) (reach3 0))))
(= (reach5 $n) (if (== $n 0) done (ten (reach4 0) (reach4 0) (reach4 0) (reach4 0) (reach4 0) (reach4 0) (reach4 0) (reach4 0) (reach4 0) (reach4 0))))
(= (reach6 $n) (if (== $n 0) done (ten (reach5 0) (reach5 0) (reach5 0) (reach5 0) (reach5 0) (reach5 0) (reach5 0) (reach5 0) (reach5 0) (reach5 0))))
(= (reach7 $n) (if (== $n 0) done (ten (reach6 0) (reach6 0) (reach6 0) (reach6 0) (reach6 0) (reach6 0) (reach6 0) (reach6 0) (reach6 0) (reach6 0))))
(= (reach8 $n) (if (== $n 0) done (ten (reach7 0) (reach7 0) (reach7 0) (reach7 0) (reach7 0) (reach7 0) (reach7 0) (reach7 0) (reach7 0) (reach7 0))))
(= (reach9 $n) (if (== $n 0) done (ten (reach8 0) (reach8 0) (reach8 0) (reach8 0) (reach8 0) (reach8 0) (reach8 0) (reach8 0) (reach8 0) (reach8 0))))
(= (reach10 $n) (if (== $n 0) done (ten (reach9 0) (reach9 0) (reach9 0) (reach9 0) (reach9 0) (reach9 0) (reach9 0) (reach9 0) (reach9 0) (reach9 0))))
(= (reach11 $n) (if (== $n 0) done (ten (reach10 0) (reach10 0) (reach10 0) (reach10 0) (reach10 0) (reach10 0) (reach10 0) (reach10 0) (reach10 0) (reach10 0))))
(= (reach12 $n) (if (== $n 0) done (ten (reach11 0) (reach11 0) (reach11 0) (reach11 0) (reach11 0) (reach11 0) (reach11 0) (reach11 0) (reach11 0) (reach11 0))))
!(collapse (hyperpose ((reach12 0) (reach12 0))))

; The type of a value with many parts: each holds the one before it and any
; earlier one, which is so met again long after its first time.
(= (half $i) (/ (- $i (% $i 2)) 2))
(= (put none $i $part) (three $part none none))
(= (put (three $p $even $odd) $i $part)
   (if (== (% $i 2) 0) (three $p (put $even (half $i) $part) $odd)
                       (three $p $even (put $odd (half $i) $part))))
(= (part-of (three $p $even $odd) $i)
   (if (== $i 1) $p
       (if (== (% $i 2) 0) (part-of $even (half $i)) (part-of $odd (half $i)))))
(= (parts $i $last $seed $before $all)
   (if (== $i $last) $before
       (let* (($next (% (+ (* $seed 1103515245) 12345) 2147483648))
              ($any (+ 1 (% (/ (- $next (% $next 65536)) 65536) $i)))
              ($part (p $before (part-of $all $any))))
         (parts (+ $i 1) $last $next $part (put $all (+ $i 1) $part)))))
(= (type-size $last)
   (let $d (parts 1 $last 7 leaf (put none 1 leaf)) (size-atom (get-type $d))))
!(type-size 14000)
