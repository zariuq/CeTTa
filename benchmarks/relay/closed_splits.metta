(= (join nil $y) $y)
(= (join (cell $a $x) $y) (cell $a (join $x $y)))

; List every way to split this value into two parts. Both variables
; in the question are determined once a complete answer is found.
!(let (cell 25 (cell 24 (cell 23 (cell 22 (cell 21
       (cell 20 (cell 19 (cell 18 (cell 17 (cell 16
       (cell 15 (cell 14 (cell 13 (cell 12 (cell 11
       (cell 10 (cell 9 (cell 8 (cell 7 (cell 6
       (cell 5 (cell 4 (cell 3 (cell 2 (cell 1 nil)))))))))))))))))))))))))
    (join $a $b)
    (S $a $b))
