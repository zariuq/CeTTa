; A list written in the program holds code: superpose gives what its elements
; answer.  A list held by a variable holds values, which are not code.
!(change-state! seen 5)
!(add-atom &box (start))

(= (twice $n) (* 2 $n))
(= (choice) (superpose (1 2)))

; The answers of a collected let are added to a space.
!(collapse (let $x (superpose ((+ 1 2) (twice 4) (get-state seen) plain (pair 1 2)))
             (add-atom &box (added $x))))
!(added (collapse (match &box (added $x) $x)))

; They are added and answered.
!(answered (collapse (let $x (superpose ((+ 1 2) (choice)))
             (let $u (add-atom &box (kept $x)) $x))))
!(kept (collapse (match &box (kept $x) $x)))

; They are only counted.
!(counted (length (collapse (let $x (superpose ((choice) (choice))) (add-atom &box (count $x))))))
!(count (collapse (match &box (count $x) $x)))

; An element without an answer adds nothing.
!(none (collapse (let $x (superpose ((empty) (+ 1 1))) (add-atom &box (some $x)))))
!(some (collapse (match &box (some $x) $x)))

; A pattern takes the answer apart.
(= (made $n) (pair $n (+ $n 1)))
!(apart (collapse (let (pair $a $b) (superpose ((made 1) (made 3))) (let $u (add-atom &box (apart $a $b)) $b))))
!(taken (collapse (match &box (apart $a $b) ($a $b))))

; The answers of a long list meet the atoms of a space.
!(add-atom &facts (edge 3 a))
!(add-atom &facts (edge 8 b))
!(add-atom &facts (edge 8 c))
!(joined (collapse (let $x (superpose ((+ 1 2) (twice 4) 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35))
             (match &facts (edge $x $y) $y))))

; Values that look like calls stay as they are.
!(add-atom &source (item (+ 1 2)))
!(add-atom &source (item (twice 4)))
!(values (let $l (collapse (match &source (item $x) (quote $x)))
           (collapse (let $x (superpose $l) (let $u (add-atom &box (value $x)) $x)))))
!(value (collapse (match &box (value $x) (quote $x))))

; Inside a function, with a list of its parameters.
(= (store $a $b) (collapse (let $x (superpose ((+ $a $b) (twice $a))) (add-atom &box (stored $x)))))
!(store 3 4)
!(stored (collapse (match &box (stored $x) $x)))
