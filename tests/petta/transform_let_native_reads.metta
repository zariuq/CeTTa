!(import! &self (library lib_transform))
; Each let here does something first (begin). So it is not evaluated again, and
; what its results have read decides.
!(bind! &begun (new-space))
(= (begin) (add-atom &begun begun))

; A match that is only counted, filtered, grouped, folded or asked whether it
; has an answer is computed natively, without its answers one by one.  A
; condition rests on what such a match read all the same.
;
; Each condition asks a question, and an alternative after it changes the box
; and has no answer.  Where the change bears on what the question read, its
; answer is not used and the line shows ().  Next to it stands a change that
; does not bear on it, and the answer is there.

!(bind! &go (new-space))
!(add-atom &go (go))
!(bind! &box (new-space))
!(bind! &seen (new-space))
(= (box $atoms) (let* (($a (collapse (match &box $x (remove-atom &box $x)))) ($b (add-atoms &box $atoms))) ready))
(= (more $a) (let $u (add-atom &box $a) (empty)))
(= (less $a) (let $u (remove-atom &box $a) (empty)))

; a match with a test: the answer rests on the atom it was found in
(= (big) (match &box (item $x) (if (> $x 2) (+ $x 0) (empty))))
!(box ((item 1) (item 3)))
!(filter its-atom-gone (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((big) (less (item 3))))))) $v)))
!(box ((item 1) (item 3)))
!(filter another-gone (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((big) (less (item 1))))))) $v)))
; and all answers together on every item, also one that fails the test
!(box ((item 1)))
!(filter-all one-more (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((length (collapse (big))) (more (item 3))))))) $v)))
!(box ((item 1)))
!(filter-all something-else (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((length (collapse (big))) (more (thing 3))))))) $v)))
!(box ((item 1) (item 3) (item 4)))
!(filter-two its-atom-gone (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((big) (less (item 3))))))) $v)))

; a count
(= (items) (length (collapse (match &box (item $x) $x))))
!(box ((item 1)))
!(count one-more (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((items) (more (item 1))))))) $v)))
!(box ((item 1)))
!(count something-else (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((items) (more (thing 1))))))) $v)))

; counts for each node
(= (degrees) (length (collapse (match &box (node $x)
   (let $n (size-atom (collapse (match &box (edge $x $y) $y))) (add-atom &seen (degree $x $n)))))))
!(box ((node 1) (node 2) (edge 1 2)))
!(groups one-more-edge (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((degrees) (more (edge 2 1))))))) $v)))
!(box ((node 1) (node 2) (edge 1 2)))
!(groups one-more-node (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((degrees) (more (node 3))))))) $v)))
!(box ((node 1) (node 2) (edge 1 2)))
!(groups something-else (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((degrees) (more (thing 3))))))) $v)))

; a count over several patterns
(= (two-steps) (size-atom (collapse (match &box (, (p $x $y) (p $y $z)) 1))))
(= (three-steps) (length (collapse (match &box (, (p $x $y) (p $y $z) (p $z $w)) 1))))
!(box ((p 1 2) (p 2 3)))
!(joint one-more (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((two-steps) (more (p 3 4))))))) $v)))
!(box ((p 1 2) (p 2 3)))
!(joint something-else (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((two-steps) (more (q 3 4))))))) $v)))
!(box ((p 1 2) (p 2 3) (p 3 4)))
!(joint-three one-more (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((three-steps) (more (p 4 5))))))) $v)))

; whether there is one
(= (known $k) (case (once (match &box (item $k) yes)) ((Empty no) ($v here))))
!(box ())
!(absent added (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((known 5) (more (item 5))))))) $v)))
!(box ())
!(absent another-added (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((known 5) (more (item 6))))))) $v)))
!(box ((item 7) (item 8)))
!(present gone (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((known 7) (less (item 7))))))) $v)))
!(box ((item 7) (item 8)))
!(present another-gone (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((known 7) (less (item 8))))))) $v)))

; a fold over one pattern and over two
(= (sum) (foldall + (match &box (num $x) $x) 0))
(= (sum-of-both) (foldall + (match &box (, (num $x) (edge $x $y)) $x) 0))
!(box ((num 1) (num 2) (edge 1 a) (edge 2 a)))
!(folded one-more (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((sum) (more (num 5))))))) $v)))
!(box ((num 1) (num 2) (edge 1 a) (edge 2 a)))
!(folded something-else (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((sum) (more (thing 5))))))) $v)))
!(box ((num 1) (num 2) (edge 1 a) (edge 2 a)))
!(folded-two first-more (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((sum-of-both) (more (num 6))))))) $v)))
!(box ((num 1) (num 2) (edge 1 a) (edge 2 a)))
!(folded-two second-more (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((sum-of-both) (more (edge 1 b))))))) $v)))
!(box ((num 1) (num 2) (edge 1 a) (edge 2 a)))
!(folded-two second-of-another (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((sum-of-both) (more (edge 5 b))))))) $v)))
!(box ((num 1) (num 2) (edge 1 a) (edge 2 a)))
!(folded-two something-else (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((sum-of-both) (more (thing 6))))))) $v)))

; a bar joins no patterns in PeTTa: only an atom with a bar can meet such a pattern
!(box ((item 1)))
!(with-a-bar neither-part (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((length (collapse (match &box (| (item $x) (thing $x)) $x))) (more (thing 2))))))) $v)))
!(box ((item 1)))
!(with-a-bar the-whole (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((length (collapse (match &box (| (item $x) (thing $x)) $x))) (more (| (item 2) (thing 2)))))))) $v)))
