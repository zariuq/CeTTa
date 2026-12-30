; A let has a name of its own. If it is written with another one, nothing
; changes, whatever the first name means elsewhere in the same expression.
; So each two questions below have the same answers: the second program is
; the first with the let renamed.

(num a 3)
(num b 4)
(twice 5)
(twice 5)
(also 3 30)
(also 9 90)
(= (one) 1)
(= (any) 1)
(= (any) 2)

; The value comes from a match that uses the name for something else.
(= (value) (let $w (match &self (num a $w) (+ $w 1)) (* $w 10)))
(= (value') (let $v (match &self (num a $w) (+ $w 1)) (* $v 10)))
!(value)
!(value')
!(let $w (match &self (num $k $w) (at $k $w)) (got $w))
!(let $v (match &self (num $k $w) (at $k $w)) (got $v))
(= (steps) (let* (($w (match &self (num a $w) (+ $w 1))) ($v (one))) (+ $w $v)))
(= (steps') (let* (($u (match &self (num a $w) (+ $w 1))) ($v (one))) (+ $u $v)))
!(steps)
!(steps')

; The value is that very variable. Then the two are the same.
(= (same) (let $w (match &self (num $k $w) $w) (* $w 10)))
(= (same') (let $v (match &self (num $k $w) $w) (* $v 10)))
!(same)
!(same')
!(let (at $k $w) (match &self (num $k $w) (at $k $w)) (got $w $k))
!(let (at $j $v) (match &self (num $k $w) (at $k $w)) (got $v $j))
; Here the two names have changed places.
!(let (at $w $k) (match &self (num $k $w) (at $k $w)) (got $w $k))
!(let (at $v $j) (match &self (num $k $w) (at $k $w)) (got $v $j))

; Side by side, in both orders.
(= (before) (+ (let $w 5 $w) (match &self (num a $w) $w)))
(= (before') (+ (let $v 5 $v) (match &self (num a $w) $w)))
!(before)
!(before')
(= (after) (+ (match &self (num a $w) $w) (let $w 5 $w)))
(= (after') (+ (match &self (num a $w) $w) (let $v 5 $v)))
!(after)
!(after')
(= (lets) (+ (let $w (any) $w) (let $w (any) (* $w 10))))
(= (lets') (+ (let $u (any) $u) (let $v (any) (* $v 10))))
!(lets)
!(lets')
(= (inside) (let $w (let $w (any) (+ $w 1)) (* $w 10)))
(= (inside') (let $v (let $u (any) (+ $u 1)) (* $v 10)))
!(inside)
!(inside')

; Of the two arms of a conditional only one runs.
(= (arms) (if (== (any) 1) (let $w (any) (+ $w 1)) (let $w (any) (* $w 10))))
(= (arms') (if (== (any) 1) (let $u (any) (+ $u 1)) (let $v (any) (* $v 10))))
!(arms)
!(arms')
(= (then) (+ (if (== (any) 1) (let $w (any) $w) 0) (let $w (any) (* $w 10))))
(= (then') (+ (if (== (any) 1) (let $u (any) $u) 0) (let $v (any) (* $v 10))))
!(then)
!(then')

; An atom that is there twice answers twice.
(= (copies) (let $w (match &self (twice $w) (+ $w 1)) (* $w 10)))
(= (copies') (let $v (match &self (twice $w) (+ $w 1)) (* $v 10)))
!(copies)
!(copies')

; Two matches do share a name, and a let of the same name between them
; doesn't come in between.
(= (join) (+ (match &self (num a $w) $w) (match &self (also $w $z) $z)))
!(join)
(= (across) (+ (match &self (num a $w) $w)
               (+ (let $w 5 $w) (match &self (also $w $z) $z))))
(= (across') (+ (match &self (num a $w) $w)
                (+ (let $v 5 $v) (match &self (also $w $z) $z))))
!(across)
!(across')
; Inside the let the name is the let's.
(= (own) (let $w (match &self (num a $w) (* $w 3)) (match &self (also $w $z) $z)))
(= (own') (let $v (match &self (num a $w) (* $w 3)) (match &self (also $v $z) $z)))
!(own)
!(own')
; No number is a's and b's, so there is no answer to the first question.
(= (none) (+ (match &self (num a $w) $w) (match &self (num b $w) $w)))
(= (some) (+ (match &self (num a $w) $w) (match &self (num b $v) $v)))
!(none)
!(some)

; A let hides a parameter, or a let around it, and its value is outside of it.
(= (add $n $acc) (if (== $n 0) $acc (let $acc (+ $acc 1) (add (- $n 1) $acc))))
(= (add' $n $acc) (if (== $n 0) $acc (let $v (+ $acc 1) (add' (- $n 1) $v))))
!(add 5000 0)
!(add' 5000 0)
(= (hide $x $y) (let $x (+ $x $y) (let* (($y (* $x 10)) ($x (+ $x $y))) (- $x $y))))
(= (hide' $x $y) (let $a (+ $x $y) (let* (($b (* $a 10)) ($c (+ $a $b))) (- $c $b))))
!(hide 1 2)
!(hide' 1 2)
(= (swap $x $y) (let (p $y $x) (p $x $y) (- $x $y)))
(= (swap' $x $y) (let (p $a $b) (p $x $y) (- $b $a)))
!(swap 7 3)
!(swap' 7 3)
(= (outside $x) (let $x (let $x (+ $x 1) (* $x 2)) (+ $x 100)))
(= (outside' $x) (let $b (let $a (+ $x 1) (* $a 2)) (+ $b 100)))
!(outside 4)
!(outside' 4)
(= (beside $x) (+ (let $x (* $x 2) $x) $x))
(= (beside' $x) (+ (let $v (* $x 2) $v) $x))
!(beside 4)
!(beside' 4)

; The body of a loop has names, too.
!(foldl-atom (quote (1 2 3)) 0 $a $i (let $i (* $i 10) (+ $a $i)))
!(foldl-atom (quote (1 2 3)) 0 $a $i (let $v (* $i 10) (+ $a $v)))
!(foldl-atom (quote (1 2 3)) 0 $a $i (let $a (+ $a $i) (let $i 1 (+ $a $i))))
!(foldl-atom (quote (1 2 3)) 0 $a $i (let $v (+ $a $i) (let $w 1 (+ $v $w))))
!(map-atom (quote (1 2 3)) $i (+ (let $i 5 $i) $i))
!(map-atom (quote (1 2 3)) $i (+ (let $v 5 $v) $i))

; A chain is a let with its value first.
(= (chained $n $acc) (if (== $n 0) $acc (chain (+ $acc 1) $acc (chained (- $n 1) $acc))))
!(chained 5000 0)
!(add 5000 0)
(= (link) (chain (match &self (num a $w) (+ $w 1)) $w (* $w 10)))
!(link)
!(value)
!(chain (match &self (num $k $w) (at $k $w)) (at $w $k) (got $w $k))
!(let (at $w $k) (match &self (num $k $w) (at $k $w)) (got $w $k))
!(map-atom (quote (1 2 3)) $i (chain (* $i 10) $i (+ $i 1)))
!(map-atom (quote (1 2 3)) $i (let $i (* $i 10) (+ $i 1)))
; The value is found once for each answer, not again at each use of the name.
!(let $x 3 (+ (chain (+ $x 1) $x $x) $x))
!(chain (amb 1 1 2) $x (+ $x $x))
!(let $x (amb 1 1 2) (+ $x $x))
