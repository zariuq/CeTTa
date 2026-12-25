; A let whose list is only counted, or only folded, need not build the list,
; unless something that waits for the let reads its variable.
(item 1)
(item 2)
(item 2)
(= (items) (collapse (match &self (item $x) $x)))

(= (count-of $list) (let $list (collapse (match &self (item $x) $x)) (size-atom $list)))
(= (sum-of $list)
   (let $list (collapse (match &self (item $x) $x)) (foldl-atom $list 0 $a $b (+ $a $b))))
(= (count-then-read)
   (let $n (let $list (collapse (match &self (item $x) $x)) (size-atom $list)) (read $n $list)))
(= (count-in-a-chain)
   (chain (let $list (collapse (match &self (item $x) $x)) (size-atom $list)) $n (read $n $list)))
(= (count-alone)
   (let $n (let $list (collapse (match &self (item $x) $x)) (size-atom $list)) (alone $n)))

!(let $n (let $list (collapse (match &self (item $x) $x)) (size-atom $list)) (read $n $list))
!(let $n (let $list (collapse (match &self (item $x) $x)) (foldl-atom $list 0 $a $b (+ $a $b)))
   (read $n $list))
!(let $n (let $list (items) (size-atom $list)) (read $n $list))
!(let* (($n (let $list (collapse (match &self (item $x) $x)) (size-atom $list))) ($m (+ $n 1)))
   (read $m $list))
!(count-then-read)
!(count-in-a-chain)
!(let $n (count-of $mine) (read $n $mine))
!(let $n (sum-of $mine) (read $n $mine))
!(let $n (count-of (1 $two $three)) (read $n $two $three))
!((count-of $mine) $mine)
!(tuple (count-of $mine) $mine)

; the count is a part of what waits for it, and the reader waits for all of it
!(let $m (+ (let $list (collapse (match &self (item $x) $x)) (size-atom $list)) 1) (read $m $list))
!(let $t (tuple (let $list (collapse (match &self (item $x) $x)) (size-atom $list)) end) (read $t $list))
!(unify $other $list
   (let $m (+ (let $list (collapse (match &self (item $x) $x)) (size-atom $list)) 1) (read $m $other))
   none)

!(count-alone)
!(count-of $mine)
!(sum-of $mine)
!(collapse (count-of (1 2)))
!(+ 1 (let $list (collapse (match &self (item $x) $x)) (size-atom $list)))
