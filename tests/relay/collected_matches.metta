; All answers of a match, collected or not. A name that only the match has is no part
; of an answer, and every other name is, however the answers are found.
(e 1 2)
(e 2 3)
(e 2 4)
(e 3 1)
(e 3 1)
(name 1 one)
(name 2 two)
(name 3 (three 3))
(deep (s z) 1)
(deep (s (s z)) 2)
(mix 1 a)
(mix 1.5 b)
(mix 2 c)
(open $v 7)
(open 5 8)

(= (sorted $answers) (sequence:sort (answers:values $answers)))
(= (inc $n) (+ $n 1))
(= (ends) (sorted (collapse (match &self (e $x $y) $y))))
(= (from $x) (sorted (collapse (match &self (e $x $y) $y))))
(= (steps $x) (sorted (collapse (match &self (, (e $x $y) (e $y $z)) $z))))

; One name, a tuple, a call, a constant; answers that are equal count twice.
!(sorted (collapse (match &self (e $x $y) $x)))
!(sorted (collapse (match &self (e $x $y) (pair $y $x))))
!(sorted (collapse (match &self (e $x $y) (inc $y))))
!(sorted (collapse (match &self (e $x $y) seen)))
!(sorted (collapse (match &self (e $x 9) $x)))

; Inside of a function, with a value that the caller gives.
!(ends)
!(from 2)
!(from 7)
!(let $x 3 (sorted (collapse (match &self (e $x $y) $y))))

; Patterns with parts, numbers of two kinds, atoms with names of their own.
!(sorted (collapse (match &self (deep (s $n) $k) $n)))
!(sorted (collapse (match &self (mix $n $k) $k)))
!(sorted (collapse (match &self (mix 1.5 $k) $k)))
!(sorted (collapse (match &self (open 6 $k) $k)))

; Two and three patterns share their names.
!(sorted (collapse (match &self (, (e $x $y) (e $y $z)) ($x $z))))
!(sorted (collapse (match &self (, (e $x $y) (name $y $w)) $w)))
!(sorted (collapse (match &self (, (e $x $y) (e $y $z) (e $z $x)) ($x $y $z))))
!(sorted (collapse (match &self (, (e $x $y) (name 2 $w)) ($x $w))))
!(steps 1)
!(steps 2)

; A collection inside of another one.
!(sorted (collapse (match &self (name $x $w) ($x (sorted (collapse (match &self (e $x $y) $y)))))))

; Somebody else asks for the name: each answer still has its value.
!(let $all (collapse (match &self (e $x $y) $y)) (let $one (superpose $all) ($x $one)))

; The space changes between two collections.
!(let* (($before (ends)) ($_ (add-atom &self (e 4 0))) ($after (ends)) ($_1 (remove-atom &self (e 4 0)))) ($before $after (ends)))

; Several patterns in a match that nobody collects.
!(match &self (, (e $x $y) (e $y $z)) ($x $z))
!(match &self (, (e $x $y) (name $y $w)) $w)
!(let (both $x $w) (match &self (, (e $x $y) (name $y $w)) (both $x $w)) (found $w $x))
!(let $_ (add-atom &self (e 5 5)) (match &self (, (e $a $a)) (row $a)))
!(let $_ (remove-atom &self (e 5 5)) (match &self (, (e $a $b) (name $b $w)) (row $a $w)))
!(match &self (, (e $x 2)) (one $x))
!(sorted (collapse (match &self (, (name $x $y)) $x)))
