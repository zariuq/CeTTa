; A function of the program may have the name of a builtin that takes another
; number of operands. The builtin keeps its own.
(= (eval $env (var $x)) (lookup $x $env))
(= (eval $env (num $n)) $n)
(= (eval $env (add $a $b)) (+ (eval $env $a) (eval $env $b)))
(= (lookup $x (cons ($y $v) $rest)) (if (== $x $y) $v (lookup $x $rest)))
!(eval ((x 3) (y 4)) (add (var y) (num 5)))
!(let $r (eval ((x 3) (y 4)) (var x)) (got $r))
!(map-atom ((num 1) (var y)) $e (eval ((y 9)) $e))
!(eval (+ 1 2))

(= (min-atom $a $b) (own $a $b))
(= (length $list $n) (is $n (length $list)))
(= (println! $a $b) (written $a $b))
(= (car-atom $list $else) (if (== $list ()) $else (car-atom $list)))
(= (both $l) ((min-atom $l) (min-atom $l 7)))
!(min-atom 1 2)
!(min-atom (4 2 3))
!(both (4 2 3))
!(length (a b c) 3)
!(println! a b)
!((car-atom () none) (car-atom (5 6) none))
!(let $f min-atom (($f (4 2)) ($f 4 2)))

; So may one with the name of a special form.
(= (foldall $a $b) (mine $a $b))
!(foldall 1 2)
!(let $x (foldall 1 2) (got $x))

; What is no file and no space is no use of `include`: the call is data.
!(include small (1 2 3 4))
!(let $r (include a b c) (got $r))

; Equations for `get-type` add answers to it, wherever it is asked.
(= (kind $x) (got (get-type $x)))
!(kind 1)
!(add-atom &self (= (get-type 1) mine))
!(kind 1)
!(kind "a")
!(let $x (get-type 1) (seen $x))
!(collapse (get-type 1))
!(remove-atom &self (= (get-type 1) mine))
!(kind 1)
(= (late $x) (let $_ (add-atom &self (= (get-type 2) late)) (got (get-type $x))))
!(late 2)
!(kind 2)

; SWI-Prolog protects the predicates of the ISO standard. Any other name of
; its system a program may take for a function with the same number of
; operands: a merge sort, here with the largest number first.
(= (halves ()) (() ()))
(= (halves ($x)) (($x) ()))
(= (halves (cons $x (cons $y $rest)))
   (let ($a $b) (halves $rest) ((cons $x $a) (cons $y $b))))
(= (merged () $b) $b)
(= (merged (cons $x $a) ()) (cons $x $a))
(= (merged (cons $x $a) (cons $y $b))
   (if (>= $x $y) (cons $x (merged $a (cons $y $b)))
       (cons $y (merged (cons $x $a) $b))))
(= (msort $list)
   (if (< (length $list) 2) $list
       (let ($a $b) (halves $list) (merged (msort $a) (msort $b)))))
!(msort (3 1 4 1 5 9 2 6))
!(map-atom ((1 2) (2 3 1)) $l (msort $l))
!(let $f msort ($f (1 3 2)))
!(maplist msort ((1 2) (3 4)))
!(transaction (msort (1 2)))
!(collapse (msort (superpose ((1 2) (5 6)))))

(= (sort $key $order $list) (sorted-by $key $order $list))
(= (term_hash $x) (hash-of $x))
(= (term_hash $x $depth $range) (hash-of $x to $depth under $range))
(= (copy_term $x $names) (copy-of $x with $names))
(= (copy_term $x $y $z) (copies $x $y $z))
!(sort 1 down ((b 2) (a 1)))
!(let $x (term_hash 1) (got $x))
!(term_hash (a b) 2 100)
!(copy_term (a b) (c))
!(copy_term 1 2 3)

; The names of the standard are protected, and stay what they are.
!(car-atom (catch (add-atom &self (= (copy_term $x) mine))))
!(sort (2 1 2))
!(== (copy_term (f 1)) (f 1))
