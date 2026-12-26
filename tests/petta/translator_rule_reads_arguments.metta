; A translator rule may take a written argument apart.  Where the argument
; holds a call whose variables have no values yet, the call runs once they do.
(: head-of (-> Atom %Undefined%))
(= (head-of $parts) (let $first (car-atom $parts) (quote (head $first))))
!(add-translator-rule! head-of)

(= (written) (head-of (a b)))
(= (computed $x) (head-of ((+ $x 1) b)))
(= (both $x) (pair (head-of (a $x)) (head-of ((* $x 2) $x))))
!(test (written) (head a))
!(test (computed 3) (head 4))
!(test (both 5) (pair (head a) (head 10)))
!(test (collapse (computed (superpose (1 2)))) ((head 2) (head 3)))

; A rule that walks its argument, one element a round.
(: each (-> Atom %Undefined%))
(= (each $parts)
   (if (== $parts ())
       (quote none)
       (let* (($first (car-atom $parts)) ($rest (cdr-atom $parts)))
         (quote (some $first (each $rest))))))
!(add-translator-rule! each)
(= (all $x) (each ((+ $x 1) b (* $x 2))))
!(test (all 3) (some 4 (some b (some 6 none))))

; A chain of bindings, each written with the names of those before it.
(: steps (-> Atom Atom %Undefined%))
(= (steps $bindings $body)
   (if (== $bindings ())
       (quote $body)
       (let* (($binding (car-atom $bindings)) ($rest (cdr-atom $bindings))
              ($name (car-atom $binding)) ($code (car-atom (cdr-atom $binding))))
         (quote (let $name $code (steps $rest $body))))))
!(add-translator-rule! steps)
(= (chained $x) (steps (($a (+ $x 1)) ($b (* $a 2)) ((Pair $c $d) (Pair $b $a))) ($c $d)))
!(test (chained 3) (8 4))
!(test (chained 4) (10 5))
