; The same pair of list operations can return an input, a freshly made
; expression or the empty tuple. Each suffix may become an operator.
(= (countdown $n)
   (if (== $n 0) ()
       (let $next (countdown (- $n 1)) (cons-atom $n $next))))

(= (prepend-all $xs $ys)
   (if (== $xs ()) $ys
       (let ($x $tail) (decons-atom $xs)
         (let $more (prepend-all $tail $ys) (cons-atom $x $more)))))

(= (backwards $xs)
   (if (== $xs ()) ()
       (let ($x $tail) (decons-atom $xs)
         (prepend-all (backwards $tail) ($x)))))

!(let $xs (countdown 2000)
   (let $combined (prepend-all $xs (8 9)) (size-atom $combined)))
!(let $xs (countdown 60)
   (let $reversed (backwards $xs) (size-atom $reversed)))
!(backwards (1 2 3 4))
!(prepend-all () (3 4))
!(prepend-all (3 4) ())
