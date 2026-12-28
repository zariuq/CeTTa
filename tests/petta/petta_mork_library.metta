; The MORK library in PeTTa.  A space and a cursor are values: a function
; gives them, a variable holds them, and an operation computes them where it
; is called.  The atom that is added, removed, matched or turned into a path
; is taken as it is written, as PeTTa's own operations take it.
!(import! &self (library mork))

(= (holding $atoms)
   (let* (($space (mork:new-space))
          ($_ (mork:add-atoms $space $atoms)))
         $space))
(= (edges) (holding ((edge a b) (edge a c))))
(= (atoms-of $space) (msort (collapse (mork:get-atoms $space))))

; A space from a call and from a variable.
!(mork:size (edges))
!(let $space (edges) (mork:size $space))
(= (size-of-edges) (mork:size (edges)))
!(size-of-edges)
!(msort (collapse (mork:get-atoms (edges))))
!(let $space (edges) (atoms-of $space))

; PeTTa's own add-atom keeps the sum as it is written; so does the library's,
; as a directive and in the body of an equation.
!(add-atom &own (edge a (+ 1 2)))
!(collapse (get-atoms &own))
!(let* (($space (mork:new-space)) ($_ (mork:add-atom $space (edge a (+ 1 2)))))
       (atoms-of $space))
(= (holding-a-sum)
   (let* (($space (mork:new-space)) ($_ (mork:add-atom $space (edge a (+ 1 2)))))
         $space))
!(atoms-of (holding-a-sum))

; The sum and its value are two atoms: only the sum is found, and only the
; sum is taken away.
!(let $space (holding-a-sum) (collapse (mork:match $space (edge a (+ 1 2)) found)))
!(let $space (holding-a-sum) (collapse (mork:match $space (edge a 3) found)))
!(let* (($space (holding-a-sum)) ($_ (mork:remove-atom $space (edge a 3))))
       (mork:size $space))
!(let* (($space (holding-a-sum)) ($_ (mork:remove-atom $space (edge a (+ 1 2)))))
       (mork:size $space))
!(== (mork:path-of-atom (edge a (+ 1 2))) (mork:path-of-atom (edge a 3)))
!(mork:path-of-atom (edge a b))

; A value that a match takes out of a space is data, and a call that stands
; in the template is run: PeTTa's own match and the library's do the same.
!(collapse (match &own (edge a $x) (seen $x (+ 1 1))))
!(collapse (mork:match (holding-a-sum) (edge a $x) (seen $x (+ 1 1))))
!(collapse (match &own (edge a $x) (eval $x)))
!(let $space (holding-a-sum) (collapse (mork:match $space (edge a $x) (eval $x))))

; Project a stored expression, explicitly evaluate a quotation, and use
; the very same sum as both stored data and code in the answer.
(= (holding-sums)
   (let* (($s (mork:new-space))
          ($_ (mork:add-atom $s (edge a (+ 1 2))))
          ($_ (mork:add-atom $s (edge q (quote (+ 1 2))))))
     $s))
!(let $s (holding-sums) (collapse (mork:match $s (edge a $x) $x)))
!(let $s (holding-sums) (collapse (mork:match $s (edge q $x) $x)))
!(let $s (holding-sums) (collapse (mork:match $s (edge q $x) (eval $x))))
!(let $s (holding-sums) (collapse (mork:match $s (edge a $x) (seen $x (+ 1 2)))))
!(let $s (holding-sums) (collapse (mork:match $s (edge a $x)
    (mork:match $s (edge q $y) (nest $x $y (+ 1 1))))))
!(let $s (holding-sums) (once (mork:match $s (edge a $x) (answer $x (+ 3 4)))))
!(let $s (holding-sums) (collapse (mork:match $s (edge missing $x) (println! never))))
!(let $s (holding-sums) (collapse (mork:match $s (, (edge a $x) (edge q $y)) (pair $x $y))))

; What a match gives, and one step of the rules in a space.
!(let $space (edges) (msort (collapse (mork:match $space (edge $x $y) (back $y $x)))))
!(let* (($space (edges))
        ($_ (mork:add-atom $space (exec 0 (, (edge $x $y)) (, (back $y $x)))))
        ($steps (mork:step! $space)))
       ($steps (atoms-of $space)))

; A copy is a space of its own.
!(let* (($one (edges)) ($two (mork:clone $one)) ($_ (mork:add-atom $two (edge x y))))
       ((mork:size $one) (mork:size $two)))

; The operations on two spaces change the first one.
(= (after $change)
   (let* (($one (edges)) ($two (holding ((edge a c) (node a)))) ($_ ($change $one $two)))
         (atoms-of $one)))
!(after mork:join)
!(after mork:meet)
!(after mork:subtract)

; A cursor from a call and from a variable.
!(mork:zipper-val-count (mork:zipper (edges)))
!(let $cursor (mork:zipper (edges)) (mork:zipper-val-count $cursor))
!(mork:zipper-child-bytes (mork:zipper (edges)))
!(let $cursor (mork:zipper (edges)) (mork:zipper-child-bytes $cursor))
(= (bytes-of-a-call) (mork:zipper-child-bytes (mork:zipper (edges))))
!(bytes-of-a-call)

; A cursor moves; a fork of it stays where it was.
!(let* (($cursor (mork:zipper (edges)))
        ($fork (mork:zipper-fork $cursor))
        ($moved (mork:zipper-next-val! $cursor)))
       ($moved (== (mork:zipper-path-bytes $cursor) (mork:path-of-atom (edge a b)))
        (mork:zipper-depth $fork)))
!(atoms-of (mork:zipper-make-map (mork:zipper (edges))))

; Two spaces under one cursor.
!(mork:product-zipper-factor-count (mork:product-zipper (edges) (holding ((node a)))))
!(mork:overlay-zipper-child-count (mork:overlay-zipper (edges) (holding ((edge a b) (node a)))))

; What is no space and no cursor is named in the error.
!(mork:size nothing)
!(mork:zipper-depth nothing)
!(collapse (mork:get-atoms nothing))
!(let* (($cursor (mork:zipper (edges))) ($_ (mork:zipper-close! $cursor)))
       (case (mork:zipper-depth $cursor) (((Error $call $text) closed) ($depth $depth))))
