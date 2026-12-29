; Relay and PeTTa run this file directly. Supply a kernel, a size and
; optionally an input shape. The final time option includes construction.
!(import! &self system)
!(import! &self str)

(= (item nontrivial $i) (% (+ (* $i 37) 13) 97))
(= (item repeated $i) 7)

(= (build-expr $mode $n $xs)
   (if (<= $n 0) $xs
     (build-expr $mode (- $n 1) (cons-atom (item $mode $n) $xs))))
(= (build-cons $mode $n $xs)
   (if (<= $n 0) $xs
     (build-cons $mode (- $n 1) (Cons (item $mode $n) $xs))))

(= (expr-input $mode $n)
   (if (== $mode sample) (quote (3 1 4 1 5 9 2 6)) (build-expr $mode $n ())))
(= (cons-input $mode $n)
   (if (== $mode sample)
      (Cons 3 (Cons 1 (Cons 4 (Cons 1 (Cons 5 (Cons 9 (Cons 2 (Cons 6 Nil))))))))
      (build-cons $mode $n Nil)))

(= (list-sum $xs) (foldl-atom $xs 0 $acc $x (+ $acc $x)))
(= (list-rev $xs) (foldl-atom $xs () $acc $x (cons-atom $x $acc)))
(= (list-map $xs) (map-atom $xs $x (+ (* $x 2) 1)))
(= (cons-sum Nil $acc) $acc)
(= (cons-sum (Cons $h $t) $acc) (cons-sum $t (+ $acc $h)))
(= (cons-rev Nil $acc) $acc)
(= (cons-rev (Cons $h $t) $acc) (cons-rev $t (Cons $h $acc)))
(= (cons-map Nil) Nil)
(= (cons-map (Cons $h $t)) (Cons (+ (* $h 2) 1) (cons-map $t)))
(= (ho-fold $f $z $xs) (foldl-atom $xs $z $acc $x ($f $acc $x)))
(= (step $x) (+ (* $x 2) 1))
(= (ho-map $f $xs) (map-atom $xs $x ($f $x)))

(= (workload expr-sum $m $n) (list-sum (expr-input $m $n)))
(= (workload expr-reverse $m $n) (list-rev (expr-input $m $n)))
(= (workload expr-map $m $n) (list-map (expr-input $m $n)))
(= (workload cons-sum $m $n) (cons-sum (cons-input $m $n) 0))
(= (workload cons-reverse $m $n) (cons-rev (cons-input $m $n) Nil))
(= (workload cons-map $m $n) (cons-map (cons-input $m $n)))
(= (workload ho-sum $m $n) (ho-fold + 0 (expr-input $m $n)))
(= (workload ho-map $m $n) (ho-map step (expr-input $m $n)))

(= (run-size $kernel $size $mode $timed)
   (let $digits (str:concat $size "")
     (if (and (str:is-all-in digit $digits) (> (str:char-length $digits) 0))
       (let $n (str:string->number $digits)
         (if (and (== $mode sample) (not (== $n 8))) (ExpectedSampleSize 8)
          (if $timed
            (let* (($start (system:monotonic-ns))
                   ($value (workload $kernel $mode $n))
                   ($end (system:monotonic-ns)))
              (ElapsedNs (- $end $start) $value))
            (Value (workload $kernel $mode $n)))))
       (InvalidSize $size))))

(= (listed $item $choices)
   (foldl-atom $choices False $found $x (or $found (== $x $item))))

(= (run-list $kernel $size $mode $timed)
   (if (listed $kernel (quote (expr-sum expr-reverse expr-map cons-sum cons-reverse cons-map ho-sum ho-map)))
       (if (listed $mode (quote (nontrivial repeated sample)))
           (run-size $kernel $size $mode $timed)
           (InvalidShape $mode))
       (InvalidKernel $kernel)))

!(case (system:args)
   ((($k $n) (run-list $k $n nontrivial False))
    (($k $n $shape) (run-list $k $n $shape False))
    (($k $n $shape time) (run-list $k $n $shape True))
    ($other (Usage kernel size nontrivial-or-repeated-or-sample optional-time))))
