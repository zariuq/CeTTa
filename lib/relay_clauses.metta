!(import! &self relay_proof)

; Clauses are sequences, with ordinary logical variables. Closing one
; entire clause preserves sharing across literals. Different premise
; slots are reopened independently, even on a self-inference.
(= (cl:variable $t) (== (get-metatype $t) Variable))
(= (cl:sequence $t) (== (get-metatype $t) Expression))
(= (cl:append $xs $ys)
   (if (== $xs ()) $ys
       (let ($x $tail) (decons-atom $xs) (cons-atom $x (cl:append $tail $ys)))))
(= (cl:pack $clauses)
   (map-atom $clauses $c (scope:generalize $c)))
(= (cl:term $sig $t)
   (if (cl:variable $t) True
      (case (sp:node $t)
        (((Node $f $args)
           (if (== (get-metatype $f) Symbol)
               (if (> (sp:rank $sig $f (size-atom $args)) 0)
                   (foldl-atom $args True $ok $x (and $ok (cl:term $sig $x)))
                   False)
               False))
         ($bad False)))))
(= (cl:literal (Signature $fs $ps) $lit)
   (if (cl:sequence $lit)
      (case $lit
         ((($sign $p)
           (if (or (== $sign Pos) (== $sign Neg))
              (case (sp:node $p)
                (((Node $f $args)
                   (if (== (get-metatype $f) Symbol)
                      (if (if (== $f eq) (== (size-atom $args) 2)
                              (> (sp:rank $ps $f (size-atom $args)) 0))
                          (foldl-atom $args True $ok $x (and $ok (cl:term $fs $x))) False)
                      False))
                 ($bad False)))
              False))
          ($other False))) False))

; A signature is explicit. No two entries in a class share the same
; symbol, and eq is reserved for equality. The list order also gives
; the precedence used by the optional ordered search.
(= (cl:arity $n)
   (if (== (get-metatype $n) Grounded)
      (let $bits (integer:bit-length $n) (if (== (get-metatype $bits) Grounded) (>= $n 0) False))
      False))
(= (cl:alphabet $entries $seen)
   (if (== $entries ()) True
      (let ($first $tail) (decons-atom $entries)
        (case $first
          ((($name $arity)
             (if (and (== (get-metatype $name) Symbol)
                      (and (not (== $name eq)) (cl:arity $arity)))
                 (if (foldl-atom $seen False $stop $c (or $stop (== $c $name)))
                     False (cl:alphabet $tail (cons-atom $name $seen)))
                 False))
           ($bad False))))))
(= (cl:signature $s)
   (if (sp:closed $s)
     (case $s
       (((Signature $fs $ps)
           (if (and (cl:sequence $fs) (cl:sequence $ps))
             (and (cl:alphabet $fs ()) (cl:alphabet $ps ())) False))
        ($bad False))) False))
(= (cl:formed $sig $xs)
   (if (cl:sequence $xs)
       (foldl-atom $xs True $ok $lit (and $ok (cl:literal $sig $lit))) False))

(= (cl:weight $t)
   (if (cl:sequence $t)
      (foldl-atom $t 0 $n $arg (+ $n (cl:weight $arg))) 1))
(= (cl:occurs $x $t)
   (if (cl:sequence $t)
      (foldl-atom $t 0 $n $arg (+ $n (cl:occurs $x $arg)))
      (if (== $x $t) 1 0)))
(= (cl:variables $s $t $part)
   (if (cl:sequence $part)
      (foldl-atom $part True $ok $arg (and $ok (cl:variables $s $t $arg)))
      (if (cl:variable $part) (>= (cl:occurs $part $s) (cl:occurs $part $t)) True)))

(= (cl:lex $sig $xs $ys)
   (if (== $xs ()) False
      (let* ((($x $xt) (decons-atom $xs)) (($y $yt) (decons-atom $ys)))
         (if (== $x $y) (cl:lex $sig $xt $yt) (cl:greater $sig $x $y)))))
(= (cl:greater $sig $s $t)
   (if (or (cl:variable $s) (not (cl:variables $s $t $t))) False
     (let* (($m (cl:weight $s)) ($n (cl:weight $t)))
        (if (== $m $n)
          (if (cl:variable $t) False
            (let* (((Node $f $xs) (sp:node $s)) ((Node $g $ys) (sp:node $t)))
               (if (== $f $g) (cl:lex $sig $xs $ys)
                 (> (sp:rank $sig $f (size-atom $xs)) (sp:rank $sig $g (size-atom $ys))))))
          (> $m $n)))))

(= (cl:orient forward $s $t) (Sides $s $t))
(= (cl:orient backward $s $t) (Sides $t $s))
