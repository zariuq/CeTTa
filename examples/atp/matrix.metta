;; Matrix entries are formulas in negation normal form. A row is closed
;; universally. Variables are local to a row and fresh on each use.
;; The input store owns (row ID FORMULA) facts with distinct ground IDs.
(= (matrix:dual (pos $atom)) (neg $atom))
(= (matrix:dual (neg $atom)) (pos $atom))
(= (matrix:append $xs $ys)
   (if (== $xs ()) $ys
       (let ($x $tail) (decons-atom $xs)
         (let $rest (matrix:append $tail $ys) (cons-atom $x $rest)))))
(= (matrix:has $x $xs)
   (if (== $xs ()) False
       (let ($a $rest) (decons-atom $xs)
          (if (== $x $a) True (matrix:has $x $rest)))))
(= (matrix:ground $x)
   (case (get-metatype $x)
     ((Variable False)
      (Expression (foldl-atom $x True $ok $y (and $ok (matrix:ground $y))))
      ($_ True))))
; A predicate or function symbol must have a fixed head.
(= (matrix:term $t $open)
   (if (== (get-metatype $t) Expression)
       (if (== $t ()) True
           (let ($f $args) (decons-atom $t)
              (if (or (== (get-metatype $f) Expression) (== (get-metatype $f) Variable))
                  False
                  (foldl-atom $args True $ok $a (and $ok (matrix:term $a $open))))))
       (or $open (not (== (get-metatype $t) Variable)))))
(= (matrix:predicate $a)
   (if (== (get-metatype $a) Variable) False (matrix:term $a True)))
(= (matrix:arguments $xs)
   (if (== (get-metatype $xs) Expression)
       (foldl-atom $xs True $ok $a (and $ok (matrix:term $a False)))
       False))
(= (matrix:shape $f)
   (if (== (get-metatype $f) Expression)
       (if (== $f ()) False
           (if (== (get-metatype (car-atom $f)) Variable) False
               (case $f
                 (((Bottom) True)
                  ((pos $p) (matrix:predicate $p))
                  ((neg $p) (matrix:predicate $p))
                  ((And $a $b) (and (matrix:shape $a) (matrix:shape $b)))
                  ((Or $a $b) (and (matrix:shape $a) (matrix:shape $b)))
                  ($_bad False)))))
       False))

; The parameter order is first occurrence. Compare variables by identity,
; without unifying them or using their printed names.
(= (matrix:parameters $t $seen)
   (case (get-metatype $t)
     ((Variable (if (matrix:has $t $seen) $seen (matrix:append $seen ($t))))
      (Expression (matrix:parameters-in $t $seen))
      ($_other $seen))))
(= (matrix:parameters-in $xs $seen)
   (if (== $xs ()) $seen
       (let* ((($x $rest) (decons-atom $xs))
              ($next (matrix:parameters $x $seen)))
          (matrix:parameters-in $rest $next))))
(= (matrix:close $x)
   (case (get-metatype $x)
     ((Variable cx:parameter)
      (Expression (matrix:close-list $x))
      ($_other $x))))
(= (matrix:close-list $xs)
   (if (== $xs ()) ()
       (let ($x $more) (decons-atom $xs)
          (let* (($head (matrix:close $x)) ($tail (matrix:close-list $more)))
            (cons-atom $head $tail)))))
(= (matrix:reverse $xs)
   (foldl-atom $xs () $out $x (cons-atom $x $out)))
(= (matrix:nonempty $xs)
   (and (== (get-metatype $xs) Expression) (not (== $xs ()))))
(= (matrix:tag $xs $tag)
   (if (matrix:nonempty $xs) (== (car-atom $xs) $tag) False))
