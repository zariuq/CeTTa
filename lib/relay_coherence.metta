; Finite coherent transformations. The jth input basis vector has one
; column of (Path output record real imaginary). All amplitudes have
; the same positive integer denominator. Repeated paths with the same
; output and record interfere. Different record names are orthogonal.
;
; Columns are data: pass them quoted. No observer turns a failed bound
; into a distribution by renormalizing it.

(= (qc:integer $x)
   (if (== (get-metatype $x) Grounded)
      (if (== (type:infer $x) (Typed Number))
          (and (== (- $x $x) 0) (== (// $x 1) $x))
          False)
      False))
(= (qc:path $p)
   (case $p
     (((Path $out $record $x $y)
        (and (and (== (get-metatype $out) Symbol) (== (get-metatype $record) Symbol))
             (and (qc:integer $x) (qc:integer $y))))
      ($else False))))
(= (qc:column $xs)
   (if (== (get-metatype $xs) Expression)
      (foldl-atom $xs True $ok $p (and $ok (qc:path $p)))
      False))
(= (qc:valid $d $columns)
   (if (and (qc:integer $d) (== (get-metatype $columns) Expression))
       (and (and (> $d 0) (not (== $columns ())))
            (foldl-atom $columns True $ok $col (and $ok (qc:column $col))))
       False))

(= (qc:dot $xs $ys)
   (foldl-atom $xs 0 $sum (Path $a $r $x $y)
     (foldl-atom $ys $sum $total (Path $b $s $u $v)
       (if (and (== $a $b) (== $r $s))
           (+ $total (+ (* $x $u) (* $y $v)))
           $total))))

; The real columns of V applied to e_j and i e_j. Realification is
; essential: matching only the real parts of complex inner products
; would miss interference between columns with a relative phase.
(= (qc:rotate $col)
   (map-atom $col (Path $out $r $x $y) (Path $out $r (- 0 $y) $x)))
(= (qc:reverse $xs) (foldl-atom $xs () $acc $x (cons-atom $x $acc)))
(= (qc:real $columns)
   (foldl-atom (qc:reverse $columns)
      (map-atom $columns $u (qc:rotate $u))
      $acc $col (cons-atom $col $acc)))
(= (qc:number $xs)
   (let (At $end $items)
      (foldl-atom $xs (At 0 ()) (At $i $acc) $x
        (At (+ 1 $i) (cons-atom (Slot $i $x) $acc)))
      (qc:reverse $items)))

; The matrix of D^2 I - V^* V, without the common denominator.
(= (qc:margin $d $columns)
   (let $cols (qc:number (qc:real $columns))
     (map-atom $cols (Slot $i $u)
        (map-atom $cols (Slot $j $v)
          (- (if (== $i $j) (* $d $d) 0) (qc:dot $u $v))))))

; A zero diagonal of a positive semidefinite matrix requires an
; entirely zero row. At a positive pivot a, clear the border by
; replacing each entry c by a*c - column_i*row_j.
(= (qc:reduce-row $a $left $border $row)
   (if (== $row ()) ()
      (let* ((($b $bs) (decons-atom $border))
             (($c $cs) (decons-atom $row)))
        (cons-atom (- (* $a $c) (* $left $b))
                   (qc:reduce-row $a $left $bs $cs)))))
(= (qc:reduce $a $border $rows)
   (map-atom $rows $row
     (let ($x $tail) (decons-atom $row)
        (qc:reduce-row $a $x $border $tail))))

(= (qc:positive $rows $i)
   (if (== $rows ()) Admissible
      (let* ((($top $rest) (decons-atom $rows))
             (($a $border) (decons-atom $top)))
        (if (< $a 0) (Excess $i $a)
          (if (== $a 0)
             (if (foldl-atom $border True $ok $b (and $ok (== $b 0)))
                 (qc:positive (map-atom $rest $row (cdr-atom $row)) (+ 1 $i))
                 (CoupledZero $i))
             (qc:positive (qc:reduce $a $border $rest) (+ 1 $i)))))))
(= (qc:check $d $columns)
   (if (qc:valid $d $columns) (qc:positive (qc:margin $d $columns) 0) Malformed))

; For an individual input basis state this is its success mass.
; The value is not a licence: the whole family must pass qc:check.
(= (qc:basis $d $column)
   (if (qc:valid $d (cons-atom $column ()))
       (Ratio (qc:dot $column $column) (* $d $d))
       Malformed))
