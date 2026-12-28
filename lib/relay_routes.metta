; A type of leaf positions for every field signature. Nullary operators
; and bound variables each supply one leaf. A nonempty node offers the
; sum of its children's routes, in declaration order. The two methods
; select first and last. They are proposals for the dependent checker.
!(import! &self derive)
!(import! &self family-equations (tel:bind tel:fresh tel:take tel:drop))
!(import! &self empty (Void))

(: Route (Inductive 2 (Pi A (Sort 0) (Pi B (Sort 0) (Sort 0)))
   (Constructors
     (GoLeft  (Pi A (Sort 0) (Pi B (Sort 0) (Pi x A (Route A B)))))
     (GoRight (Pi A (Sort 0) (Pi B (Sort 0) (Pi y B (Route A B))))))))
(: OnLeft (Definition
    (Pi A (Sort 0) (Pi B (Sort 0) (Pi r (Route A B) (Sort 0))))
    (fn A (fn B (fn r
      (IndG Route (Params A B) (fn z (Sort 0))
        (Cases (Case GoLeft (fn x Unit)) (Case GoRight (fn y Void)))
        (Indices) r))))))

(: disjoint (Definition
    (Pi A (Sort 0) (Pi B (Sort 0) (Pi x A (Pi y B
      (Pi p (Id (Route A B) (GoLeft A B x) (GoRight A B y)) Void)))))
    (fn A (fn B (fn x (fn y (fn p
      (J (Route A B) (GoLeft A B x)
         (fn z (Route A B) (fn h (Id (Route A B) (GoLeft A B x) z) (Ref OnLeft A B z)))
         () (GoRight A B y) p))))))))


(= (routes:at-bound $arg $locals $evidence)
   (let $body (foldl-atom $locals $arg $f $x (quote (App $f Unit)))
     (if $evidence (foldl-atom $locals $body $g $x (quote (App $g ()))) $body)))
(= (routes:tree $types)
   (case $types
     ((() Unit)
      (($T) $T)
      ($other (let* ((($A $rest) (decons-atom $other)) ($B (routes:tree $rest)))
                (quote (Route $A $B)))))))
(= (routes:pick $side $types $proofs)
   (case $types
     ((() ())
      (($T) (car-atom $proofs))
      ($other
       (let* ((($A $rest) (decons-atom $other))
              ($B (routes:tree $rest)) (($x $more) (decons-atom $proofs)))
         (if (== $side First) (quote (GoLeft $A $B $x))
           (let $y (routes:pick $side $rest $more) (quote (GoRight $A $B $y)))))))))
(= (routes:from-fields (Constructor $label $s $ports))
   (let* (($n (size-atom $ports))
          ($all (tel:fresh (* 2 $n))) ($vals (tel:take $all $n)) ($hs (tel:drop $all $n))
          ($types (map-atom $ports (Port $i $b $ls $t $ty)
                    (routes:at-bound (index-atom $vals $i) $ls False)))
          ($proofs (map-atom $ports (Port $i $b $ls $t $ty)
                     (routes:at-bound (index-atom $hs $i) $ls True)))
          ($op (tel:bind $vals 0 (routes:tree $types)))
          ($first (tel:bind $all 0 (routes:pick First $types $proofs)))
          ($last (tel:bind $all 0 (routes:pick Last $types $proofs))))
      (quote ((Action $label $op) (Method $label $first) (Method $label $last)))))

(= (routes:directions $name $cuts $root)
   (case (derive:fragment $name $cuts $root)
     (((Fragment $ss $ops)
        (let* (($rows (map-atom $ops $op (routes:from-fields $op)))
               ($fibres (map-atom $ss $s (quote (Fibre $s (Sort 0) 0 (fn T T)))))
               ($as (map-atom $rows $r (index-atom $r 0)))
               ($ls (map-atom $rows $r (index-atom $r 1)))
               ($rs (map-atom $rows $r (index-atom $r 2))))
          (quote (Directions (Model $fibres $as) $ls $rs))))
      ($bad $bad))))
