!(import-as! &self clause-check check)
!(import-as! &self superposition sp)
!(import-as! &self clauses cl)
!(import! &self clauses (eq))

; Enumerate literal occurrences, retaining the order of the remainder.
; The second index of a unary inference addresses that remainder.
(= (gc:pick $xs) (gc:walk $xs () 0))
(= (gc:walk $xs $rev $i)
   (if (== $xs ()) (fail)
       (let ($x $tail) (decons-atom $xs)
         (amb (Pick $i $x (sp:prepend $rev $tail))
              (gc:walk $tail (cons-atom $x $rev) (+ $i 1))))))

(= (gc:resolve $a $left $b $right)
   (let* (((Pick $i (Pos $p) $xs) (gc:pick $left))
          ((Pick $j (Neg $q) $ys) (gc:pick $right)))
     (unify $p $q
       (Line (Resolve $a $i $b $j) (scope:generalize (cl:append $xs $ys))) (fail))))

(= (gc:source (eq $l $r))
   (amb (Use forward $l $r) (Use backward $r $l)))

; Keep ordering policy separate from the proof instructions. Replaying a
; decreasing inference requires checking the comparison on the instance.
(= (gc:allow either $sig $l $r) True)
; Check the forbidden direction on the unified terms. Two non-ground
; sides can be incomparable, even when every ground instance is ordered.
(= (gc:allow decreasing (Finite $sig) $l $r) (gc:allow decreasing $sig $l $r))
(= (gc:allow decreasing (Signature $fs $ps) $l $r)
    (not (or (== $l $r) (cl:greater $fs $r $l))))

(= (gc:super $order $sig $a $left $b $right)
  (let* (((Pick $i (Pos $equation) $xs) (gc:pick $left))
         ((Use $direction $l $r) (gc:source $equation)))
    (if (cl:variable $l) (fail)
      (let* (((Pick $j ($sg $p) $ys) (gc:pick $right))
             ((At $path $term $plug) (sp:positions $p)))
        (unify $l $term
          (if (gc:allow $order $sig $l $r)
            (let* (($q ($plug $r))
                   ($next (cons-atom (quote ($sg $q)) (cl:append $xs $ys))))
              (Line (Super $order $a $i $direction $b $j $path) (scope:generalize $next)))
            (fail))
          (fail))))))

(= (gc:binary $order $sig $a $xs $b $ys)
   (let* (($p (scope:fresh $xs)) ($q (scope:fresh $ys)))
      (amb (gc:resolve $a $p $b $q)
           (if (== $order resolution) (fail)
               (gc:super (if (== $order rewriting) decreasing $order) $sig $a $p $b $q)))))

(= (gc:factor $a $c)
   (let* (((Pick $i $l $xs) (gc:pick $c))
          ((Pick $j $m $ys) (gc:pick $xs)))
      (unify $l $m (Line (Factor $a $i $j) (scope:generalize (cons-atom $l $ys))) (fail))))

(= (gc:delete $a $c)
   (let (Pick $i (Neg (eq $s $t)) $xs) (gc:pick $c)
     (unify $s $t (Line (Delete $a $i) (scope:generalize $xs)) (fail))))

(= (gc:merge $a $c)
   (let* (((Pick $i (Pos $p) $xs) (gc:pick $c))
          ((Pick $j (Pos $q) $ys) (gc:pick $xs))
          ((Use $dir $l $r) (gc:source $p))
          ((Use $side $x $y) (gc:source $q)))
     (unify $l $x
       (let* (($first (quote (Neg (eq $r $y)))) ($second (quote (Pos (eq $x $y))))
              ($row (cons-atom $first (cons-atom $second $ys))))
         (Line (Merge $a $i $dir $j $side) (scope:generalize $row)))
       (fail))))

; Over finite structures, propose every way to read one side as F[G]
; with the other side a variable that occurs in G alone.
(= (gc:cut $t $g $h)
   (amb (unify $t $g (Cut $h (())) (fail))
        (if (== (get-metatype $t) Expression)
          (let* ((($f $args) (decons-atom $t)) ((Cut $new $paths) (gc:cuts $args 1 $g $h)))
            (Cut (cons-atom $f $new) $paths))
          (Cut $t ()))))
(= (gc:cuts $xs $i $g $h)
   (if (== $xs ()) (Cut () ())
     (let* ((($x $tail) (decons-atom $xs))
            ((Cut $y $here) (gc:cut $x $g $h)) ((Cut $ys $later) (gc:cuts $tail (+ $i 1) $g $h)))
       (Cut (cons-atom $y $ys)
            (cl:append (map-atom $here $p (cons-atom $i $p)) $later)))))
(= (gc:rotate (Signature $fs $ps) $a $c) (fail))
(= (gc:rotate (Finite $sig) $a $c)
   (case $c
     ((((Pos $equation))
        (let* (((Use $dir $t $x) (gc:source $equation))
               ((Cut $f $paths) (if (cl:variable $x) (gc:cut $t $g $h) (fail))))
          (if (or (cl:variable $f) (cl:variable $g)) (fail)
            (Line (Rotate $a $dir $paths) (scope:generalize (check:turn $x $f $g $h))))))
      ($other (fail)))))

(= (gc:unary $order $theory $a $xs)
   (let $p (scope:fresh $xs)
     (amb (gc:factor $a $p) (gc:rotate $theory $a $p)
          (if (== $order resolution) (fail) (amb (gc:delete $a $p) (gc:merge $a $p))))))
