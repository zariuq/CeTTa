!(import! &self relay_clauses)

; A proof is a chronological sequence of (Line instruction clause).
; Operand numbers address earlier clauses, including the inputs.
; Replay uses addresses, not the functions which discovered the holes.
(= (check:at $xs $i)
   (if (cl:arity $i)
      (if (< $i (size-atom $xs)) (index-atom $xs $i) (fail)) (fail)))
(= (check:drop $xs $i)
   (if (== $xs ()) (fail)
      (let ($x $tail) (decons-atom $xs)
        (if (== $i 0) $tail (cons-atom $x (check:drop $tail (- $i 1)))))))
(= (check:split $xs $i)
   (let $item (check:at $xs $i) (Split $item (check:drop $xs $i))))
(= (check:parent $history $i)
   (let $p (check:at $history $i) (scope:fresh $p)))

; Follow a nonempty argument path. Step zero is the predicate or
; function name and cannot license a rewrite.
(= (check:at-path $p $path)
   (if (== $path ()) $p
     (let ($i $next) (decons-atom $path)
       (if (and (cl:sequence $p) (not (== $i 0)))
           (check:at-path (check:at $p $i) $next) (fail)))))

(= (check:resolve $c $i $d $j)
   (let* (((Split (Pos $p) $cs) (check:split $c $i))
          ((Split (Neg $q) $ds) (check:split $d $j)))
     (unify $p $q (cl:append $cs $ds) (fail))))
(= (check:factor $c $i $j)
   (let* (((Split $lit $cs) (check:split $c $i))
          ((Split $other $ds) (check:split $cs $j)))
     (unify $lit $other (cons-atom $lit $ds) (fail))))
(= (check:delete $c $i)
   (let (Split (Neg (eq $l $r)) $rest) (check:split $c $i)
      (unify $l $r $rest (fail))))

; Equality factoring removes the first equation and keeps the second,
; after unifying the indicated sides. j addresses the remainder.
(= (check:eq-factor $c $i $dir $j $side)
   (let* (((Split (Pos (eq $a $b)) $cs) (check:split $c $i))
          ((Split (Pos (eq $f $g)) $ds) (check:split $cs $j))
          ((Sides $x $y) (cl:orient $dir $a $b))
          ((Sides $u $v) (cl:orient $side $f $g)))
     (unify $x $u
        (cons-atom (quote (Neg (eq $y $v))) (cons-atom (quote (Pos (eq $u $v))) $ds))
        (fail))))

; Unrestricted paramodulation and ordered source orientation are
; different instructions. The latter is checked after unification.
(= (check:oriented $order $sig $left $right)
   (case $order
     ((either True)
      (decreasing (if (== $left $right) False (not (cl:greater $sig $right $left))))
      ($bad False))))

(= (check:super $sig $order $from $i $dir $into $j $path)
   (if (and (cl:sequence $path) (not (== $path ())))
     (let* (((Split (Pos (eq $a $b)) $cs) (check:split $from $i))
            ((Sides $left $right) (cl:orient $dir $a $b))
            ((Split ($sign $p) $ds) (check:split $into $j))
            ($old (check:at-path $p $path)))
       (if (or (cl:variable $old) (cl:variable $left)) (fail)
         (unify $left $old
           (if (check:oriented $order $sig $left $right)
             (let (Ok $new) (sp:edit $p $path $left $right)
                (cons-atom (quote ($sign $new)) (cl:append $cs $ds)))
             (fail))
           (fail))))
     (fail)))

(= (check:read (Signature $fs $ps) $history $rule)
   (case $rule
     (((Resolve $a $i $b $j)
        (check:resolve (check:parent $history $a) $i (check:parent $history $b) $j))
      ((Factor $a $i $j)
        (check:factor (check:parent $history $a) $i $j))
      ((Delete $a $i)
        (check:delete (check:parent $history $a) $i))
      ((Merge $a $i $dir $j $side)
        (check:eq-factor (check:parent $history $a) $i $dir $j $side))
      ((Super $order $a $i $dir $b $j $path)
        (check:super $fs $order (check:parent $history $a) $i $dir
                     (check:parent $history $b) $j $path))
      ($unknown (fail)))))

(= (check:accepts $sig $history $line)
   (case $line
     (((Line $rule $claim)
        (== 1 (count (reify
          (let $child (check:read $sig $history $rule)
             (if (== (scope:generalize $child) $claim) proved (fail)))))))
      ($bad False))))

(= (check:append $sig $history $line)
   (if (check:accepts $sig $history $line)
       (let (Line $rule $result) $line
           (cl:append $history (cons-atom $result ())))
       Invalid))

(= (check:trace $sig $history $lines)
  (if (== $lines ()) $history
    (let* ((($first $rest) (decons-atom $lines))
           ($next (check:append $sig $history $first)))
      (if (== $next Invalid) Invalid (check:trace $sig $next $rest)))))

(= (check:valid-input $sig $cs)
   (if (and (cl:signature $sig) (cl:sequence $cs))
       (foldl-atom $cs True $ok $c (and $ok (cl:formed $sig $c))) False))

(= (check:refutation $sig $inputs $rows)
   (if (and (check:valid-input $sig $inputs) (and (cl:sequence $rows) (sp:closed $rows)))
     (let $result (check:trace $sig (cl:pack $inputs) $rows)
        (if (== $result Invalid) Rejected
          (if (foldl-atom $result False $found $clause
                (or $found (== $clause (Contextual 0 ())))) Accepted Incomplete)))
     Malformed))
