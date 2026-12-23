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

; Search proposes positive-first resolvents. The proof calculus also
; permits negative-first, preserving the original residual order.
(= (check:resolve $c $i $d $j)
   (let* (((Split ($s $p) $cs) (check:split $c $i))
          ((Split ($t $q) $ds) (check:split $d $j)))
     (if (or (and (== $s Pos) (== $t Neg)) (and (== $s Neg) (== $t Pos)))
       (unify $p $q (cl:append $cs $ds) (fail))
       (fail))))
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
       ; The unrestricted logical rule allows a universal variable
       ; instantiated at this occurrence. Decreasing search does not.
       (if (and (not (== $order either)) (or (cl:variable $old) (cl:variable $left))) (fail)
         (unify $left $old
           (if (check:oriented $order $sig $left $right)
             (let (Ok $new) (sp:edit $p $path $left $right)
                (cons-atom (quote ($sign $new)) (cl:append $cs $ds)))
             (fail))
           (fail))))
     (fail)))

(= (check:parents $rule)
   (case $rule
     (((Resolve $a $i $b $j) ($a $b))
      ((Factor $a $i $j) ($a))
      ((Delete $a $i) ($a))
      ((Merge $a $i $dir $j $side) ($a))
      ((Super $order $a $i $dir $b $j $path) ($a $b))
      ($unknown (fail)))))

; The same local inference can return its child alone or let the caller
; close the instantiated premises and child together, in this fresh frame.
(= (check:infer (Signature $fs $ps) $rule $parents)
   (case $rule
     (((Resolve $a $i $b $j)
        (check:resolve (index-atom $parents 0) $i (index-atom $parents 1) $j))
      ((Factor $a $i $j)
        (check:factor (index-atom $parents 0) $i $j))
      ((Delete $a $i)
        (check:delete (index-atom $parents 0) $i))
      ((Merge $a $i $dir $j $side)
        (check:eq-factor (index-atom $parents 0) $i $dir $j $side))
      ((Super $order $a $i $dir $b $j $path)
        (check:super $fs $order (index-atom $parents 0) $i $dir
                     (index-atom $parents 1) $j $path))
      ($unknown (fail)))))

(= (check:read $sig $history $rule)
   (let $ids (check:parents $rule)
      (check:infer $sig $rule (map-atom $ids $i (check:parent $history $i)))))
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

(= (check:formed-rows $sig $cs)
   (if (cl:sequence $cs)
       (foldl-atom $cs True $ok $c (and $ok (cl:formed $sig $c))) False))
(= (check:valid-input $sig $cs)
   (if (cl:signature $sig) (check:formed-rows $sig $cs) False))

(= (check:refutation $sig $inputs $rows)
   (if (and (check:valid-input $sig $inputs) (and (cl:sequence $rows) (sp:closed $rows)))
     (let $result (check:trace $sig (cl:pack $inputs) $rows)
        (if (== $result Invalid) Rejected
          (if (foldl-atom $result False $found $clause
                (or $found (== $clause (Contextual 0 ())))) Accepted Incomplete)))
     Malformed))
