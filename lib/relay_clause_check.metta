!(import-as! &self clauses cl)
!(import! &self clauses (eq))
!(import-as! &self superposition sp)

; A proof is a chronological sequence of (Line instruction clause).
; Operand numbers address earlier clauses, including the inputs.
; Replay uses addresses, not the functions which discovered the holes.
(= (check:has $xs $i) (if (cl:arity $i) (< $i (size-atom $xs)) False))
(= (check:at $xs $i) (if (check:has $xs $i) (index-atom $xs $i) (fail)))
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

; A theory is a signature, for all its structures, or (Finite SIGNATURE).
; A map of a finite carrier with a left inverse is a permutation: from
; F[G] = x follows G[x:=F] = x, where F and G are unary polynomials and
; the other variables are parameters. The paths name the places of G in
; the left side; they are unified, so one equation yields its instances.
(= (check:symbols $theory)
   (case $theory (((Finite $sig) $sig) ($sig $sig))))
(= (check:cut $t $paths $g $h)
   (if (== $paths ()) $t
     (let* ((($path $rest) (decons-atom $paths)) ($old (check:at-path $t $path)))
       (unify $old $g
         (let (Ok $new) (sp:edit $t $path $g $h) (check:cut $new $rest $g $h))
         (fail)))))
(= (check:turn $x $f $g $h)
   (if (and (and (cl:variable $x) (cl:variable $h))
            (== 0 (+ (cl:occurs $x $f) (cl:occurs $h $g))))
     (unify $x $f (quote ((Pos (eq $g $h)))) (fail)) (fail)))
(= (check:rotate $c $dir $paths)
   (let* ((((Pos (eq $l $r))) $c) ((Sides $t $x) (cl:orient $dir $l $r))
          ($f (check:cut $t $paths $g $h)))
     (check:turn $x $f $g $h)))

(= (check:parents $rule)
   (case $rule
     (((Resolve $a $i $b $j) ($a $b))
      ((Rotate $a $dir $paths) ($a))
      ((Factor $a $i $j) ($a))
      ((Delete $a $i) ($a))
      ((Merge $a $i $dir $j $side) ($a))
      ((Super $order $a $i $dir $b $j $path) ($a $b))
      ($unknown (fail)))))

; The same local inference can return its child alone or let the caller
; close the instantiated premises and child together, in this fresh frame.
(= (check:infer (Finite $sig) $rule $parents)
   (case $rule
     (((Rotate $a $dir $paths)
        (check:rotate (index-atom $parents 0) $dir $paths))
      ($other (check:infer $sig $rule $parents)))))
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

; A unit equation is a law when one side is larger in every instance; it
; rewrites from that side.
(= (check:law $sig $claim)
   (case (scope:fresh $claim)
     ((((Pos (eq $l $r)))
        (let (Signature $fs $ps) (check:symbols $sig)
          (if (cl:greater $fs $l $r) (scope:generalize (Turn forward $l $r))
            (if (cl:greater $fs $r $l) (scope:generalize (Turn backward $r $l)) None))))
      ($other None))))

; Numbers stand for the variables of a rewritten term: laws match them
; and cannot decide them.
(= (check:top $laws $t)
   (if (== $laws ()) None
     (let* ((($law $rest) (decons-atom $laws)) ((Turn $dir $l $r) (scope:fresh $law)))
       (unify $l $t (Next $r) (check:top $rest $t)))))
(= (check:normal $laws $t)
   (let $u (if (== (get-metatype $t) Expression)
             (let ($f $args) (decons-atom $t)
               (cons-atom $f (map-atom $args $a (check:normal $laws $a)))) $t)
     (case (check:top $laws $u)
       ((None $u) ((Next $r) (check:normal $laws $r))))))
(= (check:joins $laws (Contextual $n $body))
   (case (cons-atom ctx (cons-atom (Contextual $n $body) (range-atom 0 $n)))
     ((((Pos (eq $l $r))) (== (check:normal $laws $l) (check:normal $laws $r)))
      ($other False))))

; The terms got from t by one use of l = r at a place that is not a
; variable. The use may specialize t.
(= (check:meet $t $l $r)
   (if (cl:variable $t) (fail)
     (amb (unify $t $l $r (fail))
       (if (== (get-metatype $t) Expression)
         (let ($f $args) (decons-atom $t) (cons-atom $f (check:meet-in $args $l $r))) (fail)))))
(= (check:meet-in $xs $l $r)
   (if (== $xs ()) (fail)
     (let ($x $rest) (decons-atom $xs)
       (amb (cons-atom (check:meet $x $l $r) $rest)
            (cons-atom $x (check:meet-in $rest $l $r))))))
; Laws give unique normal forms when any two that meet in one term lead
; to a common term again.
(= (check:confluent $laws)
   (== 0 (count (reify
     (let* (((Turn $d $l $r) (scope:fresh (superpose $laws)))
            ((Turn $e $s $t) (scope:fresh (superpose $laws)))
            ($u (check:meet $s $l $r)))
       (if (check:joins $laws (scope:generalize (quote ((Pos (eq $u $t))))))
         (fail) apart))))))

; The laws at addresses LIVE of a derivation decide its inputs: they follow
; from the inputs, the inputs hold for them, and normal forms are unique.
(= (check:decides $sig $inputs $lines $live)
   (if (check:valid-input $sig $inputs)
     (let $history (check:trace $sig (cl:pack $inputs) $lines)
       (if (== $history Invalid) (Rejected derivation)
         (let $laws (map-atom $live $i
                      (if (check:has $history $i) (check:law $sig (index-atom $history $i)) None))
           (if (foldl-atom $laws False $bad $law (or $bad (== $law None))) (Rejected order)
             (if (foldl-atom (cl:pack $inputs) True $ok $claim
                   (if $ok (check:joins $laws $claim) False))
               (if (check:confluent $laws) (Laws $laws) (Rejected confluence))
               (Rejected inputs))))))
     (Rejected source)))

(= (check:formed-rows $sig $cs)
   (if (cl:sequence $cs)
       (foldl-atom $cs True $ok $c (and $ok (cl:formed $sig $c))) False))
(= (check:valid-input $sig $cs)
   (if (cl:signature $sig) (check:formed-rows $sig $cs) False))

(= (check:refutation $theory $inputs $rows)
   (if (and (check:valid-input (check:symbols $theory) $inputs)
            (and (cl:sequence $rows) (sp:closed $rows)))
     (let $result (check:trace $theory (cl:pack $inputs) $rows)
        (if (== $result Invalid) Rejected
          (if (foldl-atom $result False $found $clause
                (or $found (== $clause (Contextual 0 ())))) Accepted Incomplete)))
     Malformed))
