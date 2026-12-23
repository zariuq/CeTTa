; Scoped substitution and structural unification used by logic queries
; and by the formation of implicit sort arguments.
; ---- substitution & dereferencing ----
; Substitution is an LCons list of (Bind ID TERM)
(= (logic:lookup-var $id LNil) none)
(= (logic:lookup-var $id (LCons (Bind $k $v) $rest))
   (if (== $id $k) (some $v) (logic:lookup-var $id $rest)))

(= (logic:deref $subst $t)
   (case $t
     (((LVar $id $lvl)
       (case (logic:lookup-var $id $subst)
         (((some $v) (logic:deref $subst $v))
          (none (LVar $id $lvl)))))
      ($other $other))))

; Logic terms and implicit sort arguments use the same binder conventions
; as notation, including the two different scopes of a substitution.
(= (logic:open-bvar $k $arg $t) (gslt:edit-pattern (SubstituteIndex $arg) $k $t))
(= (logic:walk-deep $subst $t) (gslt:edit-pattern (WalkLogic $subst) 0 $t))
(= (logic:walk-deep-list $subst $xs) (gslt:edit-patterns (WalkLogic $subst) 0 $xs))

; Groundness and admissibility inspect exactly the same fields. A logic
; variable may depend on older eigenvariables. A de Bruijn index in its
; value must be bound inside that value. Depth counts those local slots,
; independently of the level at which a logic variable was introduced.
(= (logic:is-ground $subst $t)
   (case (logic:inspect Ground 0 $t $subst 0) ((Fail False) ((OkS $_ $_2) True))))
(= (logic:is-ground-list $subst $xs)
   (case (logic:inspect-list Ground 0 $xs $subst 0) ((Fail False) ((OkS $_ $_2) True))))
(= (logic:check-bind $id $lvl $t $subst $next)
   (logic:inspect (Binding $id $lvl) 0 $t $subst $next))

; Lower unbound variables while threading the new bindings into later
; siblings, so an indirect reference cannot escape a fresh scope.
(= (logic:inspect $mode $depth $t $subst $next)
   (let $d (logic:deref $subst $t)
     (case $d
       (((LVar $var $level)
         (case $mode
           ((Ground Fail)
            ((Binding $id $lvl)
             (if (== $id $var) Fail
                 (if (> $level $lvl)
                     (OkS (LCons (Bind $var (LVar $next $lvl)) $subst) (+ $next 1))
                     (OkS $subst $next)))))))
        ((Eigen $eid $level)
         (case $mode
           ((Ground (OkS $subst $next))
            ((Binding $_ $lvl) (if (> $level $lvl) Fail (OkS $subst $next))))))
        ((bvar $i)
         (if (or (== $mode Ground) (and (>= $i 0) (< $i $depth))) (OkS $subst $next) Fail))
        ((apply $l $args) (logic:inspect-list $mode $depth $args $subst $next))
        ((lambda $bn $b) (logic:inspect $mode (+ $depth 1) $b $subst $next))
        ((mlambda $k $bns $b) (logic:inspect $mode (+ $depth $k) $b $subst $next))
        ((subst $b $r) (logic:inspect-two $mode (+ $depth 1) $b $depth $r $subst $next))
        ((sort-pi $_2 $a $b) (logic:inspect-two $mode $depth $a (+ $depth 1) $b $subst $next))
        ((sort-arrow $a $b) (logic:inspect-two $mode $depth $a $depth $b $subst $next))
        ((coll $k $es $r) (logic:inspect-list $mode $depth $es $subst $next))
        ($other (OkS $subst $next))))))

(= (logic:inspect-two $mode $da $a $db $b $subst $next)
   (case (logic:inspect $mode $da $a $subst $next)
     (((OkS $s $n) (logic:inspect $mode $db $b $s $n)) (Fail Fail))))
(= (logic:inspect-list $mode $depth LNil $subst $next) (OkS $subst $next))
(= (logic:inspect-list $mode $depth (LCons $x $xs) $subst $next)
   (case (logic:inspect $mode $depth $x $subst $next)
     (((OkS $s $n) (logic:inspect-list $mode $depth $xs $s $n)) (Fail Fail))))

(= (logic:unify-two $a $b $x $y $subst $next)
   (case (logic:unify $a $x $subst $next)
     (((OkS $s $n) (logic:unify $b $y $s $n)) (Fail Fail))))

; ---- sound first-order + scoped unification ----
; Returns (OkS SUBST NEXTID) or Fail
(= (logic:unify $a $b $subst $next)
   (let ($da $db) ((logic:deref $subst $a) (logic:deref $subst $b))
     (if (== $da $db)
         (OkS $subst $next)
         (case (Pt $da $db)
           (((Pt (LVar $id1 $lvl1) (LVar $id2 $lvl2))
             (if (== $id1 $id2)
                 (OkS $subst $next)
                 (if (<= $lvl1 $lvl2)
                     (OkS (LCons (Bind $id2 (LVar $id1 $lvl1)) $subst) $next)
                     (OkS (LCons (Bind $id1 (LVar $id2 $lvl2)) $subst) $next))))
            ((Pt (LVar $id $lvl) $rhs)
             (case (logic:check-bind $id $lvl $rhs $subst $next)
               (((OkS $s1 $n1) (OkS (LCons (Bind $id $rhs) $s1) $n1))
                (Fail Fail))))
            ((Pt $lhs (LVar $id $lvl))
             (case (logic:check-bind $id $lvl $lhs $subst $next)
               (((OkS $s1 $n1) (OkS (LCons (Bind $id $lhs) $s1) $n1))
                (Fail Fail))))
            ((Pt (Eigen $e1 $l1) (Eigen $e2 $l2))
             (if (== $e1 $e2) (OkS $subst $next) Fail))
            ((Pt (apply $h1 $args1) (apply $h2 $args2))
             (if (== $h1 $h2) (logic:unify-list $args1 $args2 $subst $next) Fail))
            ((Pt (lambda $bn1 $b1) (lambda $bn2 $b2))
             (logic:unify $b1 $b2 $subst $next))
            ((Pt (mlambda $k1 $ns1 $b1) (mlambda $k2 $ns2 $b2))
             (if (== $k1 $k2) (logic:unify $b1 $b2 $subst $next) Fail))
            ((Pt (bvar $i1) (bvar $i2))
             (if (== $i1 $i2) (OkS $subst $next) Fail))
            ((Pt (subst $b1 $r1) (subst $b2 $r2))
             (logic:unify-two $b1 $r1 $b2 $r2 $subst $next))
            ((Pt (sort-pi $name1 $a1 $b1) (sort-pi $name2 $a2 $b2))
             (logic:unify-two $a1 $b1 $a2 $b2 $subst $next))
            ((Pt (sort-arrow $a1 $b1) (sort-arrow $a2 $b2))
             (logic:unify-two $a1 $b1 $a2 $b2 $subst $next))
            ($other Fail))))))

(= (logic:unify-list LNil LNil $subst $next) (OkS $subst $next))
(= (logic:unify-list LNil (LCons $y $ys) $subst $next) Fail)
(= (logic:unify-list (LCons $x $xs) LNil $subst $next) Fail)
(= (logic:unify-list (LCons $x $xs) (LCons $y $ys) $subst $next)
   (case (logic:unify $x $y $subst $next)
     (((OkS $s1 $n1) (logic:unify-list $xs $ys $s1 $n1))
      (Fail Fail))))
