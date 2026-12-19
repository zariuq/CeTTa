; Deep unify coverage — repeated vars, nested patterns
!(assertEqual (unify ($x $x) (a a) same diff) same)
!(assertEqual (unify ($x $x) (a b) same diff) diff)
!(assertEqual (unify (f (g $x)) (f (g 42)) $x fail) 42)
!(assertEqual (unify (f $x $y $x) (f a b a) (ok $x $y) fail) (ok a b))
!(assertEqual (unify (f $x $y $x) (f a b c) ok fail) fail)

; Substitution into a proof DAG with shared premises. Each derived fact
; depends on earlier facts, independently of the order of the equations.
!(assertEqual
  (unify (proof $a $b $c $d $e $f $g $h $i $j $k $l $m $n $o $p $q $r)
         (proof source (step $a) (step $b) (step $c) (step $d) (step $e)
                (step $f) (step $g) (step $h) (step $i) (step $j) (step $k)
                (step $l) (step $m) (step $n) (step $o) (step $p) (join $q $b))
         (unify $r (join $q (step source)) proved wrong) failed)
  proved)
!(assertEqual
  (unify (proof $a $b $c $d $e $f $g $h $i $j $k $l $m $n $o $p $q $r)
         (proof (step $r) (step $a) (step $b) (step $c) (step $d) (step $e)
                (step $f) (step $g) (step $h) (step $i) (step $j) (step $k)
                (step $l) (step $m) (step $n) (step $o) (step $p) (join $q $b))
         proved circular)
  circular)
