; A finite screen for the unary class language in relay_sets.
; All parameters to set:screen are closed views at the same depth.
; A hit is not a joint witness, even for an intersection.
!(import! &self relay_perspectives)

(= (set:fits-stage $v $n)
   (if (set:shadow? $v) (== $n (index-atom $v 1)) False))
(= (set:screenable $q $n)
   (case $q
     ((All True) (Self True)
      ((Is $p) (set:fits-stage $p $n))
      ((Inside $p) (set:fits-stage $p $n))
      ((Contains $p) (set:fits-stage $p $n))
      ((Both $p $r) (and (set:screenable $p $n) (set:screenable $r $n)))
      ((Either $p $r) (and (set:screenable $p $n) (set:screenable $r $n)))
      ($else False))))
(= (set:screen-in $x $y $d)
    (ev:has (set:children $y) (set:project $x (- $d 1))))
(= (set:screen-test $x $q $n)
   (case $q
     ((All True)
      (Self (set:screen-in $x $x $n))
      ((Is $p) (== $p $x))
      ((Inside $p) (set:screen-in $x $p $n))
      ((Contains $p) (set:screen-in $p $x $n))
      ((Both $p $r) (and (set:screen-test $x $p $n) (set:screen-test $x $r $n)))
      ((Either $p $r) (or (set:screen-test $x $p $n) (set:screen-test $x $r $n))))))
(= (set:screen $x $q)
   (if (and (set:shadow? $x) (set:closed $q))
      (let (Shadow $d $ts) $x
        (if (set:screenable $q $d)
          (if (== $d 0) (Open 0)
             (if (set:screen-test $x $q $d) (Open $d) (Excluded $d)))
          (Outside stage-test)))
      (Invalid observation)))

; A fixed class with finite parameters can also be applied to an
; indefinitely presented argument, without revealing the parameters'
; deeper structure in the finite answer.
(= (set:stage-test $q $d)
   (case $q
     ((All All) (Self Self)
      ((Is $p) (Is (set:observe $p $d)))
      ((Inside $p) (Inside (set:observe $p $d)))
      ((Contains $p) (Contains (set:observe $p $d)))
      ((Both $p $r) (Both (set:stage-test $p $d) (set:stage-test $r $d)))
      ((Either $p $r) (Either (set:stage-test $p $d) (set:stage-test $r $d))))))
(= (set:screen-class $view $class)
   (if (and (set:shadow? $view) (set:closed $class))
     (case $class
       (((CompactClass $q)
         (if (set:positive $q)
             (set:screen $view (set:stage-test $q (index-atom $view 1)))
             (Outside compact comprehension)))
        ($other (Outside compact comprehension))))
     (Invalid observation)))

(= (set:stages $source $q $previous $d)
   (let $next (set:observe $source $d)
      (if (set:shadow? $next)
         (if (if (== $d 0) True (== $previous (set:project $next (- $d 1))))
           (case (set:screen-class $next $q)
              (((Open $n) (amb (Open $n) (set:stages $source $q $next (+ $d 1))))
               ($terminal $terminal)))
           (IncompatibleStage $d))
         (UnavailableStage $d $next))))
(= (set:investigate-class $source $class)
    (search (set:stages $source $class Initial 0)))
