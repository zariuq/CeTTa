; Universe levels, compared as maxima of guarded summands.
;
; (Summand GUARD BASE N) counts BASE plus N while every parameter in GUARD is positive, and
; zero otherwise. BASE is (From P) for a parameter P of the guard, which counts at least one
; there, or Fixed, which counts nothing. The form of a level lists its summands, without one
; that another covers; the empty list is zero. The guards are what imax needs, and no
; parameter is ever given a value.

; Is U at most V, whatever its parameters are? Are the two equal?
(= (level:at-most $u $v) (level:covers (level:form $v) (level:form $u)))
(= (level:same $u $v)
   (let* (($a (level:form $u)) ($b (level:form $v)))
     (and (level:covers $a $b) (level:covers $b $a))))

(= (level:form (lean:zero)) ())
(= (level:form (lean:param $p)) ((Summand ($p) (From $p) 0)))
(= (level:form (lean:succ $u))
   (level:join ((Summand () Fixed 1)) (level:raise (level:form $u))))
(= (level:form (lean:max $u $v)) (level:join (level:form $u) (level:form $v)))
; A summand of U counts in imax U V only where some summand of V does.
(= (level:form (lean:imax $u $v))
   (let* (($a (level:form $u)) ($b (level:form $v)))
     (level:join $b (level:restrict $a $b))))

(= (level:raise $xs)
   (if (== $xs ()) ()
       (let* ((($x $others) (decons-atom $xs)) ((Summand $g $base $n) $x)
              ($more (+ $n 1)) ($rest (level:raise $others)))
         (cons-atom (Summand $g $base $more) $rest))))

; Every summand of the first form under the guard of every summand of the second.
(= (level:restrict $xs $ys)
   (if (== $ys ()) ()
       (let* ((($y $others) (decons-atom $ys)) ((Summand $guard $_base $_n) $y)
              ($here (level:under $guard $xs)) ($rest (level:restrict $xs $others)))
         (append $here $rest))))
(= (level:under $guard $xs)
   (if (== $xs ()) ()
       (let* ((($x $others) (decons-atom $xs)) ((Summand $g $base $n) $x)
              ($both (unique-atom (append $g $guard))) ($rest (level:under $guard $others)))
         (cons-atom (Summand $both $base $n) $rest))))

; The maximum of two forms. A summand that another one covers adds nothing.
(= (level:join $xs $ys) (foldl-atom $ys $xs $kept $y (level:add $y $kept)))
(= (level:add $y $kept)
   (if (level:some $kept (|-> ($x) (level:covered $y $x))) $kept
       (cons-atom $y (filter-atom $kept $x (not (level:covered $x $y))))))

(= (level:covers $ys $xs)
   (level:every $xs (|-> ($x) (level:some $ys (|-> ($y) (level:covered $x $y))))))

; Is the first summand at most the second wherever it counts? There the second must count
; as well. A parameter grows without bound, so only the same one covers it.
(= (level:covered (Summand $g $a $m) (Summand $h $b $n))
   (if (level:within $h $g)
       (if (== $a Fixed)
           (let $least (if (== $b Fixed) $n (+ $n 1)) (<= $m $least))
           (if (== $a $b) (<= $m $n) false))
       false))

(= (level:within $xs $ys)
   (level:every $xs (|-> ($x) (level:some $ys (|-> ($y) (== $x $y))))))
(= (level:every $xs $f)
   (if (== $xs ()) true
       (if ($f (car-atom $xs)) (level:every (cdr-atom $xs) $f) false)))
(= (level:some $xs $f)
   (if (== $xs ()) false
       (if ($f (car-atom $xs)) true (level:some (cdr-atom $xs) $f))))
