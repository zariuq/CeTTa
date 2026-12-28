; The kernel's equality of levels against their values: two levels are equal exactly if they
; have the same value for all values of the parameters. The parameters take the values 0 to
; 4, and no level here adds more than 2.
!(import! &self "lean_kernel_writer.metta")
!(start)

; The value of a level when parameter N has the value at N in VS.
(= (value $vs $l)
   (case $l
     ((Zero 0)
      ((Succ $a) (+ (value $vs $a) 1))
      ((Max $a $b) (let* (($x (value $vs $a)) ($y (value $vs $b))) (if (< $x $y) $y $x)))
      ((IMax $a $b)
       (let* (($x (value $vs $a)) ($y (value $vs $b))) (if (== $y 0) 0 (if (< $x $y) $y $x))))
      ((Param $n) (index-atom $vs $n)))))

(= (assignments)
   ((0 0) (0 1) (0 2) (0 3) (0 4) (1 0) (1 1) (1 2) (1 3) (1 4) (2 0) (2 1) (2 2) (2 3) (2 4)
    (3 0) (3 1) (3 2) (3 3) (3 4) (4 0) (4 1) (4 2) (4 3) (4 4)))

(= (same-value $a $b $all)
   (case $all
     ((() true)
      ((cons $vs $more) (if (== (value $vs $a) (value $vs $b)) (same-value $a $b $more) false)))))

; What the kernel says of two levels, as the sorts of a step.
(= (kernel-says $a $b) (if (== (collapse (kernel:hear (Step (Sort $a $b)))) ()) false true))

(= (u) (Param 0))
(= (v) (Param 1))
(= (levels)
   (Zero (Succ Zero) (Succ (Succ Zero)) (Param 0) (Succ (Param 0)) (Succ (Succ (Param 0))) (Param 1)
    (Max (Param 0) (Param 1)) (Max (Param 1) (Param 0)) (Max (Param 0) (Succ (Param 1)))
    (Succ (Max (Param 0) (Param 1))) (Max (Succ (Param 0)) (Succ (Param 1))) (Max (Param 0) Zero)
    (Max (Param 0) (Succ Zero)) (Max (Succ (Param 0)) (Succ Zero)) (Max (Succ (Param 0)) (Succ (Succ Zero)))
    (IMax (Param 0) (Param 1)) (IMax (Param 1) (Param 0)) (IMax (Param 0) (Param 0)) (IMax (Param 0) Zero)
    (IMax (Succ Zero) (Param 0)) (IMax (Succ (Succ Zero)) (Param 0)) (IMax Zero (Param 0))
    (IMax (Param 0) (Succ (Param 1))) (Succ (IMax (Param 0) (Param 1)))
    (IMax (Succ (Param 0)) (Param 1)) (IMax (Succ (Param 0)) (Param 0))
    (Max (IMax (Param 0) (Param 1)) (Param 1)) (Max (IMax (Param 0) (Param 1)) (Param 0))
    (Max (IMax (Param 1) (Param 0)) (IMax (Param 0) (Param 1))) (Max (Param 0) (Max (Param 1) (Param 0)))
    (IMax (Param 0) (Max (Param 0) (Param 1))) (IMax (Param 0) (IMax (Param 1) (Param 0)))
    (IMax (IMax (Param 0) (Param 1)) (Param 1)) (IMax (Max (Param 0) (Param 1)) (Param 1))
    (Max (Succ (Param 0)) (Param 0)) (Max (Max (Succ Zero) (Param 0)) (Param 1))
    (Succ (Max (Param 0) Zero)) (Max (Param 0) (Succ (Succ Zero)))))

; All pairs with one level on the left.
(= (wrong-with $a $bs)
   (case $bs
     ((() ())
      ((cons $b $more)
       (let* (($rest (wrong-with $a $more))
              ($right (== (kernel-says $a $b) (same-value $a $b (assignments)))))
         (if $right $rest (cons (Pair $a $b) $rest)))))))
(= (wrong-pairs $as)
   (case $as
     ((() ())
      ((cons $a $more)
       (let* (($first (wrong-with $a (levels))) ($rest (wrong-pairs $more))) (kernel:append $first $rest))))))

(= (pairs-right) (let $wrong (wrong-pairs (levels)) (if (== $wrong ()) true (let $_ (println! (Wrong-levels $wrong)) false))))
!(holds "equal levels have equal values, and the other way round, for all pairs" (collapse (pairs-right)))

; Three parameters, where the cases have to be followed to the end.
!(holds "a maximum of three"
  (collapse (kernel-says (Max (Param 0) (Max (Param 1) (Param 2))) (Max (Max (Param 2) (Param 1)) (Param 0)))))
!(holds "a product of products"
  (collapse (kernel-says (IMax (Param 0) (IMax (Param 1) (Param 2))) (IMax (Max (Param 0) (Param 1)) (Param 2)))))
!(answers "a product whose end is another one"
  (collapse (kernel-says (IMax (Param 0) (IMax (Param 1) (Param 2))) (IMax (Max (Param 0) (Param 2)) (Param 1)))) false)

; Compare maxima before assigning signs. This sufficient condition
; forgets order and duplicate summands, including in the arguments of
; imax. The guard of imax remains in its original position.
(= (guarded $r) (IMax (Max (Param 0) (Param 1)) $r))
(= (guarded-left) (guarded (Max (Param 2) (Param 3))))
(= (reordered) (IMax (Max (Param 1) (Param 0)) (Max (Param 3) (Max (Param 2) (Param 3)))))
(= (outer $l) (Succ (IMax $l (Param 4))))
(= (joined $l) (outer (Max (Param 2) (Max $l (Param 2)))))
!(holds "nested maxima with reorderings and repetitions"
  (collapse (kernel:same-joins (joined (guarded-left)) (outer (Max (reordered) (Param 2))))))
!(holds "the same equality as a sort step"
  (collapse (kernel-says (joined (guarded-left)) (outer (Max (reordered) (Param 2))))))
(= (unequal $title $a $b $vs)
   (holds $title
     (collapse
       (let* ((false (== (value $vs $a) (value $vs $b)))
              (false (kernel:same-joins $a $b)) (false (kernel-says $a $b))) true))))
!(unequal "a missing left summand" (joined (guarded-left)) (outer (Param 2)) (4 0 0 1 1))
!(unequal "a missing right summand" (outer (Param 2)) (joined (guarded-left)) (4 0 0 1 1))
!(unequal "a changed inner guard" (joined (guarded-left)) (joined (guarded (Param 2))) (4 0 0 1 1))
!(unequal "a changed outer guard" (joined (guarded-left)) (Succ (IMax (Max (Param 2) (guarded-left)) (Param 2))) (4 0 0 1 1))
!(unequal "imax is ordered" (IMax (u) (v)) (IMax (v) (u)) (4 0))
!(answers "a guard can hide a difference in the left operand"
  (collapse (kernel:same-joins (IMax (u) (v)) (IMax (Max (v) (u)) (v)))) false)
!(holds "the general comparison still detects that equality"
  (collapse (kernel-says (IMax (u) (v)) (IMax (Max (v) (u)) (v)))))
; Before comparing the whole maximum, test its summands in isolation.
; The extra constant introduced by Succ can mask a boundary error here.
!(answers "one is at most an arbitrary parameter plus one"
  (collapse (kernel:do (AtLeast () (Atom Constant 1)) (Atom 0 1))) true)
!(answers "two need not be at most an arbitrary parameter plus one"
  (collapse (kernel:do (AtLeast () (Atom Constant 2)) (Atom 0 1))) false)
!(answers "two is at most a positive parameter plus one"
  (collapse (kernel:do (AtLeast ((Sign 0 true)) (Atom Constant 2)) (Atom 0 1))) true)
!(summary levels)
