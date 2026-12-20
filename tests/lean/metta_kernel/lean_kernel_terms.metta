; Terms and replacement: the laws of opening, closing and putting in, and what Lean's own
; functions make of random terms (instantiate, abstract, replaceFVars, levels, and the loose
; and free variables that a term has).
!(import! &self "lean_kernel_writer.metta")
!(start)

; A term written with nested parts as the kernel's, where (Var K) is the free variable of
; level K. Its type does not matter here.
(= (built $e)
   (case $e
     (((Sort $l) (kernel:node (Sort $l)))
      ((Const $c $ls) (let $n (kernel:name $c) (kernel:node (Const $n $ls))))
      ((App $f $a) (let* (($g (built $f)) ($b (built $a))) (kernel:node (App $g $b))))
      ((Lam $a $b) (let* (($c (built $a)) ($d (built $b))) (kernel:node (Lam $c $d))))
      ((Pi $a $b) (let* (($c (built $a)) ($d (built $b))) (kernel:node (Pi $c $d))))
      ((Let $a $v $b)
       (let* (($c (built $a)) ($w (built $v)) ($t (kernel:node (Typed $c $w))) ($d (built $b)))
         (kernel:node (Let $t $d))))
      ((Proj $s $i $a)
       (let* (($n (kernel:name $s)) ($p (kernel:node (Proj $n $i))) ($b (built $a))) (kernel:node (App $p $b))))
      ((Nat $n) (kernel:node (Nat $n)))
      ((Str $codes) (kernel:node (Str $codes)))
      ((Var $k) (free $k))
      ($i (kernel:node (Bound $i))))))
(= (free $k) (let $t (kernel:node (Sort (Succ Zero))) (kernel:node (Local $k $t))))
(= (all-built $es) (case $es ((() ()) ((cons $e $more) (cons (built $e) (all-built $more))))))

; ---- Laws for one term and one variable, whatever they are.
(= (laws $e $k)
   (let* (($t (built $e)) ($x (free $k)) ($v (built (App (Const ("d") ()) (Var 2))))
          ($closed (kernel:image (Close $k $x) $t)))
     (and (== (kernel:open $closed ($x)) $t)
          (and (== (kernel:open $closed ($v)) (kernel:image (Put $k ($x) ($v)) $t))
               (== (kernel:image (Put $k ($x) ($x)) $t) $t)))))

(= (some-terms)
   ((Var 1) (App (Var 1) (Var 0)) (Lam (Var 1) (App 0 (Var 1))) (Pi (Sort Zero) (Lam (Var 0) (App 1 (Var 1))))
    (Lam (Var 0) (Pi (Var 1) (App (App 1 0) (Var 1)))) (Proj ("S") 0 (Var 1)) (Const ("d") ())
    (Lam (App (Var 1) (Var 2)) (Lam (Var 1) (App (App 0 1) (App (Var 1) (Var 0)))))))
(= (all-hold $es $k)
   (case $es ((() true) ((cons $e $more) (if (laws $e $k) (all-hold $more $k) false)))))
!(holds "closing and opening" (collapse (all-hold (some-terms) 1)))
!(holds "the same for a variable that occurs less" (collapse (all-hold (some-terms) 0)))
!(holds "the same for one that hardly occurs" (collapse (all-hold (some-terms) 2)))
!(holds "terms are equal exactly if they are written alike"
  (collapse (and (== (built (App (Var 1) (Var 0))) (built (App (Var 1) (Var 0))))
                 (not (== (built (App (Var 1) (Var 0))) (built (App (Var 0) (Var 1))))))))
!(holds "levels and strings are told apart"
  (collapse (not (or (== (built (Str (97))) (built (Str (97 97))))
                     (or (== (built (Str ())) (built (Str (0))))
                         (== (built (Sort (Param 0))) (built (Sort (Param 1)))))))))
!(holds "a product and its arguments"
  (collapse (let* (($f (built (Const ("d") ()))) ($es (all-built ((Var 2) (Var 1) (Var 0)))))
              (== (kernel:spine (kernel:apply $f $es)) (Spine $f $es)))))

; ---- The cases from Lean.
(= (case-from-lean $case)
   (verdict $case
     (case $case
       (((Open $e $vs $r) (== (kernel:open (built $e) (all-built $vs)) (built $r)))
        ((Close $k $e $r) (== (kernel:image (Close $k (free $k)) (built $e)) (built $r)))
        ((Put $ks $e $vs $r)
         (let* (($k (index-atom $ks 0)) ($l (index-atom $ks 1)) ($x (free $k)) ($y (free $l)) ($ws (all-built $vs)))
           (== (kernel:image (Put $k ($x $y) $ws) (built $e)) (built $r))))
        ((Levels $e $ls $r) (== (kernel:image (Levels ((Param 0) (Param 1)) $ls) (built $e)) (built $r)))
        ((Marks $e $k $n $p $z) (== (kernel:marks (built $e)) (Marks $k $n $p $z)))))))
!(import! &self "data/random_terms.metta")
!(summary terms)
