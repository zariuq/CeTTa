; The second parameter x has type A. The constructor writes (fun T => T) A.
; Its equality with A must be checked before x is in scope.
!(import! &self "lean_kernel_writer.metta")
!(start)
!(change-state! &sort (step (Sort (Succ Zero) (Succ Zero))))
!(change-state! &A (step (Var 0 (get-state &sort))))
!(change-state! &x (step (Var 1 (get-state &A))))
(= (type-line) (get-state &A))
(= (A) (kernel:do LeftOf (type-line)))
(= (x) (kernel:do LeftOf (get-state &x)))
(= (scope) (kernel:scope ((x) (A))))
(= (ctor $domain) (known (Pi (Sort (Succ Zero)) (Pi $domain 0))))
(= (instance $domain) (kernel:instance Pi ((x) (A)) (ctor $domain)))
(= (redex) (App (Lam (Sort (Succ Zero)) 0) 0))
(= (comparison)
   (let (Instance $_t (cons $claim ())) (instance (redex)) $claim))
(= (direct) (step (Beta ((type-line)) (type-line) ((type-line)))))
; Append a typed equality A = A by introducing and contracting a redex.
; Its argument contributes to the proof scope although both endpoints are A.
(= (detour $i)
   (let* (($q (step (Beta ($i) (type-line) ($i)))) ($r (step (Symm $q)))
          ($s (step (Trans $r $q))))
     (step (Trans (direct) $s))))
(= (compare-at $ctx $i) (kernel:do (IsSame $ctx) (Pair (comparison) $i)))
!(answers "identical domains need no line" (collapse (instance 0)) (Instance (x) ()))
!(holds "only A is in the scope of its dependent binder"
  (collapse (let (Same $_a $_c $ctx) (comparison) (== $ctx (kernel:scope ((A)))))))
!(holds "beta conversion" (collapse (compare-at (scope) (direct))))
!(holds "an intermediate that depends on A" (collapse (compare-at (scope) (detour (type-line)))))
!(refused "the binder cannot justify its own domain"
  (collapse (compare-at (scope) (detour (get-state &x)))))
!(answers "the block context must also contain A" (collapse (compare-at () (direct))) false)
!(refused "wrong comparison" (collapse (compare-at (scope) (type-line))))
!(refused "the domain is on the other side"
  (collapse (let $p (direct) (compare-at (scope) (step (Trans $p (step (Symm $p))))))))
!(refused "a term equality is not a type equality"
  (collapse (kernel:do (IsSame (scope)) (Pair (Same (x) (x) (scope)) (get-state &x)))))
!(refused "a lambda is not a product"
  (collapse (kernel:instance Pi ((A)) (known (Lam (Sort (Succ Zero)) 0)))))
!(summary parameter-scope)
