; Ask for a pair whose second field is evidence about the first.
; Both the function's domain and its result stay visible in the reading.
!(import! &self judgment)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(type:elaborate (Ann (Sigma n Nat (Id Nat n n))
     (App (fn x (Pair x (Refl x))) zero)))
!(type:equal (Sigma n Nat (Id Nat n n))
    (App (fn x Nat (Pair x (Refl x))) 2) (Pair 2 (Refl 2)) (Levels 0 0 0))
!(type:check (App (fn x Nat (Pair x (Refl (succ x)))) zero)
    (Sigma n Nat (Id Nat n n)) (Levels 0 0 0))

; In the next application the family of results depends on the type A.
; At the call site A is Nat. In the function it is still a variable.
!(type:levels (App (App (fn A (Sort 0) (fn x A (Pair x (Refl x)))) Nat) zero)
    (Sigma n Nat (Id Nat n n)))
!(type:check (App (App (fn n Nat (fn p (Id Nat n n) (Pair n p))) 1) (Refl 2))
    (Sigma n Nat (Id Nat n n)) (Levels 0 0 0))

; The operand is open. The new argument and the later y are distinct.
!(type:levels (fn z (App (fn x Nat (fn y (Refl x))) (succ z)))
    (Pi z Nat (Pi y Nat (Id Nat (succ z) (succ z)))))
!(type:check (fn z (App (fn x Nat (fn y (Refl x))) (succ z)))
    (Pi z Nat (Pi y Nat (Id Nat (succ y) (succ y)))) (Levels 0 0 0))

; Introduce reflexivity at the requested carrier. A proof supplied
; through a variable has its own carrier and needs an explicit action.
!(type:levels (App (fn x (Refl x)) Nat) (Id (Sort 1) Nat Nat))
!(type:check (fn p (App (fn u p) zero))
    (Pi p (Id (Sort 0) Nat Nat) (Id (Sort 1) Nat Nat)) (Levels 0 0 0))

!(bind! &question (quote (Agrees (Sigma n Nat (Id Nat n n))
     (App (fn x (Pair x (Refl x))) zero) (Pair zero (Refl zero)))))
!(bind! &changed (quote (Agrees (Sigma n Nat (Id Nat n n))
     (App (fn x (Pair x (Refl x))) 1) (Pair 1 (Refl 1)))))
!(let (Written $key $goal $sides $proof)
      (judgment:written &m &question (Levels 100000 0 0 0))
   (Review (car-atom (judgment:replay-written &m &question $proof 100000))
           (car-atom (judgment:replay-written &m &question $proof 1))
           (judgment:replay-written &m &changed $proof 100000)
           (car-atom (judgment:written &m &changed 100000))))

; These two calls supply zero at the end. Only the first hole asks
; for a proof about zero in the entire context of the lambda.
!(let (Residual (Equations (Under Nat (fn i (Has $w (Id Nat zero zero))))) $call)
    (type:check (App (fn x Nat (Pair zero $hole)) zero) (Sigma y Nat (Id Nat y y)) (Levels 0 0 0))
    (let $_ (unify $w (quote (Refl zero))) (car-atom (run $call))))
!(let (Residual (Equations (Under Nat (fn i (Has $w (Id Nat i i))))) $call)
    (type:check (App (fn x Nat (Pair x $hole)) zero) (Sigma y Nat (Id Nat y y)) (Levels 0 0 0))
    (let $_ (unify $w (quote (Refl zero))) (car-atom (run $call))))
