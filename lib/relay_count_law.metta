; This is one program, not a proof-side surrogate for a live equation.
; It reconstructs a natural number one successor at a time.
(= (repeat-count)
   (quote (fn k Nat
     (IndG Nat (Params) (fn i Nat)
        (Cases (Case zero zero) (Case succ (fn m (fn r (succ r))))) (Indices) k))))

; Carry the recursive proof from repeat-count p = p to the successor
; using J with an endpoint and a path. Unfolding one step links the
; successor case to the requested result.
(= (repeat-law $c)
   (quote (checks
     (fn n Nat
        (IndG Nat (Params) (fn i (Id Nat (App $c i) i))
           (Cases (Case zero (Refl zero))
             (Case succ (fn p (fn ih
               (J Nat (App $c p)
                  (fn y (fn path (Id Nat (succ (App $c p)) (succ y))))
                  (Refl (succ (App $c p))) p ih)))))
           (Indices) n))
     (Pi n Nat (Id Nat (App $c n) n)))))

; Same type, different behavior: return the predecessor.
(= (drop-last)
   (quote (fn k Nat
     (IndG Nat (Params) (fn i Nat)
        (Cases (Case zero zero) (Case succ (fn m (fn r m)))) (Indices) k))))
