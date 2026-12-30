(: twice (-> Nat Nat))
(= (twice $n) (+ $n $n))
!(type:check (Refl zero) (Id Nat (twice zero) zero))
