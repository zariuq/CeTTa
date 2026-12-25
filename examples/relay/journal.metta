!(import! &self history)
!(import! &self effects (AskFor Choose Fail Return))
!(import! &self direction (Left Right))

; Two dependent requests. A read may return a proof only at its index.
(= (walk-route $key)
   (let $R (quote (fn n Nat (Id Nat n n)))
     (quote (AskFor Nat $R Nat $key (fn x
       (Choose Nat $R Nat
         (AskFor Nat $R Nat (succ $key) (fn y (Return Nat $R Nat $key)))
         (Fail Nat $R Nat)))))))
(= (reply $q) (Refl $q))
!(history:record reply (walk-route zero))

(= (entry)
   (quote (Journal ((Saw zero (Refl zero)) Left (Saw (succ zero) (Refl (succ zero)))) (Result zero))))
!(history:replay (walk-route zero) (entry))
!(history:replay (walk-route (succ zero)) (entry))
!(history:replay (walk-route zero)
   (quote (Journal ((Saw zero (Refl zero)) Left (Saw (succ zero) (Refl zero))) (Result zero))))
!(history:replay (walk-route zero) (quote (Journal ((Saw zero (Refl zero)) Left) (Result zero))))
!(history:replay (walk-route zero) (quote (Journal ((Saw zero (Refl zero)) Right) Failed)))
