; Give one source two readings: executable equations and induction.
; right-zero is checked at a variable n, not at a sample of inputs.
!(import-as! &self equations eqs)
!(bind! &doc (quote (Source
    (Record (: rec.plus (Pi n Nat (Pi m Nat Nat))))
    (Record (= (rec.plus zero $x) $x))
    (Record (= (rec.plus (succ $k) $b) (succ (rec.plus $k $b)))))))
!(eqs:elaborate &doc)
!(bind! &claim (quote (Pi n Nat (Id Nat (Ref rec.plus n zero) n))))
!(bind! &proof (quote (fn n
    (IndG Nat (Params) (fn k (Id Nat (Ref rec.plus k zero) k))
      (Cases (Case zero (Refl zero))
             (Case succ (fn k (fn ih
               (J Nat (Ref rec.plus k zero)
                   (fn y (fn p (Id Nat (succ (Ref rec.plus k zero)) (succ y))))
                   (Refl (succ (Ref rec.plus k zero))) k ih)))))
      (Indices) n))))
!(bind! &m (eqs:prove &doc right-zero &claim &proof))
!(module:query &m (quote (rec.plus (succ (succ zero)) (succ zero))))
!(module:query &m (quote (Ref rec.plus (succ (succ zero)) (succ zero))))
!(module:query &m (quote (type:infer (Ref right-zero (succ (succ zero))))))
!(eqs:prove &doc invalid &claim (quote (fn n (Refl zero))))
