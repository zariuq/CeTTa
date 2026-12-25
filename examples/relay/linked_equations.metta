; Ordinary equations and a theorem over the very same immutable module.
; The recursive call goes to the predecessor. The other call uses an
; earlier declaration at the current, potentially larger, argument.
!(import! &self link)
!(import-as! &self equations eqs)
!(import-as! &self affine aff)
!(bind! &doc (quote (Source
  (Record (: rec.plus (Pi n Nat (Pi m Nat Nat))))
  (Record (= (rec.plus zero $x) $x))
  (Record (= (rec.plus (succ $k) $b) (succ (rec.plus $k $b))))
  (Record (: rec.times (Pi n Nat (Pi m Nat Nat))))
  (Record (= (rec.times zero $x) zero))
  (Record (= (rec.times (succ $k) $b) (rec.plus $b (rec.times $k $b)))))))
!(bind! &unit-claim (quote
    (Pi n Nat (Id Nat (Ref rec.times n (succ zero)) n))))
!(bind! &unit-proof (quote
    (fn n (IndG Nat (Params) (fn k (Id Nat (Ref rec.times k (succ zero)) k))
      (Cases (Case zero (Refl zero))
             (Case succ (fn k (fn ih
               (J Nat (Ref rec.times k (succ zero))
                  (fn y (fn p (Id Nat (succ (Ref rec.times k (succ zero))) (succ y))))
                  (Refl (succ (Ref rec.times k (succ zero)))) k ih)))))
      (Indices) n))))
!(bind! &m (eqs:prove &doc right-unit &unit-claim &unit-proof))
!(module:query &m (quote (rec.times (succ (succ zero)) (succ (succ (succ zero))))))
!(module:query &m (quote (Ref rec.times (succ (succ zero)) (succ (succ (succ zero))))))
!(module:query &m (quote (type:check
    (Refl (Ref rec.times (succ (succ zero)) (succ (succ (succ zero)))))
    (Id Nat (Ref rec.times (succ (succ zero)) (succ (succ (succ zero))))
            (succ (succ (succ (succ (succ (succ zero))))))))))
!(module:query &m (quote (type:infer (Ref right-unit (succ (succ zero))))))
; Numerical agreement at a fixed argument is weaker than equality
; of binary functions. No proof is transported by this comparison.
!(link:summary &m)
!(bind! &unit (link:prepare &m rec.times 1))
!(link:reuse &m rec.plus 0 &unit)
!(link:reuse &m rec.plus 1 &unit)
!(bind! &seven (link:prepare &m rec.times 7))
!(aff:plan &seven)
!(aff:apply &seven 1000000)
!(aff:apply &seven 9223372036854775807)
!(aff:stats &seven)

; Replacing the helper changes the proof obligation even if the caller
; has not changed. The new helper projects its first argument.
!(bind! &revised (quote (Source
  (Record (: rec.plus (Pi n Nat (Pi m Nat Nat))))
  (Record (= (rec.plus zero $x) zero))
  (Record (= (rec.plus (succ $k) $b) (succ (rec.plus $k $b))))
  (Record (: rec.times (Pi n Nat (Pi m Nat Nat))))
  (Record (= (rec.times zero $x) zero))
  (Record (= (rec.times (succ $k) $b) (rec.plus $b (rec.times $k $b)))))))
!(eqs:prove &revised right-unit &unit-claim &unit-proof)
!(module:query &m (quote (Ref rec.times (succ (succ zero)) (succ zero))))
