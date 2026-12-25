; Addition after a recursive copy of n agrees with direct addition.
; For a variable n, the copy is stuck. Prove agreement by carrying the
; previous path through successor, not by comparing example results.
!(import! &self link)
!(import! &self formation (kernel:review-in))
!(import-as! &self equations eqs)
!(import-as! &self affine aff)
!(bind! &doc (quote (Source
  (Record (: rec.plus (Pi n Nat (Pi m Nat Nat))))
  (Record (= (rec.plus zero $x) $x))
  (Record (= (rec.plus (succ $k) $b) (succ (rec.plus $k $b))))
  (Record (: rec.copy (Pi n Nat Nat)))
  (Record (= (rec.copy zero) zero))
  (Record (= (rec.copy (succ $k)) (succ (rec.copy $k))))
  (Record (: rec.agree (Pi n Nat (Pi x Nat
    (Id Nat (rec.plus (rec.copy n) x) (rec.plus n x))))))
  (Record (= (rec.agree zero) (fn x Nat (Refl x))))
  (Record (= (rec.agree (succ $k)) (fn x Nat
    (J Nat (rec.plus (rec.copy $k) x)
       (fn y (fn p (Id Nat (succ (rec.plus (rec.copy $k) x)) (succ y))))
       (Refl (succ (rec.plus (rec.copy $k) x)))
       (rec.plus $k x)
       (App (rec.agree $k) x)))))

  ; Return the computed number together with its reason.
  (Record (: rec.carry (Pi n Nat (Pi x Nat
    (Sigma y Nat (Id Nat y (rec.plus n x)))))))
  (Record (= (rec.carry zero) (fn x Nat (Pair x (Refl x)))))
  (Record (= (rec.carry (succ $k)) (fn x Nat
    (Pair (rec.plus (rec.copy (succ $k)) x) (App (rec.agree (succ $k)) x)))))

  ; An arithmetic consumer after the proofs can still use addition.
  (Record (: rec.times (Pi n Nat (Pi m Nat Nat))))
  (Record (= (rec.times zero) (fn x Nat zero)))
  (Record (= (rec.times (succ $k)) (fn x Nat
    (rec.plus x (App (rec.times $k) x))))))))
!(bind! &m (eqs:install &doc))
!(bind! &two (let (Answers ($fn)) (module:query &m
   (quote (rec.carry (succ (succ zero))))) (eqs:within &m $fn)))
!(App &two (succ zero))
!(module:query &m (quote (Ref rec.carry (succ (succ zero)) (succ zero))))
!(App &two True)

; Only the numerical question may use a register method.
!(link:prepare &m rec.carry (Depth 2))
!(bind! &by7 (link:prepare &m rec.times 7))
!(aff:apply &by7 42)
!(aff:stats &by7)

; Compare the returned syntax to the checked program at every later
; argument. An answer alone would not justify this step.
!(bind! &twice (let (Answers ($f)) (module:query &m
    (quote (rec.times (succ (succ zero))))) $f))
!(bind! &fast (link:prepare &m rec.times (Depth 2)))
!(aff:apply &fast 2)
!(bind! &proof (eqs:graph &m &twice (quote (Ref rec.times (succ (succ zero))))))
!(bind! &explain (let (Has $term $T) &proof (eqs:within &m (quote (Ann $T $term)))))
!(App &explain (succ (succ zero)))
!(bind! &claims (cons-atom &proof (quote
    ((Has (Ref rec.agree) (Pi n Nat (Pi x Nat
        (Id Nat (Ref rec.plus (Ref rec.copy n) x) (Ref rec.plus n x)))))
     (Has (Ref rec.carry) (Pi n Nat (Pi x Nat
        (Sigma y Nat (Id Nat y (Ref rec.plus n x))))))))))
!(kernel:review-in host:relay-kernel "kernel" &m &claims)
