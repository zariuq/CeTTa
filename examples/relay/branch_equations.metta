; An investigation supplies its children in response to a query.
; The first component of the response is their common horizon.
!(import-as! &self family-equations ind)
!(import! &self formation (kernel:review-in))
!(bind! &base (module:install (quote (Source
   (Record (: Investigation (Inductive 1 (Pi A (Sort 0) (Pi horizon Nat (Sort 0)))
  (Constructors
    (ready (Pi A (Sort 0) (Pi n Nat (Pi a A (Investigation A n)))))
    (explore (Pi A (Sort 0) (Pi k Nat
      (Pi plans (Pi query Nat (Sigma n Nat
        (Sigma left (Investigation A n) (Investigation A n))))
        (Investigation A (succ k))))))))))
   (Record (: trial (Definition (Investigation Nat (succ zero))
  (explore Nat zero (fn q (Pair (succ q)
    (Pair (ready Nat (succ q) q) (ready Nat (succ q) (succ q)))))))))))))
!(bind! &doc (quote (Source
  (Record (: rec.pursue (Pi A (Sort 0) (Pi pick (Pi x A (Pi y A A))
    (Pi n Nat (Pi tree (Investigation A n) A))))))
  (Record (= (rec.pursue $A $pick $n (ready $A $n $a)) $a))
  (Record (= (rec.pursue $A $pick (succ $k) (explore $A $k $plans))
   (App (App $pick
      (rec.pursue $A $pick (Fst (App $plans $k)) (Fst (Snd (App $plans $k)))))
      (rec.pursue $A $pick (Fst (App $plans $k)) (Snd (Snd (App $plans $k))))))))))
!(bind! &m (ind:install &base Investigation &doc))

; The same investigation under two selectors, by each route.
!(module:query &m (quote (rec.pursue Nat (fn x (fn y x)) (succ zero) (Ref trial))))
!(module:query &m (quote (Ref rec.pursue Nat (fn x (fn y x)) (succ zero) (Ref trial))))
!(module:query &m (quote (rec.pursue Nat (fn x (fn y y)) (succ zero) (Ref trial))))
!(module:query &m (quote (Ref rec.pursue Nat (fn x (fn y y)) (succ zero) (Ref trial))))

!(bind! &goals (quote
   ((Has (Refl zero)
      (Id Nat (Ref rec.pursue Nat (fn x (fn y x)) (succ zero) (Ref trial)) zero))
    (Has (Refl (succ zero))
      (Id Nat (Ref rec.pursue Nat (fn x (fn y y)) (succ zero) (Ref trial)) (succ zero))))))
!(kernel:review-in host:relay-kernel "kernel" &m &goals)
