; Multiplication returns a function whose body uses both a helper
; and the recursive computation. Keep the module when passing it on.
!(import! &self link)
!(import-as! &self equations eqs)
!(import-as! &self affine aff)
!(bind! &doc (quote (Source
  (Record (: rec.plus (Pi n Nat (Pi m Nat Nat))))
  (Record (= (rec.plus zero) (fn x Nat x)))
  (Record (= (rec.plus (succ $k)) (fn y Nat (succ (App (rec.plus $k) y)))))
  (Record (: rec.times (Pi n Nat (Pi m Nat Nat))))
  (Record (= (rec.times zero) (fn x Nat zero)))
  (Record (= (rec.times (succ $k)) (fn y Nat (App (rec.plus y) (App (rec.times $k) y))))))))
!(bind! &m (eqs:install &doc))
!(bind! &twice (let (Answers ($fn)) (module:query &m
    (quote (rec.times (succ (succ zero))))) $fn))
!(bind! &fixed (eqs:within &m &twice))
!(App &fixed (succ (succ (succ zero))))
!(module:query &m (quote (Ref rec.times (succ (succ zero)) (succ (succ (succ zero))))))
!(App &fixed True)

; Reading the returned syntax in another signature is a different
; operation. In this caller both names denote the constant zero.
(: rec.plus (Definition (Pi n Nat (Pi m Nat Nat)) (fn n (fn m zero))))
(: rec.times (Definition (Pi n Nat (Pi m Nat Nat)) (fn n (fn m zero))))
!(App &twice (succ (succ (succ zero))))
!(App &fixed (succ (succ (succ zero))))
; Specialize the function we just used, leaving its argument open.
!(bind! &method (link:prepare &m rec.times (Depth 2)))
!(aff:apply &method 350)
!(aff:stats &method)
