; Checked functions can cross a live equation boundary in either
; direction without making a rewrite rule part of conversion.
(: twice (Definition (Pi f (Pi n Nat Nat) (Pi n Nat Nat))
   (fn f (fn n (App f (App f n))))))
(: plus-one (Definition (Pi n Nat Nat) (fn n (succ n))))

(: keep (Pi n Nat (Pi m Nat Nat)))
(= (keep $n) (fn m $n))
(: operate (Pi f (Pi x Nat Nat) (Pi y Nat Nat)))
(= (operate $f $y) (App $f $y))

!(Ref twice (Ref plus-one) zero)
!(operate (Ref twice (Ref plus-one)) (succ zero))
!(App (keep (succ zero)) zero)
!(App (Ref twice (Ref plus-one)) (amb zero (succ zero)))
!(type:normal (Ref twice (Ref plus-one) zero))
!(type:infer (keep zero))
!(quote (Ref plus-one zero))
