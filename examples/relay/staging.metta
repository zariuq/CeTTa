; Build a proof program for any checked piece of Nat code.
; Its type refers to the decoded value. The program itself keeps the syntax.
(: certify (Definition
  (Pi q (Code Nat) (Code (Id Nat (Unquote q) (Unquote q))))
  (fn q (CodeApp (quote (fn n Nat (Refl n))) q))))

!(type:normal (Ref certify (quote (App (fn a Nat a) zero))))
!(type:normal (Unquote (Ref certify (quote (App (fn a Nat a) zero)))))
!(type:equal (Code Nat) (quote (App (fn a Nat a) zero)) (quote zero))
!(type:equal Nat (Unquote (quote (App (fn a Nat a) zero))) zero)
