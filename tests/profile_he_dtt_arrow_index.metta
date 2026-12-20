; A dependent arrow binds its own variables. They stay rigid: no argument can
; use one, and none appears in a call's type.
(: Nat Type)
(: Z Nat)
(: Equal (-> Nat Nat Type))
(: Id (-> Nat Nat))
(= (Id $n) $n)
(: indexed (-> (: $n Nat) (Equal (Id $n) (Id $n))))
(: constant (-> (-> (: $m Nat) (Equal Z Z)) Bool))
(: escape (-> (-> (: $m Nat) (Equal $t $t)) $t))
(: alpha (-> (-> (: $m Nat) (Equal (Id $m) (Id $m))) Bool))
!(get-type (constant indexed))
!(get-type (escape indexed))
!(get-type (alpha indexed))
