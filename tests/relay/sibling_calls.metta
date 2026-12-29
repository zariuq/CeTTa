; In each pair the same local call is checked with two different domains.
(: id (Definition (Pi A (Sort 0) (Pi x A A)) (fn A (fn x x))))
(: tag (Definition (Pi A (Sort 0) (Pi x A (Pi k Nat A))) (fn A (fn x (fn k x)))))
(: use-id (Definition
   (Pi f (Pi x Nat Nat) (Pi g (Pi x Bool Bool) (Sigma a Nat Bool)))
   (fn f (fn g (Pair (App f (succ zero)) (App g True))))))
(: use-tag (Definition
   (Pi f (Pi x Nat (Pi k Nat Nat)) (Pi g (Pi x Bool (Pi k Nat Bool)) (Sigma a Nat Bool)))
   (fn f (fn g (Pair (App (App f (succ zero)) zero) (App (App g True) zero))))))

(= (rejection $res)
   (case $res
     (((Rejected $why $where) (Rejected $why))
      ($other (Unexpected $other)))))

; Bare and annotated binders must recover the same two carriers.
!(type:check
   (Pair (fn x Nat (Ref id x)) (fn x Bool (Ref id x)))
   (Sigma f (Pi x Nat Nat) (Pi x Bool Bool)))
!(type:check
   (Pair (fn x (Ref id x)) (fn x (Ref id x)))
   (Sigma f (Pi x Nat Nat) (Pi x Bool Bool)))
!(let (Elaborated $T $term)
   (type:elaborate (Ann (Sigma f (Pi x Nat Nat) (Pi x Bool Bool))
     (Pair (fn x Nat (Ref id x)) (fn x Bool (Ref id x)))))
   (ElaboratedId $T (car-atom (type:check $term $T)) $term))
!(type:infer (Ref use-id (fn x Nat (Ref id x)) (fn x Bool (Ref id x))))
!(type:normal (Ref use-id (fn x Nat (Ref id x)) (fn x Bool (Ref id x))))

; The tag still takes a Nat after recovering its first argument.
!(type:check
   (Pair (fn x Nat (Ref tag x)) (fn x Bool (Ref tag x)))
   (Sigma f (Pi x Nat (Pi k Nat Nat)) (Pi x Bool (Pi k Nat Bool))))
!(type:check
   (Pair (fn x (Ref tag x)) (fn x (Ref tag x)))
   (Sigma f (Pi x Nat (Pi k Nat Nat)) (Pi x Bool (Pi k Nat Bool))))
!(let (Elaborated $T $term)
   (type:elaborate (Ref use-tag (fn x Nat (Ref tag x)) (fn x Bool (Ref tag x))))
   (ElaboratedTag $T (car-atom (type:check $term $T))))
!(type:normal (Ref use-tag (fn x Nat (Ref tag x)) (fn x Bool (Ref tag x))))
!(type:infer (Ref use-tag (fn x Nat (Ref tag x))))

; The argument itself can be an application.
!(type:check
   (Pair (fn f (Pi u Nat Nat) (fn x Nat (Ref id (App f x))))
         (fn f (Pi u Bool Bool) (fn x Bool (Ref id (App f x)))))
   (Sigma a (Pi f (Pi u Nat Nat) (Pi x Nat Nat))
            (Pi f (Pi u Bool Bool) (Pi x Bool Bool))))

; None of these terms can borrow a Nat from the other branch.
!(WrongIdCodomain (rejection (type:check
   (Pair (fn x Nat (Ref id x)) (fn x Bool (Ref id x)))
   (Sigma f (Pi x Nat Nat) (Pi x Bool Nat)))))
!(WrongTagCodomain (rejection (type:check
   (Pair (fn x Nat (Ref tag x)) (fn x Bool (Ref tag x)))
   (Sigma f (Pi x Nat (Pi k Nat Nat)) (Pi x Bool (Pi k Nat Nat))))))
!(WrongExplicitArg (rejection (type:infer
   (Ref use-tag (fn x Nat (Ref tag x)) (fn x Bool (Ref tag Nat x))))))
!(WrongLocalSubcall (rejection (type:check
   (Pair (fn f (Pi u Nat Nat) (fn x Nat (Ref id (App f x))))
         (fn f (Pi u Bool Bool) (fn x Bool (Ref id (App f x)))))
   (Sigma a (Pi f (Pi u Nat Nat) (Pi x Nat Nat))
            (Pi f (Pi u Bool Bool) (Pi x Bool Nat))))))
