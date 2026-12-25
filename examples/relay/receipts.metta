!(import-as! &self receipts proof)
!(bind! &rules (proof:admit))
!(bind! &x (quote (Refl (succ zero))))
!(bind! &target (quote (Id Nat
       (Unquote (CodeApp (quote (fn i Nat (succ i))) (quote zero)))
       (Fst (Pair (succ zero) zero)))))
!(bind! &article (proof:request &x &target))
!(proof:replay &rules &x &target &article)
!(proof:replay &rules (quote (Refl zero)) &target &article)
!(let (Article $x $T (By reflT ($v $a $b $n) $steps)) &article
    (proof:replay &rules &x &target
       (quote (Article $x $T (By reflT ($v $a $b zero) $steps)))))
!(proof:request (quote (Refl zero)) &target)
!(proof:request (quote (fn x Nat x)) (quote (Pi x Nat Nat)))

; A local signature failure cannot establish or invalidate an article
; about the earlier, separately installed closed language.
!(add-atom &self (quote (: poison (Definition Nat True))))
!(type:check (Refl zero) (Id Nat zero zero))
!(proof:replay &rules &x &target &article)
