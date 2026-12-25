!(import-as! &self effects program)
!(import! &self effects (AskFor handle Return))

; At address n return an identity proof for n, not just any proof.
(= (demand $address)
   (let* (($reply (quote (fn n Nat (Id Nat n n))))
          ($result (quote (Sigma n Nat (Id Nat n n)))))
     (quote (AskFor Nat $reply $result $address
               (fn proof (Return Nat $reply $result (Pair $address proof)))))))

(= (direct $n) (Refl $n))
(= (stale $n) (Refl zero))
(= (both $n) (amb (Refl $n) (Refl $n)))

!(handle direct (demand (succ zero)))
!(handle stale (demand (succ zero)))
!(handle both (demand zero))
!(handle missing (demand zero))

; Same client, this time a changing table. An absent row leaves a
; question open. A malformed row is a failed certificate at this key.
!(bind! &db (new-space))
(= (from-space $key)
   (case (match &db (Cell $key $answer) $answer)
       ((Empty (unknown $key)) ($reply $reply))))
!(add-atom &db (Cell zero (Refl zero)))
!(add-atom &db (Cell (succ zero) (Refl zero)))
!(handle from-space (demand zero))
!(handle from-space (demand (succ zero)))
!(remove-atom &db (Cell (succ zero) (Refl zero)))
!(handle from-space (demand (succ zero)))
!(add-atom &db (Cell (succ zero) (Refl (succ zero))))
!(handle from-space (demand (succ zero)))

; Change the result type by induction. Keep the question and its
; dependent continuation, even though the next client only needs Nat.
(= (project $p)
  (program:bind $p Nat
    (quote (fn w (Return Nat (fn n Nat (Id Nat n n)) Nat (Fst w))))))

!(let (Normal $T $p) (project (demand (succ zero))) (handle direct $p))
!(let (Normal $T $p) (project (demand (succ zero))) (handle stale $p))
!(let (Normal $T $p) (project (demand zero)) (handle both $p))
