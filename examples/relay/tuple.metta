!(import! &self vectors (Cons end Nil pack-unpack pack-vector Tuple
                         unpack-pack unpack-vector Vec))

; The length computes the result type, not just a runtime check on a list.
!(type:normal (Ref Tuple Bool (succ (succ zero))))
!(type:normal (Ref pack-vector Bool (succ (succ zero)) (Cons Bool (succ zero) True (Cons Bool zero False (Nil Bool)))))
!(type:normal (Ref unpack-vector Bool (succ (succ zero)) (Pair True (Pair False end))))
!(type:normal (Ref unpack-pack Nat (succ zero) (Cons Nat zero (succ zero) (Nil Nat))))

; The two round trips have proofs internal to Relay. Inspect the other
; direction and try to give it a bad entry or the wrong length.
!(type:normal (Ref pack-unpack Nat (succ zero) (Pair (succ zero) end)))
!(type:normal (Ref pack-unpack Nat zero end))
!(type:infer (Ref pack-unpack Bool (succ zero) (Pair zero end)))
!(type:infer (Ref pack-vector Nat (succ zero) (Nil Nat)))

; Both conversions need the element type, which a zero-length pair
; representation does not retain. The constructor family still does.
!(type:equal (Sort 0) (Ref Tuple Bool zero) (Ref Tuple Nat zero))
!(type:equal (Sort 0) (Vec Bool zero) (Vec Nat zero))
!(type:equal (Sort 0) (Ref Tuple Bool (succ zero)) (Ref Tuple Nat (succ zero)))
