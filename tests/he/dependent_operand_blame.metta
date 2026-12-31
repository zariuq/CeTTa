; Deferred dependent-type equalities report the blamed operand position and
; visit-time formal once all operands have been compared, rather than blaming
; an earlier operand whose equality was deferred waiting on a later binder.
(: Vec (-> Number Type))
(: Idx (-> Number Type))
(: v3 (Vec 3))
(: v4 (Vec 4))
(: v5 (Vec 5))
(: i2 (Idx 2))

(: both (-> (Vec (+ $n 1)) (Vec (+ $n 3)) (Idx $n) Bool))
(: after (-> (Idx $n) (Vec (+ $n 1)) Bool))
(: next (-> (Vec (+ $n 1)) (Idx $n) Bool))
(: f2 (-> (Vec (+ $n 1)) Number (Idx $n) Bool))
(: f4 (-> (Vec (+ $n 1)) (Vec (+ $n 3)) (Idx $n) Bool))
(: f3 (-> (Vec (+ $n 1)) (Vec (+ $n 3)) Bool))

(: g (-> (Vec (+ $n 1)) (Vec (+ $n 3)) (Idx $n) Bool))
(: g (-> (Vec 3) (Vec 3) (Idx 2) Bool))

(: h (-> (Vec (+ $n 1)) (Vec (+ $n 3)) (Idx $n) Bool))
(: h (-> Number Number Number Bool))

; 1. Arg 1 satisfies (+ 2 1) = 3; arg 2 fails (+ 2 3) = 3 -> blame arg 2.
!(collapse (both v3 v3 i2))
; 2. Arg 3 fails immediately against (Idx $n) -> blame arg 3.
!(collapse (both v3 v3 99))
; 3. Satisfiable deferred equality succeeds.
!(collapse (next v3 i2))
; 4. Satisfiable multi-constraint deferred equality succeeds.
!(collapse (both v3 v5 i2))
; 5. Non-deferred mismatch after bound index blames arg 2 with substituted formal.
!(collapse (after i2 v4))
; 6. Immediate mismatch on arg 2 after deferred arg 1 blames arg 2.
!(collapse (f2 v4 "x" i2))
; 7. First deferred equality fails -> blames arg 1.
!(collapse (f4 v4 v4 i2))
; 8. Unbound deferred variable -> blames arg 1.
!(collapse (f3 v3 v3))
; 9. Multi-signature: deferred failure on signature 1 still permits signature 2.
!(collapse (g v3 v3 i2))
; 10. Multi-signature: both fail -> signature 1 blames arg 2, signature 2 blames arg 1.
!(collapse (h v3 v3 i2))
; 11. Inner argument error before any deferral propagates cleanly.
!(collapse (both (+ "a" 1) v3 i2))
; 12. Inner argument error after a deferred operand propagates cleanly.
!(collapse (both v3 (+ "a" 1) i2))
