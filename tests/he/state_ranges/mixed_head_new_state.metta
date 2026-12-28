; Mixed-head new-state (declared both as function and as Atom) still
; evaluates unready operands, handles cons-atom code, and preserves range
; refusal in both function and tuple branches.

(: new-state Atom)

!(collapse (new-state 5))
!(collapse (new-state (+ 2 3)))
!(collapse (get-state (new-state (+ 2 3))))
!(collapse (new-state (cons-atom + (2 3))))
!(collapse (let $s (new-state (cons-atom + (2 3))) (get-state $s)))
!(collapse (let $s (new-state (cons-atom cons-atom (+ (2 3)))) (get-state $s)))
!(collapse (let $r (metta (new-state (+ 2 3)) (StateMonad $t) &self) ($r $t)))
!(collapse (metta (new-state (+ 2 3)) (Atom Number) &self))

(: a Number)
(: a String)
(: f-str (-> String Bool))
(= (f-str $x) True)
(: f-sstr (-> (StateMonad String) Bool))
(= (f-sstr $s) True)
(: f-snum (-> (StateMonad Number) Bool))
(= (f-snum $s) True)

!(collapse (f-str (new-state a)))
!(collapse (f-sstr (new-state a)))
!(collapse (f-snum (new-state a)))
!(collapse (f-snum (new-state (+ 2 3))))
!(collapse (f-sstr (new-state (+ 2 3))))
!(collapse (f-snum (new-state (cons-atom + (2 3)))))
!(collapse (f-sstr (new-state (cons-atom + (2 3)))))

; Ordinary application selects a signature before constructing the cell.
(: mk-ov (-> String))
(= (mk-ov) a)
!(collapse (new-state (Error x y)))
!(collapse (new-state (cdr-atom (x + 1 2))))
!(collapse (new-state (mk-ov)))
!(collapse (new-state (superpose (1 2))))
!(collapse (new-state (new-state (Error x y))))
!(collapse (new-state (cons-atom Error (x y))))
!(collapse (new-state (cons-atom / (1 0))))
!(collapse (new-state (cons-atom + (1 2))))
