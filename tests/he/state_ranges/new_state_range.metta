; Freshly constructed state cells carry their observed content type and must
; satisfy the demanded StateMonad range at the construction boundary.

(: a Number)
(: a String)
(: b String)
(: b Number)
(: f-str (-> (StateMonad String) Bool))
(= (f-str $s) True)
(: f-num (-> (StateMonad Number) Bool))
(= (f-num $s) True)

; Overloaded symbol: observed type is the first declaration.
!(collapse (f-str (new-state a)))
!(collapse (f-num (new-state a)))
!(collapse (f-str (new-state b)))
!(collapse (f-num (new-state b)))

; Refusal occurs before entering the callee, so its side effects do not run.
!(bind! &callee-ran (new-state 0))
(: f-str-eff (-> (StateMonad String) (StateMonad String)))
(= (f-str-eff $s)
   (let $_ (change-state! &callee-ran (+ 1 (get-state &callee-ran)))
     (change-state! $s "hello")))
!(collapse (f-str-eff (new-state a)))
!(get-state &callee-ran)

; The operand executes before the constructed cell is checked against the range.
!(bind! &op-ran (new-state 0))
(= (mk-a)
   (let $_ (change-state! &op-ran (+ 1 (get-state &op-ran))) a))
!(collapse (f-str (new-state (mk-a))))
!(get-state &op-ran)

; Polymorphic callers bind the StateMonad parameter from sibling arguments.
(: g (-> (StateMonad $t) $t Bool))
(= (g $s $x) True)
(: g2 (-> $t (StateMonad $t) Bool))
(= (g2 $x $s) True)
!(collapse (g (new-state a) "hi"))
!(collapse (g (new-state a) 1))
!(collapse (g2 "hi" (new-state a)))
!(collapse (g2 1 (new-state a)))

; StateMonad is invariant even when a subtype declaration is present.
(:< Number Top)
(: h-top (-> (StateMonad Top) Bool))
(= (h-top $s) True)
!(collapse (h-top (new-state a)))

; Direct metta, type-cast, change-state!, wrapper function, and computed operand.
!(collapse (metta (new-state a) (StateMonad String) &self))
!(collapse (metta (new-state a) (StateMonad Number) &self))
!(collapse (let $r (metta (new-state a) $t &self) ($r $t)))
!(collapse (let $r (metta (new-state a) (StateMonad $u) &self) ($r $u)))
!(collapse (type-cast (new-state a) (StateMonad String) &self))
!(collapse (type-cast (new-state a) (StateMonad Number) &self))
!(collapse (change-state! (new-state a) "hi"))
!(collapse (change-state! (new-state a) 42))

(: make-str-state (-> $x (StateMonad String)))
(= (make-str-state $x) (new-state $x))
!(collapse (make-str-state a))
!(collapse (make-str-state 1))
!(collapse (make-str-state "ok"))

(= (get-a) a)
!(collapse (f-str (new-state (get-a))))
!(collapse (f-num (new-state (get-a))))

; Let body inherits demand in HE-fixed profiles, and stays open in he-compat.
!(collapse (f-str (let $x a (new-state $x))))
!(collapse (f-num (let $x a (new-state $x))))

; Dynamic multiplicity and projection operands.
!(collapse (f-str (new-state (superpose (1 "s")))))
!(collapse (f-num (new-state (superpose (1 "s")))))
!(collapse (new-state (cons-atom + (1 2))))
!(collapse (new-state (cdr-atom (x + 1 2))))
