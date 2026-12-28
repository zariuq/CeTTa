; new-state has the type (-> $t (StateMonad $t)): its operand is evaluated as the
; argument of any function of that type, once, and there is one state for each
; answer.

(= (two) 2)
(= (many) 1)
(= (many) 2)
(= (none) (empty))
(= (f $x) (new-state (+ $x 1)))

!(get-state (new-state (+ 1 2)))
!(get-state (f 3))
!(get-state (new-state (many)))
!(collapse (new-state (none)))
!(get-state (new-state (unknown (+ 1 2))))
!(collapse (get-state (new-state (superpose (1 2 3)))))

; What is a value stays as it is.
(= sym 7)
!(get-state (new-state (quote (+ 1 2))))
!(get-state (new-state (+ 1 a)))
!(get-state (new-state sym))
!(get-state (new-state ()))
!(collapse (new-state (Error x y)))
!(let $x (quote (+ 1 2)) (get-state (new-state $x)))

; The operand is any program: a condition, a binding, a match, a tuple.
(row (+ 1 2))
(row 7)
!(get-state (new-state (if (== (two) 2) (two) (many))))
!(get-state (new-state (case (two) ((2 (+ 5 5)) ($_ 0)))))
!(collapse (get-state (new-state (let $x (many) (+ $x 10)))))
!(collapse (get-state (new-state (collapse (many)))))
!(collapse (get-state (new-state (match &self (row $r) (quote $r)))))
!(collapse (match &self (row $x) (get-state (new-state $x))))
!(collapse (get-state (new-state ((two) (many)))))
!(collapse (get-state (new-state (Cons (two) (Cons (+ 1 2) Nil)))))
!(collapse (let $new new-state (get-state ($new (+ 1 2)))))
!(collapse (map-atom (1 2) $x (new-state (+ $x 1))))

; A list that the operand gives, and code that it builds: the code is evaluated
; before the state holds it.
(: nums (-> Number Expression))
(= (nums $n) ($n (two)))
!(collapse (new-state (cdr-atom (a b))))
!(collapse (new-state (map-atom (1 2) $x (+ $x 1))))
!(collapse (new-state (nums 1)))
!(collapse (let $s (new-state (nums 1)) (get-type $s)))
!(collapse (new-state (cons-atom + (1 2))))
!(collapse (let $q (many) (new-state (cons-atom + ($q 1)))))
!(collapse (new-state (cons-atom unknown ((two)))))
!(collapse (new-state (cons-atom quote ((two)))))
!(collapse (new-state (cons-atom empty ())))

; What a part of the operand binds holds in all of it.
!(collapse (new-state (pair $x (let $x 5 done))))
!(collapse (let ($u $v) (5 6) (new-state (pair $u (+ $v (two))))))

; What a call binds of its caller's variables stays bound beside the state it
; makes, of a value as of a computed operand.
(= (refs a) (new-state 7))
(= (refs b) (new-state (two)))
(key a 1)
(key b (two))
!(collapse (let $s (refs $which) ($which (get-state $s))))
!(collapse ($which (get-state (refs $which))))
!(collapse (let $s (new-state (refs $which)) ($which (get-state (get-state $s)))))
!(collapse (let $s (new-state (match &self (key $k $v) (at $k $v))) ($k (get-state $s))))
!(collapse (let $s (let $x (match &self (key $k $v) $v) (new-state $x)) ($k (get-state $s))))

; The value gives the content its type, and the type decides what may follow.
(: Red Color)
(: paint (-> Color Color))
(= (paint $x) $x)
!(bind! &s (new-state (two)))
!(get-state &s)
!(get-type &s)
!(change-state! &s (+ (get-state &s) 1))
!(collapse (change-state! &s "three"))
!(bind! &c (new-state (paint Red)))
!(get-state &c)
!(get-type &c)
!(collapse (change-state! &c 5))

; A state of a state, and a space that a state holds.
!(collapse (get-state (get-state (new-state (new-state (many))))))
!(bind! &sp (new-state (new-space)))
!(let $space (get-state &sp) (add-atom $space (fact 1)))
!(let $space (get-state &sp) (collapse (get-atoms $space)))

; Functions that make states, with and without a type, and through a variable.
(: counter (-> Number (StateMonad Number)))
(= (counter $n) (new-state (+ $n 1)))
(= (app $f $x) ($f $x))
(= (through $x) (let $s (new-state (+ $x 1)) (get-state $s)))
(: held (-> Atom %Undefined%))
(= (held $x) (get-state (new-state $x)))
!(collapse (counter (many)))
!(collapse (get-state (app counter 4)))
!(collapse (get-state (app new-state (two))))
!(through 4)
!(held (+ 1 2))
(= (down $n) (if (== $n 0) done (let $s (new-state (- $n 1)) (down (get-state $s)))))
!(down 50)
(= (deep $n) (if (== $n 0) 0 (get-state (new-state (+ 1 (deep (- $n 1)))))))
!(deep 50)

; An operand is evaluated once, also where its value is read twice, and a value
; is not evaluated again.
!(bind! &ticks (new-state 0))
(= (tick) (change-state! &ticks (+ 1 (get-state &ticks))))
!(collapse (let $s (new-state (let $_ (tick) read)) ((get-state $s) (get-state $s))))
!(get-state &ticks)
!(collapse (let $x (let $_ (tick) read) (get-state (new-state $x))))
!(get-state &ticks)
!(collapse (let $x (quote (tick)) (get-state (new-state $x))))
!(get-state &ticks)

; An operand that is refused, or whose value is an error, makes no state.
(: a A)
(: b B)
(: on-a (-> A A))
(= (on-a $x) $x)
(= (fails) (Error (fails) reason))
!(collapse (new-state (on-a b)))
!(collapse (new-state (+ 1 "s")))
!(collapse (new-state (fails)))
!(collapse (new-state (/ 1 0)))
!(collapse (new-state))
!(collapse (new-state 1 2))
