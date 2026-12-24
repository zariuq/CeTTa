; One question, several who may answer it, one answer.  The question is a Relay
; port; a rule of this language waits there, and the first answer wakes it.
!(import! &self languages)
!(import! &self waiting)
!(in relay (import! &self relay_math))
!(in relay (import! &self relay_channels))
!(let $port (in relay (port:open (math:freeze) sample
     (quote (AskFor Nat (fn i Nat Nat) Nat zero (fn x (Return Nat (fn i Nat Nat) Nat (succ x)))))))
   (add-atom &self (port $port)))
; Who may answer, and with what: the right is good for one answer.
!(match &self (port $port)
   (let $right (in relay (port:grant $port east zero)) (add-atom &self (right east $right))))
!(match &self (port $port)
   (let $right (in relay (port:grant $port west (succ zero))) (add-atom &self (right west $right))))
!(match &self (port $port)
   (let $right (in relay (port:grant $port north zero)) (add-atom &self (right north $right))))
; An answer of another type gets no right.
!(match &self (port $port)
   (let $none (in relay (port:grant $port south (Sort 0))) (println! (south $none))))
; A right can be taken back before it is used.
!(match &self (, (port $port) (right north $right))
   (let $gone (in relay (port:revoke $port $right)) (println! (revoked north))))
; Nobody has answered: the rule waits.
!(match &self (port $port)
   (let* (($world (in relay (port:space $port)))
          ($waits (await (transform $world (read (Delivered $label $who $asked $answer))
                     (println! (answered by $who with $answer))))))
     (println! (waits $waits))))
!(match &self (right north $right)
   (let $refused (in relay (commit $right (propose $right))) (println! (north $refused))))
!(println! nobody-yet)
!(match &self (right east $right)
   (let $sent (in relay (commit $right (propose $right))) (println! (east $sent))))
; The one who comes too late finds no question any more.
!(match &self (right west $right)
   (let $late (in relay (propose $right)) (println! (west $late))))
; The answer continues the program that asked.
!(match &self (port $port)
   (let $next (in relay (port:receive $port)) (println! $next)))
!(match &self (port $port)
   (let $closed (in relay (port:read $port)) (println! $closed)))
!(match &self (port $port)
   (let* (($world (in relay (port:space $port))) ($left (collapse (get-atoms $world))) ($rules (collapse (get-atoms (waiting $world)))))
     (println! (left $left still-waiting $rules))))
