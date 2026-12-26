; A deferred payload reads the spaces, states and equations that the program
; has when the payload is received.  What it writes only the payload sees.
!(import! &self rhometta)

(edge a b)
(edge b c)
(edge b c)
(= (double $n) (* 2 $n))
(= (next $from) (match &self (edge $from $to) $to))
(= (stock $kind) (match &stock (item $kind $n) $n))
(= (small) 1)
(= (small) 2)

!(bind! &stock (new-space))
!(add-atom &stock (item apple 3))
!(add-atom &stock (item pear 4))
!(add-atom &stock (price pear 20))
!(bind! &counter (new-state 10))

; One pattern: in a space with a name, in the program's own space, in a call.
!(println! (named-space (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (match &stock (item $kind $n) ($kind $n))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (own-space (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (match &self (edge b $to) $to)))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (without-variables (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (match &stock (item apple 3) three-apples)))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (called (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (stock pear)))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (called-twice (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (next (next a))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))

; Several patterns, a count, the first answer, all atoms.
!(println! (joined (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (match &stock (, (item $kind $n) (price $kind $each)) (cost $kind (* $n $each)))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (joined-own-space (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (match &self (, (edge a $b) (edge $b $c)) (path a $b $c))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (counted (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (length (collapse (match &self (edge $from $to) $to)))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (first-answer (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (once (match &self (edge b $to) $to))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (all-atoms (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (get-atoms &stock)))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))

; The operations of the language answer as they do outside a payload.
!(println! (sorted (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (sort (collapse (match &stock ($what $kind $n) $n)))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (no-answer (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (case (match &stock (item plum $n) $n) ((Empty none) ($n $n)))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (taken-apart (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let ($kind $n) (match &stock (item $what $many) ($what $many)) (bag $n $kind))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (body-of-an-equation (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (match &self (= (small) $body) (small-is $body))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))

; Equations, a state, a space that a variable holds, a space the payload makes.
!(println! (equations (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (double (small))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (state (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (+ 1 (get-state &counter))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(let $box (new-space) (let $done (add-atom $box (held 7))
   (println! (held-space (collapse (rhometta:run
      (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (match $box (held $x) $x)))
               (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))))
!(println! (made-space (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $box (new-space) (let $done (add-atom $box (held 8)) (match $box (held $x) $x)))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))

; A write is seen by the payload that made it, and by nothing else.
!(println! (added (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $done (add-atom &stock (item fig 5)) (collapse (match &stock (item $kind $n) $kind)))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (removed (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $done (remove-atom &stock (item pear 4)) (collapse (match &stock (item $kind $n) $kind)))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (added-and-joined (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $done (add-atom &stock (price apple 10))
                  (collapse (match &stock (, (item $kind $n) (price $kind $each)) (cost $kind (* $n $each)))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (equation-added (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $done (add-atom &self (= (double $n) (twice $n))) (collapse (double 6)))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (state-changed (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $done (change-state! &counter 11) (+ 1 (get-state &counter)))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (emptied (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $done (collapse (match &stock (item $kind $n) (remove-atom &stock (item $kind $n))))
                  (left (collapse (match &stock (item $kind $n) $kind))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (two-payloads (collapse (rhometta:run
   (rho:par (rho:par (rho:send (rho:quote rho:nil)
                        (rhometta:eval (let $done (add-atom &stock (item fig 5)) (writer (length (collapse (get-atoms &stock)))))))
                     (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))
            (rho:par (rho:send (rho:quote (rho:drop (rho:quote rho:nil)))
                        (rhometta:eval (reader (collapse (match &stock (item $kind $n) $kind)))))
                     (rho:recv (rho:quote (rho:drop (rho:quote rho:nil))) $z (rho:drop $z))))))))
!(println! (unchanged (collapse (get-atoms &stock)) (collapse (double 6)) (get-state &counter)))

; A payload without an answer is not received: the process stays as it is.
!(println! (nothing-found (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (match &self (edge c $to) $to)))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (no-such-pair (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (match &self (, (edge $a $b) (edge $b $a)) $a)))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))

; Payloads that run side by side read one space of many facts, each without the
; fact that it has removed.
!(bind! &many (new-space))
(= (fill $i $n) (if (< $i $n) (let $done (add-atom &many (n $i)) (fill (+ $i 1) $n)) filled))
!(fill 0 5000)
(= (left-without $i)
   (rhometta:run
      (rho:par (rho:send (rho:quote rho:nil)
                  (rhometta:eval (let $done (remove-atom &many (n $i))
                     (length (collapse (match &many (n $any) $any))))))
               (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))
!(println! (side-by-side (collapse (hyperpose ((left-without 1) (left-without 2) (left-without 3) (left-without 4))))))

; Removals from such a space where it holds one of its facts twice.
(= (left-without-both $i $j)
   (rhometta:run
      (rho:par (rho:send (rho:quote rho:nil)
                  (rhometta:eval (let* (($a (remove-atom &many (n $i))) ($b (remove-atom &many (n $j))))
                     (length (collapse (match &many (n $any) $any))))))
               (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))
!(add-atom &many (n 17))
!(println! (one-held-twice (left-without-both 1 2) (left-without-both 17 2) (length (collapse (match &many (n $any) $any)))))

; A payload evaluated inside an imported file sees the file's own facts.
!(import! &self rho_payload_import_lib)
!(println! (rho-after-import (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (match &self (fact-of-imported-file $x) (fact $x))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
