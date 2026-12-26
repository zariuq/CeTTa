; A process is computed once, by the call of the function that takes it.  A
; deferred payload is computed when it is received, and its answer is a value.
!(import! &self rhometta)
!(import! &self lts:rho)
!(import! &self lts:rho:cost)
!(import! &self io:rho)

(= (name) (rho:quote rho:nil))
(= (meet $payload)
   (rho:par (rho:send (name) $payload) (rho:recv (name) $x (rho:drop $x))))
(= (told $word $process) (let $_ (println! $word) $process))
(= (always $state) true)

; The channel is a call, in the process or in an equation.
!(println! (written (collapse (rhometta:transitions
   (rho:par (rho:recv (name) $m (rho:drop $m)) (rho:send (name) rho:nil))))))
!(println! (io-channel (collapse (rhometta:transitions
   (rho:par (rho:recv (io:rho:channel 7) $m (rho:drop $m)) (rho:send (io:rho:channel 7) rho:nil))))))
!(println! (by-equation (collapse (rhometta:transitions (meet rho:nil)))))
!(println! (alone (collapse (rhometta:transitions (rho:send (name) rho:nil)))))
(= (steps-of-meeting) (collapse (rhometta:transitions (meet rho:nil))))
!(println! (in-a-body (steps-of-meeting)))
!(println! (bound-first (let $p (meet rho:nil) (collapse (rhometta:transitions $p)))))

; Each word is printed once: the process at the call, the payload when received.
!(println! (made-once (collapse (rhometta:transitions (told process (meet rho:nil))))))
!(println! (asked-once (rhometta:is-can-step (told question (meet rho:nil)))))
!(println! (payload-once (rhometta:run-canonical (meet (rhometta:eval (told payload 5))))))
!(println! (never-received (collapse (rhometta:transitions
   (rho:send (name) (rhometta:eval (told unheard 5)))))))

!(println! (run (collapse (rhometta:run (meet (rhometta:eval (+ 1 2)))))))
!(println! (canonical (rhometta:run-canonical (meet (rhometta:eval (+ 1 2))))))
!(println! (values (rhometta:values (rhometta:run (meet (rhometta:eval (+ 1 2)))))))
!(println! (error-value (rhometta:values (rhometta:run (meet (rhometta:eval (Error a b)))))))

!(println! (normal-form (rhometta:is-normal-form (meet rho:nil)) (rhometta:is-normal-form rho:nil)))
!(println! (can-step (rhometta:is-can-step (meet rho:nil)) (rhometta:is-can-step rho:nil)))
!(println! (box (let $p (meet rho:nil) (lts:box rhometta:transitions always $p))))
!(println! (no-process (collapse (rhometta:is-normal-form (unknown)))))

; The strict core and the accounted steps.
!(println! (core (collapse (lts:rho:transitions (meet rho:nil))) (lts:rho:is-normal-form (meet rho:nil))))
!(println! (core-stuck (collapse (lts:rho:transitions rho:nil)) (lts:rho:is-can-step rho:nil)))
!(println! (core-unknown (collapse (lts:rho:transitions (unknown)))))
(= (purse $owner) (rho:cost:purse pay (rho:cost:stack-cons $owner rho:cost:stack-empty)))
(= (paid)
   (rho:cost:par
     (rho:cost:signed
       (rho:par (rho:recv pay $m (rho:cost:signed rho:nil cont))
                (rho:send pay (rho:cost:signed rho:nil payload)))
       alice)
     (purse alice)))
!(println! (accounted (collapse (lts:rho:cost:steps (paid)))))
!(println! (residual (collapse (lts:rho:cost:transitions (paid)))))
!(println! (accounted-can-step (lts:rho:cost:is-can-step (paid)) (lts:rho:cost:is-can-step (purse alice))))
!(println! (record (lts:rho:cost:step-cost (lts:rho:cost:step a b)) (lts:rho:cost:step-state (lts:rho:cost:step a b))))
!(println! (no-record (collapse (lts:rho:cost:step-cost a))))
