; Accounted one-step behaviour of the cost profile; see lib/lts/rho/cost.metta.
!(import! &self lts:rho)

; The process is computed once, by the call.  The native operation answers one
; form (superpose STEPS), or an Error.
(= (lts:rho:cost:steps $state)
   (case (__cetta_lib_lts_rho_cost_steps $state)
     ((($form $steps) (superpose $steps))
      ($error $error))))
(= (lts:rho:cost:causal-trace $state) (__cetta_lib_lts_rho_cost_causal_trace $state))
(= (lts:rho:cost:causal-prefix $fuel $search-fuel $state)
   (__cetta_lib_lts_rho_cost_causal_prefix $fuel $search-fuel $state))

; An Error is a value here, so one equation covers both cases of a record.
(: lts:rho:cost:step-cost (-> Atom %Undefined%))
(= (lts:rho:cost:step-cost $step)
   (case $step
     (((lts:rho:cost:step $cost $state) $cost)
      ($other (lts:rho:cost:no-record (lts:rho:cost:step-cost $other))))))
(: lts:rho:cost:step-state (-> Atom %Undefined%))
(= (lts:rho:cost:step-state $step)
   (case $step
     (((lts:rho:cost:step $cost $state) $state)
      ($other (lts:rho:cost:no-record (lts:rho:cost:step-state $other))))))
(: lts:rho:cost:no-record (-> Atom %Undefined%))
(= (lts:rho:cost:no-record $call) (Error $call "expected lts:rho:cost:step record"))

(= (lts:rho:cost:transitions $state)
   (case (lts:rho:cost:steps $state)
     (((lts:rho:cost:step $cost $next) $next)
      ($error $error))))
(= (lts:rho:cost:trace-2 $state) (lts:trace-2 lts:rho:cost:transitions $state))
(= (lts:rho:cost:is-normal-form $state) (lts:is-normal-form lts:rho:cost:transitions $state))
(= (lts:rho:cost:is-can-step $state) (lts:is-can-step lts:rho:cost:transitions $state))
