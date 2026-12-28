; One-step behaviour of the strict-core rho calculus; see lib/lts/rho.metta.
!(import! &self (library rho))
!(import! &self (library lts))

; The process is computed once, by the call.  The native operation answers one
; form (superpose STATES), or an Error.
(= (lts:rho:transitions $state)
   (case (__cetta_lib_lts_rho_transitions $state)
     ((($form $states) (superpose $states))
      ($error $error))))
(= (lts:rho:trace-2 $state) (lts:trace-2 lts:rho:transitions $state))
(= (lts:rho:is-normal-form $state) (lts:is-normal-form lts:rho:transitions $state))
(= (lts:rho:is-can-step $state) (lts:is-can-step lts:rho:transitions $state))
