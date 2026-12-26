; Rhometta over the native rho reducer; see lib/rhometta.metta.
!(import! &self (library rho))
!(import! &self (library lts))

; The process is computed once, by the call.  A deferred payload is kept as written.
(: rhometta:eval (-> Atom Atom))
(= (rhometta:eval $payload) (rho:eval-payload (quote $payload)))

(= (rhometta:transitions $state) (__cetta_lib_rhometta_transitions $state))
(= (rhometta:run $state) (__cetta_lib_rhometta_run $state))
(= (rhometta:run-canonical $state) (__cetta_lib_rhometta_run_canonical $state))
(= (rhometta:values $state) (__cetta_lib_rhometta_values $state))
(= (rhometta:trace-2 $state) (lts:trace-2 rhometta:transitions $state))
(= (rhometta:is-normal-form $state) (lts:is-normal-form rhometta:transitions $state))
(= (rhometta:is-can-step $state) (lts:is-can-step rhometta:transitions $state))
