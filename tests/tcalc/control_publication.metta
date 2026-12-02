; A checked agenda result admits a request to a shared-space transaction.
; The logical observation refers to the immutable source module. Authorization
; to consume a ticket and the absence of a prior publication are checked live.
!(import! &self "../../lib/tcalc_gslt_control.metta")
!(import! &self (library lib_tcalc_control))
!(bind! &requests (new-space))
!(bind! &proofs (new-space))
!(add-atom &requests (ticket))

(= (publish-goal $observation $goal)
   (case (tcalc:control-observe $observation "tests/tcalc/modules/control/ScopedImplication.module"
            "" LNil (agenda (judgment "Proves") (holds "Yes")) "Judgment" $goal)
     (((observed yes)
       (tcalc:commit-first
         ((take &requests (ticket)) (absent &proofs (certified)) (make &proofs (certified)))
         published))
      ($verdict $verdict))))

!(publish-goal (observe) "\"Proves\"(\"Empty\", \"P\")")
!(publish-goal (observe (fuel 1)) "\"Proves\"(\"Empty\", \"Imp\"(\"P\", \"P\"))")
!(before (collapse (get-atoms &requests)) (collapse (get-atoms &proofs)))
!(publish-goal (observe) "\"Proves\"(\"Empty\", \"Imp\"(\"P\", \"P\"))")
!(after (collapse (get-atoms &requests)) (collapse (get-atoms &proofs)))
