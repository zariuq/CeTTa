; This process knows the requests. Only the two derivations cross to
; the verifier. Both use a shared table local to the individual packet.
!(import! &self theory)
!(bind! &good (quote (has (proof:AtHome (proof:Initial Here)) zero Nat)))
!(bind! &under (quote (has (fn x Nat (fn y Bool x)) (Pi x Nat (Pi y Bool Nat)))))
!(let* (((Evidence $name0 $goal0 $p $t0) (theory:shared DependentProofs &good 5000))
        ((Derived $name1 $goal1 $q) (theory:request Dependent &under 60000 (Shared Discover))))
   (quote (Witnesses $p $q)))
