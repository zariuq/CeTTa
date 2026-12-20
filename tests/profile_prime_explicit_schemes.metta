(: Nat (u 0))
(: SchemeP (-> (u 0) (u 0)))
(: RigidP (-> (u 0) (u 0)))
; Scheme metadata alone cannot certify an open term as a native proof.
(: RigidWitness (RigidP $x))
(: SchemeWitness (SchemeP $x))
(type-scheme SchemeWitness)

!(search-first-inhabitant &self (RigidP Nat) 1 10000)
!(search-first-inhabitant &self (SchemeP Nat) 1 10000)

(= (inspect-proof-set (typing-search $status $depth $reason $proofs $stats))
   (Search $status $depth $reason $proofs))
!(inspect-proof-set (search-inhabitants &self (SchemeP $query) 1 10000 2))

; An explicit binder makes the parameter and both substitutions observable.
!(bind! &s (new-space))
!(add-atom &s (: Nat (u 0)))
!(add-atom &s (: Bool (u 0)))
!(add-atom &s (: SchemeP (-> (u 0) (u 0))))
!(add-atom &s (: SchemeWitness (-> (T : (u 0)) (SchemeP T))))
!(add-atom &s (chaining-rule SchemeWitness))
!(search-first-inhabitant &s (SchemeP Nat) 1 100000)
; The receipt must preserve distinct query and elaboration substitutions.
!(inspect-proof-set (search-inhabitants &s (SchemeP $query) 1 100000 3))
!(type:check &s (SchemeWitness Nat) (SchemeP Nat))
!(type:check &s (SchemeWitness Nat) (SchemeP Bool))
