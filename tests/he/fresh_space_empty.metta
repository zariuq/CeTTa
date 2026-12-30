; In a fresh `(new-space)` without library equations, `(empty)` has no
; equation and stays `(empty)`, while respecting `Atom` demand, declared
; type refusals, and equations added to that space.
!(bind! &s (new-space))
!(collapse (metta (empty) %Undefined% &s))
!(metta (empty) Atom &s)
!(bind! &t (new-space))
!(add-atom &t (: empty (-> String)))
!(collapse (metta (empty) Number &t))
!(bind! &u (new-space))
!(add-atom &u (= (empty) custom))
!(metta (empty) %Undefined% &u)
