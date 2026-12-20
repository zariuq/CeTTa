!(import! &self prime/crossdialect/native/search_observation.metta)
; Check the numeric update in the original theory. Its HE-style proof
; constructors lack the explicit parameters required for a native witness.
; The typed recursive proof and retention across incomplete searches are
; exercised in prime/crossdialect/native/search_pln_multi.metta.
!(import! &self ../showcase/nil_pln_core.metta)
(: P Atom)
(: Q Atom)
(: p2 (⊷ P (S (S Z)) True))
(: q2 (⊷ Q (S (S Z)) False))
(: p7 (⊷ P (S (S (S (S (S (S (S Z))))))) True))
(: q7 (⊷ Q (S (S (S (S (S (S (S Z))))))) True))
!(inc-pos-count (STV 0.0 0.5))
!(native-search:observe &self
 (search-inhabitants &self
  (≞ (→ P Q)
     (ETV (ECons (S (S (S (S (S (S (S Z))))))) (ECons (S (S Z)) ENil))
          (STV 0.5 0.6666666666666666)))
  5 2000000 20))
