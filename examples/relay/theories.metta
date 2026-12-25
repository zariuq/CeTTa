!(import! &self set)
!(import! &self set (hotg:power-claim identity:walk))
!(import! &self theory)

!(bind! &q (quote (proves Initial (In EmptySet Infinity))))
!(bind! &p (theory:article (theory:derive Common &q 500)))
!(theory:replay Foundation &q &p 500)
!(theory:replay Compact &q &p 500)
!(theory:replay Common (quote (proves Initial (In Infinity EmptySet))) &p 500)

!(theory:check Foundation (set:no-self-members) 5000)
!(theory:check Common (set:no-self-members) 5000)
!(theory:check Aczel (set:loop-claim EmptySet) 5000)
!(theory:check Foundation (set:loop-claim EmptySet) 5000)
!(theory:check Compact (set:universal-claim) 5000)
!(theory:check Compact (quote (positive (TestAt (fn x (Implies (In x x) Falsehood))))) 5000)
!(theory:check HOTG (hotg:power-claim) 5000)
!(theory:check Dependent (identity:walk) 5000)
!(theory:check Dependent (quote (has (fn x Nat (quote x)) (Pi y Nat (Code Nat)))) 5000)

; Hide the expected output. The answer must be reconstructed, then
; checked again against the proof before it can be displayed.
!(theory:show (theory:infer Dependent (quote (has (fn x Nat (Refl x)))) 500))
!(theory:show (theory:infer HOTG (quote (proves UniverseIn)) 500))
!(let (proves $term $claim) (hotg:power-claim)
   (theory:show (theory:infer HOTG (quote (proves $term)) 5000)))
