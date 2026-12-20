; Laws of proof-term acceptance in lib_atp: a term is accepted for a goal when
; the goal is among the types get-type-space gives it.  Each law prints one
; (pass NAME) or (fail NAME); the gate counts passes.

!(import! &self (library lib_atp))

(= (law $name $holds)
   (if $holds (println! (pass $name)) (println! (fail $name))))

!(bind! &kb (new-space))
!(add-atom &kb (: ph Type))
!(add-atom &kb (: ps Type))
!(add-atom &kb (: ch Type))
!(add-atom &kb (: impl (-> Type Type Type)))
!(add-atom &kb (: h1 ph))
!(add-atom &kb (: h2 ps))
!(add-atom &kb (: h3 (impl ph (impl ps ch))))
!(add-atom &kb (: ax-mp (-> $a (impl $a $b) $b)))

!(law modus-ponens-accepted (== (atp:check-proof &kb (ax-mp h2 (ax-mp h1 h3)) ch) accept))
!(law swapped-arguments-rejected (== (atp:check-proof &kb (ax-mp (ax-mp h1 h3) h2) ch) reject))
!(law intermediate-goal-accepted (== (atp:check-proof &kb (ax-mp h1 h3) (impl ps ch)) accept))
!(law other-goal-rejected (== (atp:check-proof &kb (ax-mp h1 h3) ch) reject))

; Typing this term would need $ph = (neg $ph).
!(bind! &cyclic (new-space))
!(add-atom &cyclic (: Target Type))
!(add-atom &cyclic (: neg (-> Type Type)))
!(add-atom &cyclic (: impl (-> Type Type Type)))
!(add-atom &cyclic (: pm2.24ii (-> $ph (neg $ph) $ps)))
!(add-atom &cyclic (: pm2.18i (-> (impl (neg $ph) $ph) $ph)))
!(add-atom &cyclic (: notnotr (impl (neg (neg $ph)) $ph)))
!(add-atom &cyclic (: notnot (impl $ph (neg (neg $ph)))))
!(law cyclic-binding-rejected
   (== (atp:check-proof &cyclic (pm2.24ii (pm2.18i notnot) (pm2.18i notnotr)) Target) reject))

!(law knowledge-space-required (== (atp:check-proof no-space h1 ph) reject))
