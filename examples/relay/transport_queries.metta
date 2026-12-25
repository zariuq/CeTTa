; The same state machine in two readings. Two observations lead to
; a looping state, one to a terminal state. Keep the observation slots.
!(import! &self set)
!(import! &self theory)
!(bind! &s (set:interpret (Picture 0 ((1 1 2) (1) ())) aczel))
!(bind! &t (set:across &s compact))
!(set:across &s foundation)

; Logic programming: return every slot leading to a self-member.
!(let (Witness $slot $x) (set:each &s)
    (if (set:member $x $x) $slot (fail)))

; Functional programming: a one-level report decides emptiness.
; Projecting the deeper reports gives the same two views.
!(bind! &terminal (fn view (== view (set:observe (set:empty) 1))))
!(set:some-at &t 1 &terminal)
!(set:all-at &t 1 &terminal)
!(set:views &s 1)
!(set:image-at &t 2 (fn view (set:project view 1)))

; Check one finite membership certificate under both readings.
!(bind! &loop (set:interpret (Picture 0 ((0))) aczel))
!(bind! &proof (set:explain (Member &loop &s)))
!(let (Carried $op $x $y $e) (set:carry Member &loop &s &proof compact)
    (set:check $op $x $y $e))

; Generate the actual GSLT proof terms from the two edges. Different
; derivations support the same proposition. The receiver reconstructs
; the requested proof term from its own graph and chosen slot.
!(bind! &q (set:edge-claim &s 0))
!(bind! &r (set:edge-claim &s 1))
!(let (proves $f $a) &q (let (proves $g $b) &r
    (SameConclusion (== $a $b) SameProof (== $f $g))))
!(theory:check Aczel &r 60000)
!(bind! &p (theory:article (theory:derive Aczel &q 60000)))
!(theory:replay Aczel &q &p 60000)
!(theory:replay Aczel &r &p 60000)
!(theory:replay Foundation &q &p 60000)

; A one-step chain and a loop agree for one level. A deeper request
; has fewer possible origins. The report alone cannot name either slot.
!(bind! &choice (set:interpret (Picture 0 ((1 2) (1) (3) ())) aczel))
!(let (Witness $slot $x) (set:witnesses &choice (set:observe &loop 1)) $slot)
!(let (Witness $slot $x) (set:witnesses &choice (set:observe &loop 2)) $slot)
!(set:witnesses (set:observe &choice 2) (set:observe &loop 1))
