; A route from 0 to 2 with a stop at 1.
!(include "itinerary.metta")

!(let $p &trip (module:query &m (quote (rec.reverse zero (succ (succ zero)) $p))))
!(let $p &trip (module:query &m (quote (rec.reverse (succ (succ zero)) zero
  (rec.reverse zero (succ (succ zero)) $p)))))

; Ask about all routes. The two recursive hypotheses have different indices.
!(bind! &question (quote (theorem return (a b : Nat) (p : (Route a b))
    (== (rec.reverse b a (rec.reverse a b p)) p))))
!(bind! &trial (auto &m ByConstructors &question))
!(take &trial 1 1)
!(bind! &result (take &trial 4 2000000))
!(bind! &claim (let (Page ((Proved (Definition $T $_))) complete) &result $T))
!(bind! &proof (let (Page ((Proved (Definition $_ $p))) complete) &result $p))
!(Proof (road:check &m &proof &claim))

; For loops at station zero, two turns can now compute away locally.
!(bind! &loops (module:install (loop:source &program &claim &proof zero)))
!(bind! &home (region:open &loops Home (quote (Route zero zero)) (quote (cancel))))
!(bind! &twice (quote (fn p (Route zero zero) (Ref turn (Ref turn p)))))
!(bind! &same (quote (Pi p (Route zero zero) (Id (Route zero zero) (Ref turn (Ref turn p)) p))))
!(Outside (road:check &loops (quote (fn p (Route zero zero) (Refl p))) &same))
!(bind! &derived (let $t &twice (region:derive &loops &home (quote (type:normal $t)))))
!(let (Derived $answer $certificate) &derived
    (Inside $answer (Replay (road:check &loops $certificate &same))))

; The receiver asks about every pair of stations.
!(bind! &article (road:export &m &proof &claim &journey))
!(let $doc &article
   (if (== (get-metatype $doc) Grounded)
      (lean:check-ndjson (lean:theory sealed) $doc) $doc))
