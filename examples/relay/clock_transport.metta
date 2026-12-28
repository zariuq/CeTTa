; Transport of Material.module judgments across set profiles through
; their common fragment, anchored on an ordinary tick/tock clock.
!(import! &self set)
!(import! &self set (hotg:power-claim))
!(import! &self theory)
!(import-as! &self set-transport transport)

; 1. Profile partial order from compiled GSLT blocks: three maximal
;    profiles, shared common fragments, and no single ambient maximum.
!(ProfileOrder
   (transport:profiles)
   (transport:maximal-profiles)
   (transport:ambient-maximum)
   (transport:common-extensions Foundation Aczel)
   (transport:common-extensions Common Compact)
   (transport:common-fragment Foundation Aczel)
   (transport:common-fragment Aczel Compact)
   (transport:common-fragment Foundation HOTG))

; 2. The same tick/tock clock graph under plural membership readings:
;    tick = {tock, {}}, tock = {tick}, empty = {}.
!(bind! &clock-tick (Picture 0 ((1 2) (0) ())))
!(bind! &clock-tock (Picture 1 ((1 2) (0) ())))
!(bind! &clock-zero (Picture 2 ((1 2) (0) ())))
!(bind! &clock-four (Picture 0 ((1 3) (2) (1 3) ())))

!(bind! &tick (set:interpret &clock-tick aczel))
!(bind! &tock (set:interpret &clock-tock aczel))
!(bind! &zero-in-clock (set:interpret &clock-zero aczel))
!(bind! &tick4 (set:interpret &clock-four aczel))

!(ClockReadings
   (set:member &tick &tock)
   (set:member &tock &tick)
   (set:member &tick &tick)
   (set:equal &tick &tick4)
   (set:interpret &clock-tick foundation)
   (set:interpret &clock-zero foundation))

; Carry finite picture certificates while keeping origin and target visible.
!(let* (($m-cert (set:explain (Member &tick &tock)))
        ($z-cert (set:explain (Equal &zero-in-clock (set:empty)))))
   (ClockPictureCarry
     (transport:reading Member &tick &tock $m-cert compact)
     (transport:reading Member &tick &tock $m-cert foundation)
     (transport:reading Equal &zero-in-clock (set:empty) $z-cert foundation)
     (transport:reading Equal &zero-in-clock (set:empty) $z-cert common)))

; 3. Real common set-law judgment through Shared: forall a b. {a,b} = {b,a}.
;    Derived once in Aczel, transported and independently verified at all 6 profiles.
!(bind! &pair-comm
   (quote (proves
     (Generalize (fn a (Generalize (fn b
       (Ext (PairSet a b) (PairSet b a)
         (fn x (Assume (In x (PairSet a b))
           (fn h (PairIntro x b a
             (Cases (PairElim h)
               (fn l (Right (Same x b) l))
               (fn r (Left r (Same x a))))))))
         (fn y (Assume (In y (PairSet b a))
           (fn h (PairIntro y a b
             (Cases (PairElim h)
               (fn l (Right (Same y a) l))
               (fn r (Left r (Same y b)))))))))))))
     (All (fn a (All (fn b (Same (PairSet a b) (PairSet b a)))))))))

!(bind! &pair-comm-art (theory:article (theory:derive Aczel &pair-comm 5000)))
!(CommonSharedLaw
   (map-atom (Shared Common Foundation Aczel Compact HOTG) $target
     (let $pkt (transport:judgment Aczel $target &pair-comm &pair-comm-art 5000)
       (case $pkt
         (((Transported (Origin $o) (Via $v) (Target $t) (Support $s) $c $a)
           (Crossing $o $v $t $s (transport:verify $pkt 5000)))
          ($other $other))))))

; 4. Real Common-fragment judgment: EmptySet in {x in Infinity | x = EmptySet}.
;    Crosses Common, Foundation, Aczel, HOTG; refused at Compact and Shared.
!(bind! &sep-empty
   (quote (proves
     (Restrict (fn x (Same x EmptySet)) Initial (Reflexive EmptySet))
     (In EmptySet (Separate Infinity (fn x (Same x EmptySet)))))))
!(bind! &sep-empty-art (theory:article (theory:derive Aczel &sep-empty 5000)))
!(CommonConstructiveLaw
   (map-atom (Common Foundation HOTG Compact Shared) $target
     (let $pkt (transport:judgment Aczel $target &sep-empty &sep-empty-art 5000)
       (case $pkt
         (((Transported (Origin $o) (Via $v) (Target $t) (Support $s) $c $a)
           (Crossing $o $v $t $s (transport:verify $pkt 5000)))
          ($blocked $blocked))))))

; 5. AFA-only cyclic clock proof: (tock in tick) and (tick in tock).
;    Verified in Aczel; refused at Foundation, HOTG, Common, and Compact.
!(let* (((proves $pf1 $f1) (set:edge-claim &tick 0))
        ((proves $pf2 $f2) (set:edge-claim &tock 0))
        ($cycle (quote (proves (Conjoin $pf1 $pf2) (Both $f1 $f2))))
        ($art (theory:article (theory:derive Aczel $cycle 60000))))
   (ClockCycleCrossing
     (transport:verify (transport:judgment Aczel Aczel $cycle $art 60000) 60000)
     (transport:judgment Aczel Foundation $cycle $art 60000)
     (transport:judgment Aczel HOTG $cycle $art 60000)
     (transport:judgment Aczel Compact $cycle $art 60000)))

; Signature-leakage counterexample: uses only Shared rule Refl, yet names
; the Aczel-only constructor Decorate, so crossing through Common fails.
!(transport:derive Aczel Foundation
   (quote (proves (Reflexive (Decorate EmptySet EmptySet EmptySet))
                  (Same (Decorate EmptySet EmptySet EmptySet) (Decorate EmptySet EmptySet EmptySet))))
   5000)

; 6. Foundation-only theorem directly refuting 2-cycles:
;    forall x y. x in y -> y in x -> bottom.
;    Crosses Foundation -> HOTG; refused at Aczel, Common, and Compact.
!(bind! &no-two-cycle
   (quote (proves
     (SetInduction (fn z (All (fn y (Implies (In z y) (Implies (In y z) Falsehood)))))
       (fn x (Assume (All (fn w (Implies (In w x)
                       (All (fn u (Implies (In w u) (Implies (In u w) Falsehood)))))))
         (fn ih (Generalize (fn y (Assume (In x y)
           (fn hxy (Assume (In y x)
             (fn hyx (Apply (Apply (Specialize (Apply (Specialize ih y) hyx) x) hyx) hxy)))))))))))
     (All (fn x (All (fn y (Implies (In x y) (Implies (In y x) Falsehood)))))))))
!(bind! &no-two-cycle-art (theory:article (theory:derive Foundation &no-two-cycle 5000)))
!(FoundationNoTwoCycle
   (transport:verify (transport:judgment Foundation HOTG &no-two-cycle &no-two-cycle-art 5000) 5000)
   (transport:judgment Foundation Aczel &no-two-cycle &no-two-cycle-art 5000)
   (transport:judgment Foundation Common &no-two-cycle &no-two-cycle-art 5000)
   (transport:judgment Foundation Compact &no-two-cycle &no-two-cycle-art 5000))

; 7. Compact-only and HOTG-only obstructions: neither crosses out of its profile.
!(ProfileObstructions
   (transport:verify (transport:derive Compact Compact (set:universal-claim) 5000) 5000)
   (transport:derive Compact Foundation (set:universal-claim) 5000)
   (transport:derive Compact Aczel (set:universal-claim) 5000)
   (transport:verify (transport:derive HOTG HOTG (hotg:power-claim) 5000) 5000)
   (transport:derive HOTG Foundation (hotg:power-claim) 5000)
   (transport:derive HOTG Aczel (hotg:power-claim) 5000))
