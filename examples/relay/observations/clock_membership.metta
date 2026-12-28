; Join the marked clock picture tick = {tock, {}}, tock = {tick}
; to the dependent set-reading interface (El, elem, member, the),
; separating equal projected elements with distinct evidence,
; refusing wrong endpoints, edited pictures, and Foundation cycles,
; and distinguishing finite evidence from a proof for all sets.
!(import! &self set)
!(import! &self theory)
!(import-as! &self set-reading reading)
!(import! &self set-reading (Membership El elem member the Subsingleton
                            elem-the the-member the-elem the-independent))
!(import-as! &self set-transport transport)
!(import! &self set-laws (Decides classical-at))
!(import! &self vectors (Vec Cons Nil End end))
!(import! &self vector-index (Fin at-vector))
!(import! &self empty (Void))
!(import! &self identity (cong sym trans))
!(import! &self hedberg (Decision Found Excluded absurd))

; 1. The marked clock picture: 0 = tick = {tock, {}}, 1 = tock = {tick}, 2 = marker = {}.
!(bind! &clock-tick (Picture 0 ((1 2) (0) ())))
!(bind! &clock-tock (Picture 1 ((1 2) (0) ())))
!(bind! &clock-marker (Picture 2 ((1 2) (0) ())))
!(bind! &clock-dup (Picture 0 ((1 1 2) (0) ())))
!(bind! &edited-no-marker (Picture 0 ((1) (0) ())))
!(bind! &edited-self-loop (Picture 0 ((0 1 2) (0) ())))

!(bind! &tick (set:interpret &clock-tick aczel))
!(bind! &tock (set:interpret &clock-tock aczel))
!(bind! &marker (set:interpret &clock-marker aczel))
!(bind! &tick-dup (set:interpret &clock-dup aczel))

; Three-node carrier matching the vertices of the marked clock picture.
(: Clock (Inductive 0 (Sort 0)
   (Constructors (tick Clock) (tock Clock) (marker Clock))))

; Construct a closed dependent Membership relation directly from any
; three-node aczel picture by checking each pair's bisimulation/separation
; certificate. No axioms are generated: the resulting lambda term is
; checked from scratch by type:check at (Ref Membership Clock).
(= (clock:cell-type $rows $i $j)
   (let* (($x (set:interpret (Picture $i $rows) aczel))
          ($y (set:interpret (Picture $j $rows) aczel))
          ($cert (set:explain (Member $x $y))))
     (if (set:check Member $x $y $cert)
       (if (== (set:answer $cert) True) End Void)
       InvalidCert)))

(= (clock:relation-from-picture $pic)
   (case (set:interpret $pic aczel)
     (((Material aczel $root $rows)
       (if (== (size-atom $rows) 3)
         (let* (($c00 (clock:cell-type $rows 0 0))
                ($c01 (clock:cell-type $rows 0 1))
                ($c02 (clock:cell-type $rows 0 2))
                ($c10 (clock:cell-type $rows 1 0))
                ($c11 (clock:cell-type $rows 1 1))
                ($c12 (clock:cell-type $rows 1 2))
                ($c20 (clock:cell-type $rows 2 0))
                ($c21 (clock:cell-type $rows 2 1))
                ($c22 (clock:cell-type $rows 2 2)))
           (quote (fn x (fn y
             (IndG Clock (Params) (fn a (Sort 0))
               (Cases
                 (Case tick (IndG Clock (Params) (fn b (Sort 0))
                   (Cases (Case tick $c00) (Case tock $c01) (Case marker $c02)) (Indices) y))
                 (Case tock (IndG Clock (Params) (fn b (Sort 0))
                   (Cases (Case tick $c10) (Case tock $c11) (Case marker $c12)) (Indices) y))
                 (Case marker (IndG Clock (Params) (fn b (Sort 0))
                   (Cases (Case tick $c20) (Case tock $c21) (Case marker $c22)) (Indices) y)))
               (Indices) x)))))
         (InvalidClock size)))
      ($bad $bad))))

(: InClock (Definition (Ref Membership Clock)
   (fn x (fn y
     (IndG Clock (Params) (fn a (Sort 0))
       (Cases
         (Case tick (IndG Clock (Params) (fn b (Sort 0))
           (Cases (Case tick Void) (Case tock End) (Case marker Void)) (Indices) y))
         (Case tock (IndG Clock (Params) (fn b (Sort 0))
           (Cases (Case tick End) (Case tock Void) (Case marker Void)) (Indices) y))
         (Case marker (IndG Clock (Params) (fn b (Sort 0))
           (Cases (Case tick End) (Case tock Void) (Case marker Void)) (Indices) y)))
       (Indices) x)))))

; Constructive decision and subsingleton proof for plain InClock.
(: decide-clock-in (Definition
   (Pi x Clock (Pi y Clock (Decision (Ref InClock x y))))
   (fn x
     (IndG Clock (Params) (fn a (Pi b Clock (Decision (Ref InClock a b))))
       (Cases
         (Case tick (fn b (IndG Clock (Params) (fn c (Decision (Ref InClock tick c)))
           (Cases (Case tick (Excluded Void (fn p p)))
                  (Case tock (Found End end))
                  (Case marker (Excluded Void (fn p p))))
           (Indices) b)))
         (Case tock (fn b (IndG Clock (Params) (fn c (Decision (Ref InClock tock c)))
           (Cases (Case tick (Found End end))
                  (Case tock (Excluded Void (fn p p)))
                  (Case marker (Excluded Void (fn p p))))
           (Indices) b)))
         (Case marker (fn b (IndG Clock (Params) (fn c (Decision (Ref InClock marker c)))
           (Cases (Case tick (Found End end))
                  (Case tock (Excluded Void (fn p p)))
                  (Case marker (Excluded Void (fn p p))))
           (Indices) b))))
       (Indices) x))))

(: end-path (Definition (Pi p End (Id End p end))
   (fn p (IndG End (Params) (fn q (Id End q end))
     (Cases (Case end (Refl end))) (Indices) p))))
(: unique-end (Definition (Ref Subsingleton End)
   (fn p (fn q (Ref trans End p end q (Ref end-path p) (Ref sym End q end (Ref end-path q)))))))
(: unique-void (Definition (Ref Subsingleton Void)
   (fn p (IndG Void (Params) (fn q (Pi r Void (Id Void q r))) (Cases) (Indices) p))))
(: unique-clock-in (Definition
   (Pi x Clock (Pi y Clock (Ref Subsingleton (Ref InClock x y))))
   (fn x
     (IndG Clock (Params) (fn a (Pi b Clock (Ref Subsingleton (Ref InClock a b))))
       (Cases
         (Case tick (fn b (IndG Clock (Params) (fn c (Ref Subsingleton (Ref InClock tick c)))
           (Cases (Case tick (Ref unique-void))
                  (Case tock (Ref unique-end))
                  (Case marker (Ref unique-void)))
           (Indices) b)))
         (Case tock (fn b (IndG Clock (Params) (fn c (Ref Subsingleton (Ref InClock tock c)))
           (Cases (Case tick (Ref unique-end))
                  (Case tock (Ref unique-void))
                  (Case marker (Ref unique-void)))
           (Indices) b)))
         (Case marker (fn b (IndG Clock (Params) (fn c (Ref Subsingleton (Ref InClock marker c)))
           (Cases (Case tick (Ref unique-end))
                  (Case tock (Ref unique-void))
                  (Case marker (Ref unique-void)))
           (Indices) b))))
       (Indices) x))))

; Check the derived relation against (Ref Membership Clock) and InClock.
!(let $derived (clock:relation-from-picture &clock-tick)
   (DerivedRelation
     (car-atom (type:check $derived (Ref Membership Clock)))
     (car-atom (type:equal (Ref Membership Clock) $derived (Ref InClock)))))

; Check correspondence for all 9 ordered pairs (x, y) including marker:
; picture bisimulation certificate, depth-2/3 finite observation probe,
; InClock normalization, dependent element construction via `the`, and decision.
(= (clock:check-pair $rows $x $i $y $j)
   (let* (($px (set:interpret (Picture $i $rows) aczel))
          ($py (set:interpret (Picture $j $rows) aczel))
          ($cert (set:explain (Member $px $py)))
          ($cert-ok (set:check Member $px $py $cert))
          ($mem (set:answer $cert))
          ($probe (set:probe-view (set:observe $px 2) (set:observe $py 3)))
          ($norm (type:normal (App (App (Ref InClock) $x) $y)))
          ($want-ty (if $mem (Normal (Sort 0) vectors::End) (Normal (Sort 0) empty::Void)))
          ($norm-ok (== $norm $want-ty))
          ($el-tag (car-atom (type:infer (Ref the Clock (Ref InClock) $y $x end))))
          ($el-ok (if $mem (== $el-tag Typed) (== $el-tag Rejected)))
          ($dec (type:normal (Ref decide-clock-in $x $y)))
          ($dec-ok (case $dec
                     (((Normal $t (hedberg::Found $p $w)) $mem)
                      ((Normal $t (hedberg::Excluded $p $w)) (not $mem))
                      ($other False)))))
     (PairCheck $x $y $mem $cert-ok $norm-ok $el-ok $dec-ok $probe)))

(= (clock:check-all-pairs $pic)
   (case (set:interpret $pic aczel)
     (((Material aczel $root $rows)
       (if (== (size-atom $rows) 3)
         (let $nodes (quote ((tick 0) (tock 1) (marker 2)))
           (foldl-atom $nodes () $acc ($x $i)
             (foldl-atom $nodes $acc $out ($y $j)
               (set:cat $out (cons-atom (clock:check-pair $rows $x $i $y $j) ())))))
         (InvalidClock size)))
      ($bad $bad))))

!(AllNinePairs (clock:check-all-pairs &clock-tick))

; 2. Checked elements through set-reading (El, elem, member, the) carried into
;    real dependent programs: exact member-slot indexing and clock stepping.
(: tock-in-tick (Definition (Ref El Clock (Ref InClock) tick)
   (Ref the Clock (Ref InClock) tick tock end)))
(: marker-in-tick (Definition (Ref El Clock (Ref InClock) tick)
   (Ref the Clock (Ref InClock) tick marker end)))
(: tick-in-tock (Definition (Ref El Clock (Ref InClock) tock)
   (Ref the Clock (Ref InClock) tock tick end)))

(: clock-width (Definition (Pi c Clock Nat)
   (fn c (IndG Clock (Params) (fn a Nat)
     (Cases (Case tick (succ (succ zero)))
            (Case tock (succ zero))
            (Case marker zero))
     (Indices) c))))

; Map any checked member a : El Clock InClock c to a valid Fin (clock-width c)
; slot index. The membership witness (member a) eliminates every impossible edge.
(: clock-slot (Definition
   (Pi c Clock (Pi a (Ref El Clock (Ref InClock) c) (Ref Fin (Ref clock-width c))))
   (fn c (fn a
     (App
       (IndG Clock (Params)
         (fn x (Pi p (Ref InClock x c) (Ref Fin (Ref clock-width c))))
         (Cases
           (Case tick (IndG Clock (Params)
             (fn y (Pi p (Ref InClock tick y) (Ref Fin (Ref clock-width y))))
             (Cases
               (Case tick (fn p (Ref absurd (Ref Fin (succ (succ zero))) p)))
               (Case tock (fn p (Pair zero end)))
               (Case marker (fn p (Ref absurd (Ref Fin zero) p))))
             (Indices) c))
           (Case tock (IndG Clock (Params)
             (fn y (Pi p (Ref InClock tock y) (Ref Fin (Ref clock-width y))))
             (Cases
               (Case tick (fn p (Pair zero end)))
               (Case tock (fn p (Ref absurd (Ref Fin (succ zero)) p)))
               (Case marker (fn p (Ref absurd (Ref Fin zero) p))))
             (Indices) c))
           (Case marker (IndG Clock (Params)
             (fn y (Pi p (Ref InClock marker y) (Ref Fin (Ref clock-width y))))
             (Cases
               (Case tick (fn p (Pair (succ zero) end)))
               (Case tock (fn p (Ref absurd (Ref Fin (succ zero)) p)))
               (Case marker (fn p (Ref absurd (Ref Fin zero) p))))
             (Indices) c)))
         (Indices) (Ref elem Clock (Ref InClock) c a))
       (Ref member Clock (Ref InClock) c a))))))

; Carry a checked element into a length-indexed vector lookup over the phase's schedule.
(: read-schedule (Definition
   (Pi c Clock (Pi table (Vec Nat (Ref clock-width c))
     (Pi a (Ref El Clock (Ref InClock) c) Nat)))
   (fn c (fn table (fn a
     (Ref at-vector Nat (Ref clock-width c) table (Ref clock-slot c a)))))))

; Marker has no checked elements; stepping from tock carries its unique member
; tick back into a checked element of tick (tock-in-tick).
(: marker-empty (Definition (Pi a (Ref El Clock (Ref InClock) marker) Void)
   (fn a
     (App
       (IndG Clock (Params) (fn x (Pi p (Ref InClock x marker) Void))
         (Cases (Case tick (fn p p)) (Case tock (fn p p)) (Case marker (fn p p)))
         (Indices) (Ref elem Clock (Ref InClock) marker a))
       (Ref member Clock (Ref InClock) marker a)))))

(: step-from-tock (Definition
   (Pi a (Ref El Clock (Ref InClock) tock) (Ref El Clock (Ref InClock) tick))
   (fn a
     (App
       (IndG Clock (Params)
         (fn x (Pi p (Ref InClock x tock) (Ref El Clock (Ref InClock) tick)))
         (Cases
           (Case tick (fn p (Ref tock-in-tick)))
           (Case tock (fn p (IndG Void (Params)
             (fn q (Ref El Clock (Ref InClock) tick)) (Cases) (Indices) p)))
           (Case marker (fn p (IndG Void (Params)
             (fn q (Ref El Clock (Ref InClock) tick)) (Cases) (Indices) p))))
         (Indices) (Ref elem Clock (Ref InClock) tock a))
       (Ref member Clock (Ref InClock) tock a)))))

(: step-roundtrip (Definition
   (Id (Ref El Clock (Ref InClock) tick)
       (Ref step-from-tock (Ref tick-in-tock))
       (Ref tock-in-tick))
   (Refl (Ref tock-in-tick))))

!(DependentPrograms
   (type:normal (Ref elem Clock (Ref InClock) tick (Ref tock-in-tick)))
   (type:normal (Ref member Clock (Ref InClock) tick (Ref tock-in-tick)))
   (let (Normal $T $v) (type:normal (Ref elem-the Clock (Ref InClock) tick marker end)) $v)
   (let (Normal $T $v) (type:normal (Ref the-independent Clock (Ref InClock) tick tock
                                       (Ref unique-clock-in tock tick) end end)) $v)
   (type:normal (Ref read-schedule tick
     (Cons Nat 1 3 (Cons Nat 0 5 (Nil Nat))) (Ref tock-in-tick)))
   (type:normal (Ref read-schedule tick
     (Cons Nat 1 3 (Cons Nat 0 5 (Nil Nat))) (Ref marker-in-tick)))
   (type:normal (Ref read-schedule tock
     (Cons Nat 0 7 (Nil Nat)) (Ref tick-in-tock)))
   (type:normal (Ref step-from-tock (Ref tick-in-tock)))
   (car-atom (type:infer (Ref marker-empty)))
   (car-atom (type:infer (Ref step-roundtrip)))
   (type:normal (Ref classical-at Clock (Ref InClock tock)
     (App (Ref decide-clock-in) tock) tick (fn no (App no end)))))

; 3. Separate equal projected elements with distinct membership evidence.
;    The duplicated-port clock (Picture 0 ((1 1 2) (0) ())) equals &tick as a
;    material set (sets forget occurrence multiplicity), yet retains two distinct
;    ports witnessing tock in tick.
(: Channel (Inductive 0 (Sort 0) (Constructors (primary Channel) (echo Channel))))
(: ObservedIn (Definition (Ref Membership Clock)
   (fn x (fn y (Sigma witness (Ref InClock x y) Channel)))))
(: TickObs (Definition (Sort 1) (Ref El Clock (Ref ObservedIn) tick)))
(: tock-primary (Definition (Ref TickObs)
   (Ref the Clock (Ref ObservedIn) tick tock (Pair end primary))))
(: tock-echo (Definition (Ref TickObs)
   (Ref the Clock (Ref ObservedIn) tick tock (Pair end echo))))

(: forget-channel (Definition
   (Pi a (Ref TickObs) (Ref El Clock (Ref InClock) tick))
   (fn a (Ref the Clock (Ref InClock) tick
              (Ref elem Clock (Ref ObservedIn) tick a)
              (Fst (Ref member Clock (Ref ObservedIn) tick a))))))

(: only-primary (Definition (Pi a (Ref TickObs) (Sort 0))
   (fn a (IndG Channel (Params) (fn ch (Sort 0))
     (Cases (Case primary End) (Case echo Void))
     (Indices) (Snd (Ref member Clock (Ref ObservedIn) tick a))))))

(: separate-tock-obs (Definition
   (Pi p (Id (Ref TickObs) (Ref tock-primary) (Ref tock-echo)) Void)
   (fn p (J (Ref TickObs) (Ref tock-primary)
     (fn x (Ref TickObs) (fn e (Id (Ref TickObs) (Ref tock-primary) x) (Ref only-primary x)))
     end (Ref tock-echo) p))))

(: observed-not-subsingleton (Definition
   (Pi u (Ref Subsingleton (Ref ObservedIn tock tick)) Void)
   (fn u (J (Ref ObservedIn tock tick) (Pair end primary)
     (fn r (Ref ObservedIn tock tick)
       (fn h (Id (Ref ObservedIn tock tick) (Pair end primary) r)
         (IndG Channel (Params) (fn ch (Sort 0))
           (Cases (Case primary End) (Case echo Void)) (Indices) (Snd r))))
     end (Pair end echo) (App (App u (Pair end primary)) (Pair end echo))))))

(= (clock:status $r)
   (case $r
     (((Rejected $why $term) (Rejected $why))
      ($other (car-atom $other)))))

!(DistinctEvidence
   (set:equal &tick-dup &tick)
   (size-atom (set:occurrences &tick-dup))
   (size-atom (set:occurrences &tick))
   (type:equal Clock (Ref elem Clock (Ref ObservedIn) tick (Ref tock-primary))
                     (Ref elem Clock (Ref ObservedIn) tick (Ref tock-echo)))
   (type:equal Nat
     (Ref read-schedule tick (Cons Nat 1 3 (Cons Nat 0 5 (Nil Nat)))
          (Ref forget-channel (Ref tock-primary)))
     (Ref read-schedule tick (Cons Nat 1 3 (Cons Nat 0 5 (Nil Nat)))
          (Ref forget-channel (Ref tock-echo))))
   (clock:status (type:equal (Ref TickObs) (Ref tock-primary) (Ref tock-echo)))
   (clock:status (type:check (Refl (Ref tock-primary))
                   (Id (Ref TickObs) (Ref tock-primary) (Ref tock-echo))))
   (car-atom (type:infer (Ref separate-tock-obs)))
   (car-atom (type:infer (Ref observed-not-subsingleton)))
   (clock:status (type:check (fn p (fn q (Refl p)))
                   (Ref Subsingleton (Ref ObservedIn tock tick)))))

; 4. Refusals: wrong endpoints, edited pictures, and cyclic import into Foundation.
(= (clock:mismatches $pic)
   (filter-atom (clock:check-all-pairs $pic) $row
     (case $row
       (((PairCheck $x $y $mem $c $n $e $d $p)
         (not (and $c (and $n (and $e $d)))))
        ($other True)))))

!(RefusedEndpoints
   (clock:status (type:infer (Ref the Clock (Ref InClock) tick tick end)))
   (clock:status (type:infer (Ref the Clock (Ref InClock) tock marker end)))
   (clock:status (type:infer (Ref the Clock (Ref InClock) marker tick end)))
   (clock:status (type:infer (Ref read-schedule tick
     (Cons Nat 1 3 (Cons Nat 0 5 (Nil Nat))) (Ref tick-in-tock))))
   (clock:status (type:check (Refl tock) (Id Clock tick tock))))

!(let* (($rel-nomark (clock:relation-from-picture &edited-no-marker))
        ($rel-loop (clock:relation-from-picture &edited-self-loop))
        ($orig-cert (set:explain (Member &marker &tick))))
   (RefusedEditedPictures
     (clock:status (type:equal (Ref Membership Clock) $rel-nomark (Ref InClock)))
     (clock:status (type:equal (Ref Membership Clock) $rel-loop (Ref InClock)))
     (clock:status (type:check (Ref marker-in-tick) (Ref El Clock $rel-nomark tick)))
     (set:check Member &marker (set:interpret &edited-no-marker aczel) $orig-cert)
     (size-atom (clock:mismatches &clock-tick))
     (size-atom (clock:mismatches &edited-no-marker))
     (size-atom (clock:mismatches &edited-self-loop))))

!(let* (($m-cert (set:explain (Member &tick &tock)))
        ($z-cert (set:explain (Equal &marker (set:empty))))
        ((proves $pf1 $f1) (set:edge-claim &tick 0))
        ((proves $pf2 $f2) (set:edge-claim &tock 0))
        ($cycle (quote (proves (Conjoin $pf1 $pf2) (Both $f1 $f2)))))
   (RefusedFoundationCycle
     (set:interpret &clock-tick foundation)
     (transport:reading Member &tick &tock $m-cert foundation)
     (transport:derive Aczel Foundation $cycle 60000)
     (set:interpret &clock-marker foundation)
     (transport:reading Equal &marker (set:empty) $z-cert foundation)))

; 5. Distinguish finite evidence from a proof for all sets.
;    Clock satisfies finite irreflexivity (no self-loops), yet it contains a
;    2-cycle and constructively refutes membership induction. Moreover, a
;    1-element loop carrier refutes unguarded irreflexivity over all (V, In).
;    An all-sets irreflexivity proof requires Foundation's SetInduction.
(: clock-irrefl (Definition (Pi x Clock (Pi h (Ref InClock x x) Void))
   (fn x (IndG Clock (Params) (fn a (Pi h (Ref InClock a a) Void))
     (Cases (Case tick (fn h h)) (Case tock (fn h h)) (Case marker (fn h h)))
     (Indices) x))))

(: clock-two-cycle (Definition
   (Sigma x Clock (Sigma y Clock (Sigma p (Ref InClock x y) (Ref InClock y x))))
   (Pair tick (Pair tock (Pair end end)))))

(: MemInduction (Definition (Pi V (Sort 1) (Pi In (Ref Membership V) (Sort 1)))
   (fn V (fn In
     (Pi P (Pi x V (Sort 0))
       (Pi step (Pi x V (Pi ih (Pi y V (Pi e (App (App In y) x) (App P y))) (App P x)))
         (Pi z V (App P z))))))))

(: clock-accessible (Definition (Pi x Clock (Sort 0))
   (fn x (IndG Clock (Params) (fn a (Sort 0))
     (Cases (Case tick Void) (Case tock Void) (Case marker End))
     (Indices) x))))

(: clock-refutes-induction (Definition
   (Pi ind (Ref MemInduction Clock (Ref InClock)) Void)
   (fn ind
     (App (App (App ind (Ref clock-accessible))
       (fn x (IndG Clock (Params)
         (fn a (Pi ih (Pi y Clock (Pi e (Ref InClock y a) (Ref clock-accessible y)))
                 (Ref clock-accessible a)))
         (Cases
           (Case tick (fn ih (App (App ih tock) end)))
           (Case tock (fn ih (App (App ih tick) end)))
           (Case marker (fn ih end)))
         (Indices) x)))
       tick))))

(: not-all-carriers-irrefl (Definition
   (Pi all (Pi V (Sort 1) (Pi In (Ref Membership V) (Pi x V (Pi h (App (App In x) x) Void))))
       Void)
   (fn all (App (App (App (App all End) (fn x (fn y End))) end) end))))

!(FiniteVsAllSets
   (set:distinguish (Depth 1) &tick &tock)
   (set:distinguish (Depth 2) &tick &tock)
   (car-atom (set:futures (set:observe &tick 1)))
   (car-atom (set:futures (set:observe &marker 1)))
   (car-atom (type:infer (Ref clock-irrefl)))
   (car-atom (type:infer (Ref clock-two-cycle)))
   (car-atom (type:infer (Ref clock-refutes-induction)))
   (car-atom (type:infer (Ref not-all-carriers-irrefl)))
   (theory:check Common (set:no-self-members) 5000)
   (theory:check Aczel (set:no-self-members) 5000)
   (let* (($q (set:no-self-members))
          ($pkt (transport:derive Foundation HOTG $q 5000))
          ((Transported (Origin $o) (Via $v) (Target $t) (Support $s) $c $art) $pkt)
          ((Under $tel $term $goal) (reading:replay $c $art 5000)))
     (AllSetsIrrefl
       (transport:verify $pkt 5000)
       (reading:laws-used $tel)
       (car-atom (type:check $term $goal)))))
