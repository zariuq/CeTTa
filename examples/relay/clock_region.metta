; The same clock is read with and without a local conversion law.
!(import! &self region)
!(import! &self develop (develop))
!(develop &self (quote (
  (data Clock tick tock)
  (next : Clock -> Clock)
  (= (next tick) tock)
  (= (next tock) tick)
  (theorem back (c : Clock) (== (next (next c)) c) (induction c)))))

; A type without evidence supplies no law.
(: alleged (Pi c Clock (Id Clock (Ref next (Ref next c)) c)))
!(bind! &clock (region:freeze))
!(bind! &plain (region:open &clock Plain Clock ()))
!(bind! &time (region:open &clock Time Clock (quote (back))))

(= (reading $scope)
   (let (Derived (Normal $term) $proof)
        (region:derive &clock $scope (quote (type:normal (fn c Clock (Ref next (Ref next c))))))
     $term))
!(reading &plain)
!(reading &time)

; Plain's result can be compared in Time. Its spelling would be wrong.
!(region:reuse &clock &plain &time Conversion)
!(region:reuse &clock &plain &time Normal)
!(region:reuse &clock &time &plain Conversion)

; Refl alone cannot account for two open steps in the original theory.
(= (try-back $scope)
   (region:derive &clock $scope
     (quote (type:check (fn c Clock (Refl c))
              (Pi c Clock (Id Clock (Ref next (Ref next c)) c))))))
!(try-back &plain)
!(let (Derived (Checked $claim) $proof) (try-back &time)
   (Evidence $proof (car-atom (type:check $proof $claim))))
!(car-atom (type:check (fn c Clock (Refl c))
             (Pi c Clock (Id Clock (Ref next (Ref next c)) c))))

!(region:open &clock Time Clock (quote (next)))
!(region:open &clock Time Clock (quote (alleged)))

; A witness that the hand points at tick, carried across two steps.
(= (carry-tick $scope)
   (region:derive &clock $scope
     (quote (type:transport (fn x Clock (Id Clock x tick))
              (fn c Clock c) (fn c Clock (Ref next (Ref next c)))))))
!(carry-tick &plain)
!(let (Derived (Checked $goal) $move) (carry-tick &time)
   (Carried (car-atom (type:check $move $goal))
            (type:normal (App (App $move tick) (Refl tick)))
            (car-atom (type:infer (App (App $move tock) (Refl tock))))))

; A tick has one extra marker, so the two positions of the cycle
; remain distinct under bisimulation.
!(import! &self set)
(= (picture tick) (Picture 0 ((1 2) (0) ())))
(= (picture tock) (Picture 1 ((1 2) (0) ())))
(= (meaning $c) (set:interpret (picture $c) aczel))
!(let (Derived (Checked $claim) $proof) (try-back &time)
   (map-atom (tick tock) $from
     (let $to (next $from)
       (Edge $from $to
         (set:member (meaning $to) (meaning $from))
         (set:member (meaning $from) (meaning $from))
         (== (next $to) $from)
         (car-atom (type:check (App $proof $from)
                    (Id Clock (Ref next (Ref next $from)) $from)))))))
!(set:interpret (picture tick) foundation)

; The requested observation is the next position, encoded by 0 or 1.
; Project the checked function at each constructor. Keep the symbolic
; normal form and its proof separate from this integer method.
(= (position $f $state)
   (case (module:query &clock (quote (type:normal (App $f $state))))
     (((Answers ((Normal Clock tick))) (Tag 0))
      ((Answers ((Normal Clock tock))) (Tag 1))
      ($other (Outside clock)))))

(= (transition $f)
   (let* (((Tag $a) (position $f tick))
          ((Tag $b) (position $f tock)))
     (fn x (if (== x 0) $a (if (== x 1) $b -1)))))

!(bind! &turn
   (let (Derived (Normal $f) $proof)
        (region:derive &clock &time
          (quote (type:normal (fn c Clock (Ref next (Ref next (Ref next c)))))))
     (method:prepare (transition $f))))
!(method:check (transition (quote (Lam Clock (Ref next (idx 0))))) (method:plan &turn))
!(method:check (transition (reading &time)) (method:plan &turn))
!(App &turn 0)
!(App &turn 1)
!(App &turn 2)
!(method:stats &turn)

; Read the two transitions from the method whose plan checks against
; next. The generated module is a finite observation of this clock.
(= (clock-module $move)
   (let $one (transition (quote (fn c Clock (Ref next c))))
     (case (method:plan $move)
       ((not-method (quote (clock-module $move)))
        ($plan
         (case (method:check $one $plan)
           ((matches
              (let* (($labels ("tick" "tock"))
                     ($a (index-atom $labels (App $move 0)))
                     ($b (index-atom $labels (App $move 1))))
                 (format-args "Module Pulse {\n  Theory Pulse() {\n    Types { Clock; }\n    Terms { \"tick\" . |- : Clock; \"tock\" . |- : Clock; }\n    Rewrites {\n      FromTick : \"tick\" ~> \"{}\";\n      FromTock : \"tock\" ~> \"{}\";\n    }\n  }\n  theory Pulse()\n}" ($a $b))))
            (different (Invalid transition))
            ($other (quote (clock-module $move))))))))))
