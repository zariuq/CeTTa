; Length-indexed weighted branching itinerary over the GSLT family/induction
; interface in Relay.
; Run: ./cetta --quiet --lang relay examples/relay/math/itinerary.metta
;
; Family: Itinerary W C n (parameters W, C : Sort 0; length index n : Nat)
;   - arrive : Itinerary W C zero
;   - leg    : weight W + recursive child (Itinerary W C n) -> Itinerary W C (succ n)
;   - branch : weight W + function-valued child (Pi c C (Itinerary W C n))
;              -> Itinerary W C (succ n)
;
; Reusable programs & proofs:
;   - &law-branch-dfold : open length-indexed dependent fold over branch with
;                         an open function-valued child nxt : C -> Itinerary W C n
;   - &thm-steps        : universal induction proof (steps pol n it = n) using
;                         the higher-order functional IH (App ih (App pol k)) and J
;   - steady / contingent : two actual witnesses at index succ (succ zero) that
;                         agree in cost under sunny (&law-sunny-agree), diverge
;                         under rainy (1 vs 2), and are formally separated by
;                         &thm-witness-neq : Id (Itinerary ...) steady contingent -> Void
;   - &false-rainy-agree: nearby false claim equating rainy costs (refused)
;   - &bad-branch-index : wrong-index refusal inside branch's function-valued child
;   - &bad-elim-index   : wrong-index refusal calling cost at index 1 on a length-2 witness

!(import! &self interface)
!(import! &self principle)
!(import-as! &self mathematics math)

(: Side (Inductive 0 (Sort 0)
  (Constructors (sunny Side) (rainy Side))))

(: Itinerary (Inductive 2 (Pi W (Sort 0) (Pi C (Sort 0) (Pi n Nat (Sort 0))))
  (Constructors
    (arrive (Pi W (Sort 0) (Pi C (Sort 0) (Itinerary W C zero))))
    (leg    (Pi W (Sort 0) (Pi C (Sort 0)
              (Pi n Nat (Pi w W (Pi rest (Itinerary W C n) (Itinerary W C (succ n))))))))
    (branch (Pi W (Sort 0) (Pi C (Sort 0)
              (Pi n Nat (Pi w W (Pi next (Pi c C (Itinerary W C n)) (Itinerary W C (succ n)))))))))))

(: add (Definition
  (Pi a Nat (Pi b Nat Nat))
  (fn a (fn b
    (IndG Nat (Params) (fn k Nat)
      (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih)))))
      (Indices) a)))))

; Follow any length-n itinerary under a length-dependent policy pol : Nat -> C and count legs.
(: steps (Definition
  (Pi W (Sort 0) (Pi C (Sort 0) (Pi pol (Pi k Nat C) (Pi n Nat (Pi it (Itinerary W C n) Nat)))))
  (fn W (fn C (fn pol (fn n (fn it
    (IndG Itinerary (Params W C) (fn j (fn q Nat))
      (Cases
        (Case arrive zero)
        (Case leg (fn j (fn w (fn r (fn ih (succ ih))))))
        (Case branch (fn j (fn w (fn nxt (fn ih (succ (App ih (App pol j)))))))))
      (Indices n) it))))))))

; Total weighted cost of a Nat-weighted Side-branching itinerary under scenario s : Side.
(: cost (Definition
  (Pi s Side (Pi n Nat (Pi it (Itinerary Nat Side n) Nat)))
  (fn s (fn n (fn it
    (IndG Itinerary (Params Nat Side) (fn j (fn q Nat))
      (Cases
        (Case arrive zero)
        (Case leg (fn j (fn w (fn r (fn ih (Ref add w ih))))))
        (Case branch (fn j (fn w (fn nxt (fn ih (Ref add w (App ih s))))))))
      (Indices n) it))))))

; Two actual witnesses at the exact same index (succ (succ zero)):
;   steady     : straight 2-leg route (weights 1, 0 -> cost 1 under sunny and rainy)
;   contingent : branching 2-leg route (leg 1, then sunny -> weight 0, rainy -> weight 1;
;                cost 1 under sunny, cost 2 under rainy)
(: steady (Definition
  (Itinerary Nat Side (succ (succ zero)))
  (leg Nat Side (succ zero) (succ zero)
    (leg Nat Side zero zero (arrive Nat Side)))))

(: contingent (Definition
  (Itinerary Nat Side (succ (succ zero)))
  (branch Nat Side (succ zero) (succ zero)
    (fn s Side
      (IndG Side (Params) (fn u (Itinerary Nat Side (succ zero)))
        (Cases
          (Case sunny (leg Nat Side zero zero (arrive Nat Side)))
          (Case rainy (leg Nat Side zero (succ zero) (arrive Nat Side))))
        (Indices) s)))))

!(bind! &m (math:freeze))

; 1. Open dependent fold step over branch with a function-valued recursive child nxt.
!(bind! &law-branch-dfold (quote (Has
  (fn W (Sort 0) (fn C (Sort 0) (fn P (Pi k Nat (Sort 0))
    (fn step (Pi k Nat (Pi w W (Pi acc (App P k) (App P (succ k)))))
      (fn base (App P zero) (fn pol (Pi k Nat C)
        (fn n Nat (fn w W (fn nxt (Pi x C (Itinerary W C n))
          (Refl (App (App (App step n) w)
            (IndG Itinerary (Params W C) (fn k (fn p (App P k)))
              (Cases
                (Case arrive base)
                (Case leg (fn k (fn wk (fn r (fn ih (App (App (App step k) wk) ih))))))
                (Case branch (fn k (fn wk (fn f (fn ih (App (App (App step k) wk) (App ih (App pol k)))))))))
              (Indices n) (App nxt (App pol n))))))))))))))
  (Pi W (Sort 0) (Pi C (Sort 0) (Pi P (Pi k Nat (Sort 0))
    (Pi step (Pi k Nat (Pi w W (Pi acc (App P k) (App P (succ k)))))
      (Pi base (App P zero) (Pi pol (Pi k Nat C)
        (Pi n Nat (Pi w W (Pi nxt (Pi x C (Itinerary W C n))
          (Id (App P (succ n))
            (IndG Itinerary (Params W C) (fn k (fn p (App P k)))
              (Cases
                (Case arrive base)
                (Case leg (fn k (fn wk (fn r (fn ih (App (App (App step k) wk) ih))))))
                (Case branch (fn k (fn wk (fn f (fn ih (App (App (App step k) wk) (App ih (App pol k)))))))))
              (Indices (succ n)) (branch W C n w nxt))
            (App (App (App step n) w)
              (IndG Itinerary (Params W C) (fn k (fn p (App P k)))
                (Cases
                  (Case arrive base)
                  (Case leg (fn k (fn wk (fn r (fn ih (App (App (App step k) wk) ih))))))
                  (Case branch (fn k (fn wk (fn f (fn ih (App (App (App step k) wk) (App ih (App pol k)))))))))
                (Indices n) (App nxt (App pol n)))))))))))))))))

; 2. Universal length invariant: every length-n branching itinerary takes exactly n steps
;    under any policy pol. In the branch case, the IH is function-valued and applied at (pol k).
!(bind! &thm-steps (quote (Has
  (fn W (Sort 0) (fn C (Sort 0) (fn pol (Pi k Nat C) (fn n Nat (fn it (Itinerary W C n)
    (IndG Itinerary (Params W C)
      (fn k (fn p (Id Nat (Ref steps W C pol k p) k)))
      (Cases
        (Case arrive (Refl zero))
        (Case leg (fn k (fn w (fn rest (fn ih
          (J Nat (Ref steps W C pol k rest)
            (fn y (fn e (Id Nat (succ (Ref steps W C pol k rest)) (succ y))))
            (Refl (succ (Ref steps W C pol k rest)))
            k ih))))))
        (Case branch (fn k (fn w (fn nxt (fn ih
          (J Nat (Ref steps W C pol k (App nxt (App pol k)))
            (fn y (fn e (Id Nat (succ (Ref steps W C pol k (App nxt (App pol k)))) (succ y))))
            (Refl (succ (Ref steps W C pol k (App nxt (App pol k)))))
            k (App ih (App pol k)))))))))
      (Indices n) it))))))
  (Pi W (Sort 0) (Pi C (Sort 0) (Pi pol (Pi k Nat C) (Pi n Nat (Pi it (Itinerary W C n)
    (Id Nat (Ref steps W C pol n it) n)))))))))

; 3. Agreement of the two index-2 witnesses under sunny (both cost 1).
!(bind! &law-sunny-agree (quote (Has
  (Refl (succ zero))
  (Id Nat (Ref cost sunny (succ (succ zero)) (Ref steady))
          (Ref cost sunny (succ (succ zero)) (Ref contingent))))))

; 4. Formal separation of the two actual witnesses at index 2 via J + large elimination
;    on rainy cost (1 vs 2): Id (Itinerary Nat Side 2) steady contingent -> Void.
!(bind! &thm-witness-neq (quote (Has
  (fn q (Id (Itinerary Nat Side (succ (succ zero))) (Ref steady) (Ref contingent))
    (J (Itinerary Nat Side (succ (succ zero))) (Ref steady)
       (fn it (fn e
         (IndG Nat (Params) (fn k (Sort 1))
           (Cases
             (Case zero (Pi P (Sort 0) P))
             (Case succ (fn k1 (fn ih1
               (IndG Nat (Params) (fn k (Sort 1))
                 (Cases
                   (Case zero (Pi P (Sort 0) (Pi x P P)))
                   (Case succ (fn k2 (fn ih2 (Pi P (Sort 0) P)))))
                 (Indices) k1)))))
           (Indices) (Ref cost rainy (succ (succ zero)) it))))
       (fn P (Sort 0) (fn x P x))
       (Ref contingent) q))
  (Pi q (Id (Itinerary Nat Side (succ (succ zero))) (Ref steady) (Ref contingent))
    (Pi P (Sort 0) P)))))

; 5. Nearby false claim equating rainy costs (1 vs 2) — refused.
!(bind! &false-rainy-agree (quote (Has
  (Refl (succ zero))
  (Id Nat (Ref cost rainy (succ (succ zero)) (Ref steady))
          (Ref cost rainy (succ (succ zero)) (Ref contingent))))))

; 6. Wrong-index refusal (branch child): rainy arm returns length-0 arrive inside a length-1 branch.
!(bind! &bad-branch-index (quote (Has
  (branch Nat Side (succ zero) (succ zero)
    (fn s Side
      (IndG Side (Params) (fn u (Itinerary Nat Side (succ zero)))
        (Cases
          (Case sunny (leg Nat Side zero zero (arrive Nat Side)))
          (Case rainy (arrive Nat Side)))
        (Indices) s)))
  (Itinerary Nat Side (succ (succ zero))))))

; 7. Wrong-index refusal (eliminator call): passing a length-2 witness at index 1.
!(bind! &bad-elim-index (quote (Has
  (Ref cost sunny (succ zero) (Ref steady))
  Nat)))

(= (verdict $res) (case $res (((Rejected $why $_q) (Rejected $why)) ($other (car-atom $other)))))

(= (inspect-route $claim $route)
   (let* (((Has $t $T) $claim)
          ((Judged $_k $_g $nat) (math:review &m (quote (type:check $t $T))))
          ($abs (interface:abstract &m $claim)))
     (case $route
       (((Translation $sig $slots $src $dst $article)
         (Ok (verdict $nat)
             (case $abs (((Abstract $_ak $_as $p) (car-atom $p)) ($o (car-atom $o))))
             (Replayed (== $route (interface:replay &m $claim $route 5000000)))
             (Unchanged (== $claim $dst))))
        ($other
         (Stopped (verdict $nat)
                  (case $abs (((Abstract $_ak $_as $p) (car-atom $p)) ($o (car-atom $o))))
                  (case $other (((SourceRefused (Judged $_rk $_rg $rr)) (SourceRefused (verdict $rr)))
                                ($o $o)))))))))

(= (inspect-trans $claim)
   (inspect-route $claim (interface:translate-one &m $claim 5000000)))

; --- SUMMARY ---
!(let* (((Principle Itinerary $layout (Has $rec $rT)) (principle:derive &m Itinerary 0))
        ((Equations $_T $rules) (principle:equations &m Itinerary 0 Declared)))
   (ItineraryPrinciple
     (Derived $layout (verdict (type:check $rec $rT)))
     (Equations (map-atom $rules (Law $label $_n $_rule $claim)
       (let (Judged $_k $_g $r) (math:review &m $claim) ($label (verdict $r)))))
     (BranchDFold (inspect-trans &law-branch-dfold))))

; Checking the three methods instantiates the result family at
; arrive, leg and branch even though the theorem starts at a variable.
!(let* (($steps-route (interface:translate-one &m &thm-steps 5000000))
        ((Ready $run-steps) (interface:runner &m &thm-steps $steps-route 5000000))
        ($pol (quote (fn k Nat (IndG Nat (Params) (fn u Side)
                 (Cases (Case zero sunny) (Case succ (fn j (fn h rainy)))) (Indices) k))))
        ((Judged $_1 $_2 (Normal $_t1 $s-steady))
          (App $run-steps (quote (Nat Side $pol (succ (succ zero)) (Ref steady)))))
        ((Judged $_3 $_4 (Normal $_t2 $s-cont))
          (App $run-steps (quote (Nat Side $pol (succ (succ zero)) (Ref contingent))))))
   (StepsTheorem
     (Length (inspect-route &thm-steps $steps-route))
     (StepsProofs $s-steady $s-cont)))

!(let* (((Normal $_c1 $cs-steady) (type:normal (Ref cost sunny (succ (succ zero)) (Ref steady))))
        ((Normal $_c2 $cs-cont)   (type:normal (Ref cost sunny (succ (succ zero)) (Ref contingent)))))
   (WitnessAgreement
     (SunnyAgree (inspect-trans &law-sunny-agree))
     (SunnyCosts $cs-steady $cs-cont)))

!(let* (((Normal $_c3 $cr-steady) (type:normal (Ref cost rainy (succ (succ zero)) (Ref steady))))
        ((Normal $_c4 $cr-cont)   (type:normal (Ref cost rainy (succ (succ zero)) (Ref contingent)))))
   (WitnessSeparation
     (WitnessNeq (inspect-trans &thm-witness-neq))
     (RainyCosts $cr-steady $cr-cont)))

!(Refusals
   (FalseRainy     (inspect-trans &false-rainy-agree))
   (BadBranchIndex (inspect-trans &bad-branch-index))
   (BadElimIndex   (inspect-trans &bad-elim-index)))
