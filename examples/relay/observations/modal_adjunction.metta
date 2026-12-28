; The modal Galois adjunction (can -| from) and step-preserving transport
; (carry, carry-from) written directly in Relay's dependent type theory,
; exercised in both directions on concrete clock witnesses, transported to
; directional steps on Nat, checked with duplicate step witnesses, and tested
; against reversed steps, wrong endpoints, and invalid maps.
!(import! &self empty (Void))
!(import! &self identity (sym))
!(import! &self vectors (End end))

; Helper for reading exact kernel rejection reasons without losing detail.
(= (modal:status $r)
   (case $r
     (((Rejected $why $term) (Rejected $why))
      ($other (car-atom $other)))))

; 1. General adjunction and step-preserving transport for any step relation.
;    Named combinators keep every theorem signature concise and readable.
(: Steps (Definition (Pi S (Sort 0) (Sort 1))
   (fn S (Pi x S (Pi y S (Sort 0))))))

(: Kind (Definition (Pi S (Sort 0) (Sort 1))
   (fn S (Pi x S (Sort 0)))))

(: Entails (Definition
   (Pi S (Sort 0) (Pi P (Ref Kind S) (Pi Q (Ref Kind S) (Sort 0))))
   (fn S (fn P (fn Q (Pi x S (Pi p (App P x) (App Q x))))))))

(: Pullback (Definition
   (Pi S (Sort 0) (Pi T (Sort 0) (Pi F (Pi x S T) (Pi P (Ref Kind T) (Ref Kind S)))))
   (fn S (fn T (fn F (fn P (fn z (App P (App F z)))))))))

(: Preserves (Definition
   (Pi S (Sort 0) (Pi R (Ref Steps S) (Pi T (Sort 0) (Pi U (Ref Steps T)
     (Pi F (Pi x S T) (Sort 0))))))
   (fn S (fn R (fn T (fn U (fn F
     (Pi x S (Pi y S (Pi r (App (App R x) y)
       (App (App U (App F x)) (App F y))))))))))))

; can S R P x : x has a step to some y satisfying P.
; from S R Q y : every x stepping to y satisfies Q.
(: can (Definition
   (Pi S (Sort 0) (Pi R (Ref Steps S) (Pi P (Ref Kind S) (Ref Kind S))))
   (fn S (fn R (fn P (fn x (Sigma y S (Sigma r (App (App R x) y) (App P y)))))))))

(: from (Definition
   (Pi S (Sort 0) (Pi R (Ref Steps S) (Pi Q (Ref Kind S) (Ref Kind S))))
   (fn S (fn R (fn Q (fn y (Pi x S (Pi r (App (App R x) y) (App Q x)))))))))

; Adjunction maps: (can P <= Q) <-> (P <= from Q).
(: over (Definition
   (Pi S (Sort 0) (Pi R (Ref Steps S) (Pi P (Ref Kind S) (Pi Q (Ref Kind S)
     (Pi f (Ref Entails S (Ref can S R P) Q)
         (Ref Entails S P (Ref from S R Q)))))))
   (fn S (fn R (fn P (fn Q (fn f (fn y (fn p (fn x (fn r
     (App (App f x) (Pair y (Pair r p))))))))))))))

(: back (Definition
   (Pi S (Sort 0) (Pi R (Ref Steps S) (Pi P (Ref Kind S) (Pi Q (Ref Kind S)
     (Pi g (Ref Entails S P (Ref from S R Q))
         (Ref Entails S (Ref can S R P) Q))))))
   (fn S (fn R (fn P (fn Q (fn g (fn x (fn d
     (App (App (App (App g (Fst d)) (Snd (Snd d))) x) (Fst (Snd d))))))))))))

; Unit, counit, and pointwise round-trip identities of the adjunction.
(: unit (Definition
   (Pi S (Sort 0) (Pi R (Ref Steps S) (Pi P (Ref Kind S)
     (Ref Entails S P (Ref from S R (Ref can S R P))))))
   (fn S (fn R (fn P
     (Ref over S R P (Ref can S R P) (fn x (fn d d))))))))

(: counit (Definition
   (Pi S (Sort 0) (Pi R (Ref Steps S) (Pi Q (Ref Kind S)
     (Ref Entails S (Ref can S R (Ref from S R Q)) Q))))
   (fn S (fn R (fn Q
     (Ref back S R (Ref from S R Q) Q (fn y (fn q q))))))))

(: back-over (Definition
   (Pi S (Sort 0) (Pi R (Ref Steps S) (Pi P (Ref Kind S) (Pi Q (Ref Kind S)
     (Pi f (Ref Entails S (Ref can S R P) Q)
       (Pi x S (Pi y S (Pi r (App (App R x) y) (Pi p (App P y)
         (Id (App Q x)
             (Ref back S R P Q (Ref over S R P Q f) x (Pair y (Pair r p)))
             (App (App f x) (Pair y (Pair r p)))))))))))))
   (fn S (fn R (fn P (fn Q (fn f (fn x (fn y (fn r (fn p
     (Refl (App (App f x) (Pair y (Pair r p)))))))))))))))

(: over-back (Definition
   (Pi S (Sort 0) (Pi R (Ref Steps S) (Pi P (Ref Kind S) (Pi Q (Ref Kind S)
     (Pi g (Ref Entails S P (Ref from S R Q))
       (Pi y S (Pi p (App P y) (Pi x S (Pi r (App (App R x) y)
         (Id (App Q x)
             (Ref over S R P Q (Ref back S R P Q g) y p x r)
             (App (App (App (App g y) p) x) r)))))))))))
   (fn S (fn R (fn P (fn Q (fn g (fn y (fn p (fn x (fn r
     (Refl (App (App (App (App g y) p) x) r)))))))))))))

; Step-preserving translations carry `can` forward and `from` backward.
(: carry (Definition
   (Pi S (Sort 0) (Pi R (Ref Steps S) (Pi T (Sort 0) (Pi U (Ref Steps T)
     (Pi F (Pi x S T) (Pi keep (Ref Preserves S R T U F) (Pi P (Ref Kind T)
       (Ref Entails S (Ref can S R (Ref Pullback S T F P))
                      (Ref Pullback S T F (Ref can T U P))))))))))
   (fn S (fn R (fn T (fn U (fn F (fn keep (fn P (fn x (fn d
     (Pair (App F (Fst d))
       (Pair (App (App (App keep x) (Fst d)) (Fst (Snd d)))
             (Snd (Snd d)))))))))))))))

(: carry-from (Definition
   (Pi S (Sort 0) (Pi R (Ref Steps S) (Pi T (Sort 0) (Pi U (Ref Steps T)
     (Pi F (Pi x S T) (Pi keep (Ref Preserves S R T U F) (Pi Q (Ref Kind T)
       (Ref Entails S (Ref Pullback S T F (Ref from T U Q))
                      (Ref from S R (Ref Pullback S T F Q))))))))))
   (fn S (fn R (fn T (fn U (fn F (fn keep (fn Q (fn y (fn q (fn x (fn r
     (App (App q (App F x)) (App (App (App keep x) y) r)))))))))))))))

!(GeneralTheorems
   (car-atom (type:infer (Ref over)))
   (car-atom (type:infer (Ref back)))
   (car-atom (type:infer (Ref unit)))
   (car-atom (type:infer (Ref counit)))
   (car-atom (type:infer (Ref back-over)))
   (car-atom (type:infer (Ref over-back)))
   (car-atom (type:infer (Ref carry)))
   (car-atom (type:infer (Ref carry-from))))

; 2. Concrete instance: the two-state clock with explicit step evidence.
(: Clock (Inductive 0 (Sort 0) (Constructors (tick Clock) (tock Clock))))
(: Tick-tock (Inductive 0 (Pi x Clock (Pi y Clock (Sort 0)))
   (Constructors (forth (Tick-tock tick tock))
                 (home (Tick-tock tock tick)))))

(: turns (Definition (Ref Steps Clock) (fn x (fn y (Tick-tock x y)))))
(: is-tick (Definition (Ref Kind Clock) (fn x (Id Clock x tick))))
(: is-tock (Definition (Ref Kind Clock) (fn x (Id Clock x tock))))

(: tick-can (Definition (Ref can Clock (Ref turns) (Ref is-tock) tick)
   (Pair tock (Pair forth (Refl tock)))))
(: tock-can (Definition (Ref can Clock (Ref turns) (Ref is-tick) tock)
   (Pair tick (Pair home (Refl tick)))))

; Forward direction (over): prove (can turns is-tock <= is-tick), then
; transpose via `over` into (is-tock <= from turns is-tick).
(: only-tick-reaches-tock (Definition
   (Ref Entails Clock (Ref can Clock (Ref turns) (Ref is-tock)) (Ref is-tick))
   (fn x (fn d
     (App
       (IndG Tick-tock (Params)
         (fn a (fn b (fn r (Pi e (Id Clock b tock) (Id Clock a tick)))))
         (Cases
           (Case forth (fn e (Refl tick)))
           (Case home (fn e (Ref sym Clock tick tock e))))
         (Indices x (Fst d)) (Fst (Snd d)))
       (Snd (Snd d)))))))

(: tock-from-tick (Definition
   (Ref Entails Clock (Ref is-tock) (Ref from Clock (Ref turns) (Ref is-tick)))
   (Ref over Clock (Ref turns) (Ref is-tock) (Ref is-tick) (Ref only-tick-reaches-tock))))

; Backward direction (back): prove (is-tick <= from turns is-tock) directly,
; then transpose via `back` into (can turns is-tick <= is-tock).
(: tick-from-tock (Definition
   (Ref Entails Clock (Ref is-tick) (Ref from Clock (Ref turns) (Ref is-tock)))
   (fn y (fn p (fn x (fn r
     (App
       (IndG Tick-tock (Params)
         (fn a (fn b (fn s (Pi e (Id Clock b tick) (Id Clock a tock)))))
         (Cases
           (Case forth (fn e (Ref sym Clock tock tick e)))
           (Case home (fn e (Refl tock))))
         (Indices x y) r)
       p)))))))

(: only-tock-reaches-tick (Definition
   (Ref Entails Clock (Ref can Clock (Ref turns) (Ref is-tick)) (Ref is-tock))
   (Ref back Clock (Ref turns) (Ref is-tick) (Ref is-tock) (Ref tick-from-tock))))

; Exercise both adjunction maps, unit, counit, and round-trips on actual
; witnesses and inspect the normalized produced terms.
!(AdjunctionWitnesses
   (type:normal (Fst (Ref tick-can)))
   (type:normal (Fst (Snd (Ref tick-can))))
   (type:normal (Ref tock-from-tick tock (Refl tock) tick forth))
   (type:normal (Ref only-tock-reaches-tick tock (Ref tock-can)))
   (type:normal (Ref back Clock (Ref turns) (Ref is-tock) (Ref is-tick)
                     (Ref tock-from-tick) tick (Ref tick-can)))
   (type:normal (Ref over Clock (Ref turns) (Ref is-tick) (Ref is-tock)
                     (Ref only-tock-reaches-tick) tick (Refl tick) tock home))
   (type:normal (Ref unit Clock (Ref turns) (Ref is-tock) tock (Refl tock) tick forth))
   (type:normal (Ref counit Clock (Ref turns) (Ref is-tick) tick
                     (Pair tock (Pair forth (Ref tock-from-tick tock (Refl tock)))))))

; 3. Transport to directional steps on Nat (0 -> 1 and 1 -> 0).
;    Compare an ordinary pattern-matched function `number` with `clock-num`.
(: number (-> Clock Nat))
(= (number tick) 0)
(= (number tock) 1)

(: clock-num (Definition (Pi c Clock Nat)
   (fn c (IndG Clock (Params) (fn a Nat)
     (Cases (Case tick 0) (Case tock 1)) (Indices) c))))

(: NatStep (Inductive 0 (Pi x Nat (Pi y Nat (Sort 0)))
   (Constructors (up (NatStep zero (succ zero))) (down (NatStep (succ zero) zero)))))
(: nat-steps (Definition (Ref Steps Nat) (fn x (fn y (NatStep x y)))))
(: is-zero (Definition (Ref Kind Nat) (fn n (Id Nat n 0))))
(: is-one (Definition (Ref Kind Nat) (fn n (Id Nat n 1))))

(: keeps-nat (Definition
   (Ref Preserves Clock (Ref turns) Nat (Ref nat-steps) (Ref clock-num))
   (fn x (fn y (fn r
     (IndG Tick-tock (Params)
       (fn a (fn b (fn s (NatStep (Ref clock-num a) (Ref clock-num b)))))
       (Cases (Case forth up) (Case home down))
       (Indices x y) r))))))

(: tick-can-one (Definition
   (Ref can Clock (Ref turns) (Ref Pullback Clock Nat (Ref clock-num) (Ref is-one)) tick)
   (Pair tock (Pair forth (Refl 1)))))

(: tock-can-zero (Definition
   (Ref can Clock (Ref turns) (Ref Pullback Clock Nat (Ref clock-num) (Ref is-zero)) tock)
   (Pair tick (Pair home (Refl 0)))))

(: carried-tick (Definition
   (Ref can Nat (Ref nat-steps) (Ref is-one) (Ref clock-num tick))
   (Ref carry Clock (Ref turns) Nat (Ref nat-steps)
        (Ref clock-num) (Ref keeps-nat) (Ref is-one) tick (Ref tick-can-one))))

(: carried-tock (Definition
   (Ref can Nat (Ref nat-steps) (Ref is-zero) (Ref clock-num tock))
   (Ref carry Clock (Ref turns) Nat (Ref nat-steps)
        (Ref clock-num) (Ref keeps-nat) (Ref is-zero) tock (Ref tock-can-zero))))

; Backward-box transport: prove (from nat-steps is-zero 1), then carry back.
(: one-from-zero (Definition (Ref from Nat (Ref nat-steps) (Ref is-zero) 1)
   (fn n (fn r
     (App
       (IndG NatStep (Params)
         (fn a (fn b (fn s (Pi e (Id Nat b 1) (Id Nat a 0)))))
         (Cases (Case up (fn e (Refl 0)))
                (Case down (fn e (Ref sym Nat 0 1 e))))
         (Indices n 1) r)
       (Refl 1))))))

(: tock-from-zero-via-nat (Definition
   (Ref from Clock (Ref turns) (Ref Pullback Clock Nat (Ref clock-num) (Ref is-zero)) tock)
   (Ref carry-from Clock (Ref turns) Nat (Ref nat-steps)
        (Ref clock-num) (Ref keeps-nat) (Ref is-zero) tock (Ref one-from-zero))))

!(TransportToNumbers
   (number tick)
   (number tock)
   (let (Elaborated $T $f) (type:elaborate (fn c Clock (number c)))
     (type:equal (Pi c Clock Nat) $f (Ref clock-num)))
   (type:normal (Fst (Ref carried-tick)))
   (type:normal (Fst (Snd (Ref carried-tick))))
   (type:normal (Snd (Snd (Ref carried-tick))))
   (type:normal (Fst (Ref carried-tock)))
   (type:normal (Fst (Snd (Ref carried-tock))))
   (type:normal (Ref tock-from-zero-via-nat tick forth)))

; 4. Duplicates with distinct witnesses: two distinct steps from tick to tock.
;    Both reach tock, yet remain provably distinct witnesses in `can`, under
;    `over`, and after faithful `carry` to two-track steps on Nat.
(: TwoWay (Inductive 0 (Pi x Clock (Pi y Clock (Sort 0)))
   (Constructors
     (fast (TwoWay tick tock))
     (slow (TwoWay tick tock))
     (back-step (TwoWay tock tick)))))
(: two-way (Definition (Ref Steps Clock) (fn x (fn y (TwoWay x y)))))

(: tick-fast (Definition (Ref can Clock (Ref two-way) (Ref is-tock) tick)
   (Pair tock (Pair fast (Refl tock)))))
(: tick-slow (Definition (Ref can Clock (Ref two-way) (Ref is-tock) tick)
   (Pair tock (Pair slow (Refl tock)))))

(: only-fast (Definition
   (Pi d (Ref can Clock (Ref two-way) (Ref is-tock) tick) (Sort 0))
   (fn d (IndG TwoWay (Params) (fn a (fn b (fn r (Sort 0))))
     (Cases (Case fast End) (Case slow Void) (Case back-step Void))
     (Indices tick (Fst d)) (Fst (Snd d))))))

(: distinct-can-witnesses (Definition
   (Pi p (Id (Ref can Clock (Ref two-way) (Ref is-tock) tick) (Ref tick-fast) (Ref tick-slow)) Void)
   (fn p (J (Ref can Clock (Ref two-way) (Ref is-tock) tick) (Ref tick-fast)
     (fn d (Ref can Clock (Ref two-way) (Ref is-tock) tick)
       (fn h (Id (Ref can Clock (Ref two-way) (Ref is-tock) tick) (Ref tick-fast) d)
         (Ref only-fast d)))
     end (Ref tick-slow) p))))

; A witness-sensitive map through `over` distinguishes `fast` (1) from `slow` (2).
(: step-code (Definition
   (Ref Entails Clock (Ref can Clock (Ref two-way) (Ref is-tock)) (fn c Nat))
   (fn x (fn d (IndG TwoWay (Params) (fn a (fn b (fn r Nat)))
     (Cases (Case fast 1) (Case slow 2) (Case back-step 0))
     (Indices x (Fst d)) (Fst (Snd d)))))))

(: over-step-code (Definition
   (Ref Entails Clock (Ref is-tock) (Ref from Clock (Ref two-way) (fn c Nat)))
   (Ref over Clock (Ref two-way) (Ref is-tock) (fn c Nat) (Ref step-code))))

; Faithful two-track Nat target preserves both distinct step witnesses.
(: NatTwoWay (Inductive 0 (Pi x Nat (Pi y Nat (Sort 0)))
   (Constructors
     (fast-up (NatTwoWay zero (succ zero)))
     (slow-up (NatTwoWay zero (succ zero)))
     (track-down (NatTwoWay (succ zero) zero)))))
(: nat-two-way (Definition (Ref Steps Nat) (fn x (fn y (NatTwoWay x y)))))

(: keeps-two-way (Definition
   (Ref Preserves Clock (Ref two-way) Nat (Ref nat-two-way) (Ref clock-num))
   (fn x (fn y (fn r
     (IndG TwoWay (Params)
       (fn a (fn b (fn s (NatTwoWay (Ref clock-num a) (Ref clock-num b)))))
       (Cases (Case fast fast-up) (Case slow slow-up) (Case back-step track-down))
       (Indices x y) r))))))

(: carried-fast (Definition
   (Ref can Nat (Ref nat-two-way) (Ref is-one) 0)
   (Ref carry Clock (Ref two-way) Nat (Ref nat-two-way)
        (Ref clock-num) (Ref keeps-two-way) (Ref is-one) tick
        (Pair tock (Pair fast (Refl 1))))))

(: carried-slow (Definition
   (Ref can Nat (Ref nat-two-way) (Ref is-one) 0)
   (Ref carry Clock (Ref two-way) Nat (Ref nat-two-way)
        (Ref clock-num) (Ref keeps-two-way) (Ref is-one) tick
        (Pair tock (Pair slow (Refl 1))))))

(: only-fast-up (Definition
   (Pi d (Ref can Nat (Ref nat-two-way) (Ref is-one) 0) (Sort 0))
   (fn d (IndG NatTwoWay (Params) (fn a (fn b (fn r (Sort 0))))
     (Cases (Case fast-up End) (Case slow-up Void) (Case track-down Void))
     (Indices 0 (Fst d)) (Fst (Snd d))))))

(: distinct-carried-witnesses (Definition
   (Pi p (Id (Ref can Nat (Ref nat-two-way) (Ref is-one) 0)
             (Ref carried-fast) (Ref carried-slow)) Void)
   (fn p (J (Ref can Nat (Ref nat-two-way) (Ref is-one) 0) (Ref carried-fast)
     (fn d (Ref can Nat (Ref nat-two-way) (Ref is-one) 0)
       (fn h (Id (Ref can Nat (Ref nat-two-way) (Ref is-one) 0) (Ref carried-fast) d)
         (Ref only-fast-up d)))
     end (Ref carried-slow) p))))

!(DuplicateWitnesses
   (type:equal Clock (Fst (Ref tick-fast)) (Fst (Ref tick-slow)))
   (type:normal (Fst (Snd (Ref tick-fast))))
   (type:normal (Fst (Snd (Ref tick-slow))))
   (modal:status (type:equal (Ref can Clock (Ref two-way) (Ref is-tock) tick)
                   (Ref tick-fast) (Ref tick-slow)))
   (modal:status (type:check (Refl (Ref tick-fast))
                   (Id (Ref can Clock (Ref two-way) (Ref is-tock) tick)
                       (Ref tick-fast) (Ref tick-slow))))
   (car-atom (type:infer (Ref distinct-can-witnesses)))
   (type:normal (Ref over-step-code tock (Refl tock) tick fast))
   (type:normal (Ref over-step-code tock (Refl tock) tick slow))
   (type:equal Nat (Fst (Ref carried-fast)) (Fst (Ref carried-slow)))
   (type:normal (Fst (Snd (Ref carried-fast))))
   (type:normal (Fst (Snd (Ref carried-slow))))
   (modal:status (type:equal (Ref can Nat (Ref nat-two-way) (Ref is-one) 0)
                   (Ref carried-fast) (Ref carried-slow)))
   (car-atom (type:infer (Ref distinct-carried-witnesses))))

; 5. Refusals: reversed steps, wrong endpoints, and invalid maps.
;    Also prove constructively that constant-zero and out-of-range maps cannot
;    preserve Tick-tock into NatStep.
(: zero-ne-succ (Definition (Pi k Nat (Pi p (Id Nat 0 (succ k)) Void))
   (fn k (fn p (J Nat 0
     (fn n Nat (fn h (Id Nat 0 n)
       (IndG Nat (Params) (fn m (Sort 0))
         (Cases (Case zero End) (Case succ (fn j (fn ih Void)))) (Indices) n)))
     end (succ k) p)))))

(: no-nat-self-zero (Definition (Pi r (NatStep 0 0) Void)
   (fn r (App (App
     (IndG NatStep (Params)
       (fn a (fn b (fn s (Pi e (Id Nat b 0) (Pi f (Id Nat a 0) Void)))))
       (Cases (Case up (fn e (fn f (Ref zero-ne-succ 0 (Ref sym Nat 1 0 e)))))
              (Case down (fn e (fn f (Ref zero-ne-succ 0 (Ref sym Nat 1 0 f))))))
       (Indices 0 0) r)
     (Refl 0)) (Refl 0)))))

(: const-zero (Definition (Pi c Clock Nat) (fn c 0)))

(: const-zero-invalid (Definition
   (Pi k (Ref Preserves Clock (Ref turns) Nat (Ref nat-steps) (Ref const-zero)) Void)
   (fn k (Ref no-nat-self-zero (App (App (App k tick) tock) forth)))))

(: bad-num (Definition (Pi c Clock Nat)
   (fn c (IndG Clock (Params) (fn a Nat)
     (Cases (Case tick 0) (Case tock 2)) (Indices) c))))

(: one-ne-two (Definition (Pi p (Id Nat 1 2) Void)
   (fn p (J Nat 1
     (fn n Nat (fn h (Id Nat 1 n)
       (IndG Nat (Params) (fn k (Sort 0))
         (Cases (Case zero Void)
                (Case succ (fn m (fn ih
                  (IndG Nat (Params) (fn j (Sort 0))
                    (Cases (Case zero End) (Case succ (fn r (fn u Void)))) (Indices) m)))))
         (Indices) n)))
     end 2 p))))

(: no-nat-zero-two (Definition (Pi r (NatStep 0 2) Void)
   (fn r (App
     (IndG NatStep (Params)
       (fn a (fn b (fn s (Pi e (Id Nat b 2) Void))))
       (Cases (Case up (fn e (Ref one-ne-two e)))
              (Case down (fn e (Ref zero-ne-succ 1 e))))
       (Indices 0 2) r)
     (Refl 2)))))

(: bad-num-invalid (Definition
   (Pi k (Ref Preserves Clock (Ref turns) Nat (Ref nat-steps) (Ref bad-num)) Void)
   (fn k (Ref no-nat-zero-two (App (App (App k tick) tock) forth)))))

!(Refusals
   ; Reversed steps: forth used backwards from tock, home used backwards from tick
   (modal:status (type:check (Pair tick (Pair forth (Refl tick)))
                   (Ref can Clock (Ref turns) (Ref is-tick) tock)))
   (modal:status (type:check (Pair tock (Pair home (Refl tock)))
                   (Ref can Clock (Ref turns) (Ref is-tock) tick)))
   (modal:status (type:infer (Ref tock-from-tick tock (Refl tock) tick home)))
   ; Wrong endpoints: target mismatch, predicate mismatch, source mismatch
   (modal:status (type:check (Pair tick (Pair forth (Refl tick)))
                   (Ref can Clock (Ref turns) (Ref is-tock) tick)))
   (modal:status (type:check (Pair tock (Pair forth (Refl tick)))
                   (Ref can Clock (Ref turns) (Ref is-tock) tick)))
   (modal:status (type:check (Pair tock (Pair forth (Refl tock)))
                   (Ref can Clock (Ref turns) (Ref is-tock) tock)))
   (modal:status (type:check (Ref carried-tick)
                   (Ref can Nat (Ref nat-steps) (Ref is-zero) 0)))
   ; Invalid maps: constant-zero, swapped steps, out-of-range bad-num
   (modal:status (type:check (fn x (fn y (fn r up)))
                   (Ref Preserves Clock (Ref turns) Nat (Ref nat-steps) (Ref const-zero))))
   (modal:status (type:check
                   (fn x (fn y (fn r
                     (IndG Tick-tock (Params)
                       (fn a (fn b (fn s (NatStep (Ref clock-num a) (Ref clock-num b)))))
                       (Cases (Case forth down) (Case home up))
                       (Indices x y) r))))
                   (Ref Preserves Clock (Ref turns) Nat (Ref nat-steps) (Ref clock-num))))
   (modal:status (type:check (fn x (fn y (fn r up)))
                   (Ref Preserves Clock (Ref turns) Nat (Ref nat-steps) (Ref bad-num))))
   (car-atom (type:infer (Ref const-zero-invalid)))
   (car-atom (type:infer (Ref bad-num-invalid))))
