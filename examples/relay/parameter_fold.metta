; Parameterized length-indexed vector family with mapping, folding, dependent
; folding, and universal induction laws verified natively and via
; interface:translate-one.
;   - Family parameter: A : Sort 0
;   - Varying index:    n : Nat (vnil at zero, vcons n -> succ n)
;   - Recursive child:  tl : Vec A n
;   - &law-dfold:       open length-indexed dependent fold step on open tail xs
;   - &law-fusion:      open polymorphic fold-after-map fusion on [a, b]
;   - &law-fusion-tail: open polymorphic fold-after-map step on vcons a (vcons b xs)
;   - &univ-map-id:     universal induction law (vmap id xs = xs for all A, n, xs)
;                       using bare-motive J congruence, translated and replayed
;   - &false-order:     nearby false statement swapping fold order of a and b

!(import! &self interface)
!(import! &self principle)
!(import-as! &self mathematics math)

(: Vec (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
  (Constructors
    (vnil (Pi A (Sort 0) (Vec A zero)))
    (vcons (Pi A (Sort 0)
      (Pi n Nat (Pi hd A (Pi tl (Vec A n) (Vec A (succ n))))))))))

!(bind! &m (math:freeze))

; 1. Dependent fold step on open tail xs : Vec A n with accumulator family P : Nat -> Sort 0.
!(bind! &law-dfold (quote (Has
  (fn A (Sort 0) (fn P (Pi k Nat (Sort 0))
    (fn step (Pi k Nat (Pi x A (Pi acc (App P k) (App P (succ k)))))
      (fn base (App P zero) (fn n Nat (fn a A (fn b A (fn xs (Vec A n)
        (Refl (App (App (App step (succ n)) a)
          (App (App (App step n) b)
            (IndG Vec (Params A) (fn k (fn v (App P k)))
              (Cases
                (Case vnil base)
                (Case vcons (fn k (fn hd (fn tl (fn ih (App (App (App step k) hd) ih)))))))
              (Indices n) xs))))))))))))
  (Pi A (Sort 0) (Pi P (Pi k Nat (Sort 0))
    (Pi step (Pi k Nat (Pi x A (Pi acc (App P k) (App P (succ k)))))
      (Pi base (App P zero) (Pi n Nat (Pi a A (Pi b A (Pi xs (Vec A n)
        (Id (App P (succ (succ n)))
          (IndG Vec (Params A) (fn k (fn v (App P k)))
            (Cases
              (Case vnil base)
              (Case vcons (fn k (fn hd (fn tl (fn ih (App (App (App step k) hd) ih)))))))
            (Indices (succ (succ n)))
            (vcons A (succ n) a (vcons A n b xs)))
          (App (App (App step (succ n)) a)
            (App (App (App step n) b)
              (IndG Vec (Params A) (fn k (fn v (App P k)))
                (Cases
                  (Case vnil base)
                  (Case vcons (fn k (fn hd (fn tl (fn ih (App (App (App step k) hd) ih)))))))
                (Indices n) xs)))))))))))))))

; 2. Open polymorphic fold-after-map fusion on a 2-element vector [a, b].
!(bind! &law-fusion (quote (Has
  (fn A (Sort 0) (fn B (Sort 0) (fn C (Sort 0)
    (fn f (Pi x A B) (fn step (Pi y B (Pi acc C C)) (fn base C (fn a A (fn b A
      (Refl (App (App step (App f a)) (App (App step (App f b)) base)))))))))))
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi C (Sort 0)
    (Pi f (Pi x A B) (Pi step (Pi y B (Pi acc C C)) (Pi base C (Pi a A (Pi b A
      (Id C
        (IndG Vec (Params B) (fn k (fn v C))
          (Cases
            (Case vnil base)
            (Case vcons (fn k (fn hd (fn tl (fn ih (App (App step hd) ih)))))))
          (Indices (succ (succ zero)))
          (IndG Vec (Params A) (fn k (fn v (Vec B k)))
            (Cases
              (Case vnil (vnil B))
              (Case vcons (fn k (fn hd (fn tl (fn ih (vcons B k (App f hd) ih)))))))
            (Indices (succ (succ zero)))
            (vcons A (succ zero) a (vcons A zero b (vnil A)))))
        (App (App step (App f a)) (App (App step (App f b)) base))))))))))))))

; 3. Open-tail fold-after-map fusion step: 4 nested iota steps leaving neutral tail xs.
!(bind! &law-fusion-tail (quote (Has
  (fn A (Sort 0) (fn B (Sort 0) (fn C (Sort 0)
    (fn f (Pi x A B) (fn step (Pi y B (Pi acc C C)) (fn base C
      (fn n Nat (fn a A (fn b A (fn xs (Vec A n)
        (Refl (App (App step (App f a)) (App (App step (App f b))
          (IndG Vec (Params B) (fn k (fn v C))
            (Cases
              (Case vnil base)
              (Case vcons (fn k (fn hd (fn tl (fn ih (App (App step hd) ih)))))))
            (Indices n)
            (IndG Vec (Params A) (fn k (fn v (Vec B k)))
              (Cases
                (Case vnil (vnil B))
                (Case vcons (fn k (fn hd (fn tl (fn ih (vcons B k (App f hd) ih)))))))
              (Indices n) xs)))))))))))))))
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi C (Sort 0)
    (Pi f (Pi x A B) (Pi step (Pi y B (Pi acc C C)) (Pi base C
      (Pi n Nat (Pi a A (Pi b A (Pi xs (Vec A n)
        (Id C
          (IndG Vec (Params B) (fn k (fn v C))
            (Cases
              (Case vnil base)
              (Case vcons (fn k (fn hd (fn tl (fn ih (App (App step hd) ih)))))))
            (Indices (succ (succ n)))
            (IndG Vec (Params A) (fn k (fn v (Vec B k)))
              (Cases
                (Case vnil (vnil B))
                (Case vcons (fn k (fn hd (fn tl (fn ih (vcons B k (App f hd) ih)))))))
              (Indices (succ (succ n)))
              (vcons A (succ n) a (vcons A n b xs))))
          (App (App step (App f a)) (App (App step (App f b))
            (IndG Vec (Params B) (fn k (fn v C))
              (Cases
                (Case vnil base)
                (Case vcons (fn k (fn hd (fn tl (fn ih (App (App step hd) ih)))))))
              (Indices n)
              (IndG Vec (Params A) (fn k (fn v (Vec B k)))
                (Cases
                  (Case vnil (vnil B))
                  (Case vcons (fn k (fn hd (fn tl (fn ih (vcons B k (App f hd) ih)))))))
                (Indices n) xs))))))))))))))))))

; 4. Nearby false statement: swaps a and b in fold-after-map order (non-commutative step).
!(bind! &false-order (quote (Has
  (fn A (Sort 0) (fn B (Sort 0) (fn C (Sort 0)
    (fn f (Pi x A B) (fn step (Pi y B (Pi acc C C)) (fn base C (fn a A (fn b A
      (Refl (App (App step (App f b)) (App (App step (App f a)) base)))))))))))
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi C (Sort 0)
    (Pi f (Pi x A B) (Pi step (Pi y B (Pi acc C C)) (Pi base C (Pi a A (Pi b A
      (Id C
        (IndG Vec (Params B) (fn k (fn v C))
          (Cases
            (Case vnil base)
            (Case vcons (fn k (fn hd (fn tl (fn ih (App (App step hd) ih)))))))
          (Indices (succ (succ zero)))
          (IndG Vec (Params A) (fn k (fn v (Vec B k)))
            (Cases
              (Case vnil (vnil B))
              (Case vcons (fn k (fn hd (fn tl (fn ih (vcons B k (App f hd) ih)))))))
            (Indices (succ (succ zero)))
            (vcons A (succ zero) a (vcons A zero b (vnil A)))))
        (App (App step (App f b)) (App (App step (App f a)) base))))))))))))))

; 5. Universal algebraic induction law (vmap id xs = xs for all A, n, xs) with bare J motive.
!(bind! &univ-map-id (quote (Has
  (fn A (Sort 0) (fn n Nat (fn xs (Vec A n)
    (IndG Vec (Params A)
      (fn k (fn v
        (Id (Vec A k)
          (IndG Vec (Params A) (fn j (fn u (Vec A j)))
            (Cases (Case vnil (vnil A))
                   (Case vcons (fn j (fn h (fn t (fn r (vcons A j h r)))))))
            (Indices k) v)
          v)))
      (Cases
        (Case vnil (Refl (vnil A)))
        (Case vcons (fn k (fn hd (fn tl (fn ih
          (J (Vec A k)
            (IndG Vec (Params A) (fn j (fn u (Vec A j)))
              (Cases (Case vnil (vnil A))
                     (Case vcons (fn j (fn h (fn t (fn r (vcons A j h r)))))))
              (Indices k) tl)
            (fn y (fn q
              (Id (Vec A (succ k))
                (vcons A k hd
                  (IndG Vec (Params A) (fn j (fn u (Vec A j)))
                    (Cases (Case vnil (vnil A))
                           (Case vcons (fn j (fn h (fn t (fn r (vcons A j h r)))))))
                    (Indices k) tl))
                (vcons A k hd y))))
            (Refl (vcons A k hd
              (IndG Vec (Params A) (fn j (fn u (Vec A j)))
                (Cases (Case vnil (vnil A))
                       (Case vcons (fn j (fn h (fn t (fn r (vcons A j h r)))))))
                (Indices k) tl)))
            tl ih)))))))
      (Indices n) xs))))
  (Pi A (Sort 0) (Pi n Nat (Pi xs (Vec A n)
    (Id (Vec A n)
      (IndG Vec (Params A) (fn j (fn u (Vec A j)))
        (Cases (Case vnil (vnil A))
               (Case vcons (fn j (fn h (fn t (fn r (vcons A j h r)))))))
        (Indices n) xs)
      xs)))))))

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
; 1. Declared Vec equations + native/interface verification (reuse single fusion & univ plans).
!(bind! &fusion-plan (interface:plan &m &law-fusion 5000000))
!(bind! &univ-plan (interface:plan &m &univ-map-id 5000000))

!(let* (((Equations $_T $rules) (principle:equations &m Vec 0 Declared))
        ((Prepared $froute $_fmake $_frun) &fusion-plan)
        ((Prepared $uroute $_umake $_urun) &univ-plan))
   (FoldLaws
     (VecEquations (map-atom $rules (Law $label $_n $_rule $claim)
       (let (Judged $_k $_g $r) (math:review &m $claim) ($label (verdict $r)))))
     (DFold (inspect-trans &law-dfold))
     (Fusion (inspect-route &law-fusion $froute))
     (FusionTail (inspect-trans &law-fusion-tail))
     (UnivMapId (inspect-route &univ-map-id $uroute))
     (FalseOrder (inspect-trans &false-order))))

; 2. Concrete instantiations reusing the already-prepared plans:
;    non-commutative Pair fold records (1, 2), and universal map-id checks [0].
!(let* (((Prepared $_froute $fmake $frun) &fusion-plan)
        ((Prepared $_uroute $_umake $urun) &univ-plan)
        ($fargs (quote (Nat Nat (Sigma u Nat Nat)
          (fn x Nat (succ x))
          (fn y Nat (fn acc (Sigma u Nat Nat) (Pair y (Fst acc))))
          (Pair zero zero)
          zero (succ zero))))
        ((Judged $_fs $_fq (Normal $_fT $fval)) (App $frun $fargs))
        ((Instance $_fk $_fa (Has $_ft $srcT) (Has $_fu $dstT)) (App $fmake $fargs))
        ($uargs (quote (Nat (succ zero) (vcons Nat zero zero (vnil Nat)))))
        ((Judged $_us $_uq (Normal $_uT $uval)) (App $urun $uargs)))
   (ConcreteRuns
     (FusionRun $fval (car-atom (index-atom $srcT 2)) (car-atom (index-atom $dstT 2)))
     (UnivRun $uval)))
