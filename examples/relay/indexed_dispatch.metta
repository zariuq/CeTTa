; Parameterized proof-indexed finite dispatch family with an inline IndG
; under a typed binder and a first-order Nat observation.
;   - Family parameter: A : Sort 0 (answer payload type)
;   - Proof index:      w : Id (Sort 1) Nat Nat
;   - Recursive child:  branch : Pi input Nat (Dispatch A w)
;   - Minimal universe: Sort 2 (Sort 0 and Sort 1 fail large-field)
;   - Client pairs &src / &dst: inline IndG at w=p (p : Id (Sort 0) Nat Nat)
;     with bare method lambdas and small constant motive returning Nat, paired
;     with the handwritten explicit J lift at index and constructors.

(: Dispatch (Inductive 1
  (Pi A (Sort 0) (Pi w (Id (Sort 1) Nat Nat) (Sort 2)))
  (Constructors
    (done (Pi A (Sort 0) (Pi w (Id (Sort 1) Nat Nat)
      (Pi result A (Dispatch A w)))))
    (step (Pi A (Sort 0) (Pi w (Id (Sort 1) Nat Nat)
      (Pi key Nat
        (Pi branch (Pi input Nat (Dispatch A w))
          (Dispatch A w)))))))))

!(bind! &src (quote (Has
  (fn p (Id (Sort 0) Nat Nat)
    (IndG Dispatch (Params Nat)
      (fn u (fn d Nat))
      (Cases
        (Case done (fn u (fn res res)))
        (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
      (Indices p)
      (step Nat p (succ zero)
        (fn k Nat (step Nat p (succ k) (fn m Nat (done Nat p m)))))))
  (Pi p (Id (Sort 0) Nat Nat) Nat))))

!(bind! &dst (quote (Has
  (fn p (Id (Sort 0) Nat Nat)
    (IndG Dispatch (Params Nat)
      (fn u (fn d Nat))
      (Cases
        (Case done (fn u (fn res res)))
        (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
      (Indices
        (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p))
      (step Nat
        (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
        (succ zero)
        (fn k Nat
          (step Nat
            (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
            (succ k)
            (fn m Nat
              (done Nat
                (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
                m)))))))
  (Pi p (Id (Sort 0) Nat Nat) Nat))))

(= (recheck-at $term $target)
  (case (type:normal (Ann $target $term))
    (((Normal $_nt $val)
      (case (type:check $val $target)
        (((Checked $_rt) (Preserved $val))
         ($bad (LostCheck $bad)))))
     ($err (Refused $err)))))

(= (body-site $site)
  (case (scope:view $site)
    (((Children ($op $dom $body))
      (if (== (scope:view $op) (Leaf Lam)) (body-site $body) $site))
     ((Children ($op $body))
      (if (== (scope:view $op) (Leaf Lam)) (body-site $body) $site))
     ($_ $site))))

(= (site-nat $site)
  (case (scope:view $site)
    (((Leaf zero) 0)
     ((Children ($op $n))
      (if (== (scope:view $op) (Leaf succ)) (+ 1 (site-nat $n)) NonNat))
     ($_ NonNat))))

(= (verdict $res) (case $res (((Rejected $why $_q) (Rejected $why)) ($other (car-atom $other)))))

; 1. Family induction shape, native type:check and open normalization of &src vs &dst.
!(let* (((Has $s $ts) &src)
        ((Has $d $td) &dst)
        ((Preserved $vs) (recheck-at $s $ts))
        ((Preserved $vd) (recheck-at $d $td)))
   (DispatchPairs
     (InductionHead (car-atom (type:induction Dispatch)))
     (CheckSrc (verdict (type:check $s $ts)))
     (CheckDst (verdict (type:check $d $td)))
     (OpenSrcNorm (site-nat (body-site (Contextual 0 $vs))))
     (OpenDstNorm (site-nat (body-site (Contextual 0 $vd))))
     (OpenDefEq (verdict (type:equal $ts $s $d)))))

; 2. Reduction at reflexivity (Refl Nat): kernel normalization, definitional equality, and live execution.
!(let* (((Has $s $ts) &src)
        ((Has $d $td) &dst)
        ((Preserved $rs) (recheck-at (quote (App (Ann $ts $s) (Refl Nat))) Nat))
        ((Preserved $rd) (recheck-at (quote (App (Ann $td $d) (Refl Nat))) Nat))
        ($live-s (App $s (Refl Nat)))
        ($live-d (App $d (Refl Nat))))
   (ReflReduction
     (KernelSrc $rs)
     (KernelDst $rd)
     (KernelDefEq (verdict (type:equal Nat
       (App (Ann $ts $s) (Refl Nat))
       (App (Ann $td $d) (Refl Nat)))))
     (LiveAgree (== $live-s $live-d) $live-s)))

; 3. Negative controls: shifted child (implicit Sort 0 and exact Sort 1), shifted IndG index,
;    wrong child domain, wrong parameter on scrutinee, and downhill Sort 2 index.
!(Negatives
   (ShiftedChildImplicit (verdict (type:check
     (fn p (Id (Sort 0) Nat Nat) (fn q (Id (Sort 0) Nat Nat)
       (IndG Dispatch (Params Nat)
         (fn u (fn d Nat))
         (Cases
           (Case done (fn u (fn res res)))
           (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
         (Indices p)
         (step Nat p zero (fn k Nat (done Nat q k))))))
     (Pi p (Id (Sort 0) Nat Nat) (Pi q (Id (Sort 0) Nat Nat) Nat)))))
   (ShiftedChildExact (verdict (type:check
     (fn p (Id (Sort 1) Nat Nat) (fn q (Id (Sort 1) Nat Nat)
       (IndG Dispatch (Params Nat)
         (fn u (fn d Nat))
         (Cases
           (Case done (fn u (fn res res)))
           (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
         (Indices p)
         (step Nat p zero (fn k Nat (done Nat q k))))))
     (Pi p (Id (Sort 1) Nat Nat) (Pi q (Id (Sort 1) Nat Nat) Nat)))))
   (ShiftedIndexImplicit (verdict (type:check
     (fn p (Id (Sort 0) Nat Nat) (fn q (Id (Sort 0) Nat Nat)
       (IndG Dispatch (Params Nat)
         (fn u (fn d Nat))
         (Cases
           (Case done (fn u (fn res res)))
           (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
         (Indices q)
         (step Nat p zero (fn k Nat (done Nat p k))))))
     (Pi p (Id (Sort 0) Nat Nat) (Pi q (Id (Sort 0) Nat Nat) Nat)))))
   (WrongChildDomain (verdict (type:check
     (fn p (Id (Sort 0) Nat Nat)
       (IndG Dispatch (Params Nat)
         (fn u (fn d Nat))
         (Cases
           (Case done (fn u (fn res res)))
           (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
         (Indices p)
         (step Nat p zero (fn b Bool (done Nat p zero)))))
     (Pi p (Id (Sort 0) Nat Nat) Nat))))
   (WrongParamScrutinee (verdict (type:check
     (fn p (Id (Sort 0) Nat Nat)
       (IndG Dispatch (Params Bool)
         (fn u (fn d Nat))
         (Cases
           (Case done (fn u (fn res zero)))
           (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
         (Indices p)
         (done Nat p zero)))
     (Pi p (Id (Sort 0) Nat Nat) Nat))))
   (LargeIndexRefused (verdict (type:check
     (fn p (Id (Sort 2) Nat Nat)
       (IndG Dispatch (Params Nat)
         (fn u (fn d Nat))
         (Cases
           (Case done (fn u (fn res res)))
           (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
         (Indices p)
         (done Nat p zero)))
     (Pi p (Id (Sort 2) Nat Nat) Nat)))))
