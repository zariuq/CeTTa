; Parameterized recursive family whose fork constructor carries a function
; selecting a dependent pair (Sigma k Nat (Reply A k)) of a Nat horizon and
; a child at that horizon, plus a base leaf constructor.
;   - &law: open iota identity over x : Nat through two nested dependent-pair
;     fork layers where recursive (App ih h) contributes to the Nat result.
;   - &neutral: one iota step over a fork whose dependent-pair child is a
;     neutral subject r : Reply Nat x, yielding a residual neutral IndG.

(: Reply (Inductive 1
  (Pi A (Sort 0) (Pi horizon Nat (Sort 0)))
  (Constructors
    (leaf (Pi A (Sort 0) (Pi h Nat (Pi val A (Reply A h)))))
    (fork (Pi A (Sort 0) (Pi h Nat
      (Pi next (Pi req Nat (Sigma k Nat (Reply A k)))
        (Reply A (succ h)))))))))

!(bind! &law (quote (Has
  (fn x Nat (Refl (succ (succ (succ (succ x))))))
  (Pi x Nat
    (Id Nat
      (IndG Reply (Params Nat)
        (fn i (fn r Nat))
        (Cases
          (Case leaf (fn h (fn val val)))
          (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
        (Indices (succ x))
        (fork Nat x
          (fn req Nat
            (Pair (succ (succ req))
              (fork Nat (succ req)
                (fn sub Nat
                  (Pair sub (leaf Nat sub (succ sub)))))))))
      (succ (succ (succ (succ x)))))))))

!(bind! &neutral (quote (Has
  (fn x Nat (fn r (Reply Nat x)
    (Refl (succ
      (IndG Reply (Params Nat)
        (fn i (fn t Nat))
        (Cases
          (Case leaf (fn h (fn val val)))
          (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
        (Indices x) r)))))
  (Pi x Nat (Pi r (Reply Nat x)
    (Id Nat
      (IndG Reply (Params Nat)
        (fn i (fn t Nat))
        (Cases
          (Case leaf (fn h (fn val val)))
          (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
        (Indices (succ x))
        (fork Nat x (fn req Nat (Pair x r))))
      (succ
        (IndG Reply (Params Nat)
          (fn i (fn t Nat))
          (Cases
            (Case leaf (fn h (fn val val)))
            (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
          (Indices x) r))))))))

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

(= (succ-chain $site $n)
  (case (scope:view $site)
    (((Children ($op $arg))
      (if (== (scope:view $op) (Leaf succ))
        (succ-chain $arg (+ $n 1))
        (Chain $n (scope:view $op))))
     ((Children ($op $fam $_p $_m $_c $_i $subj))
      (Chain $n (NeutralIndG (scope:view $op) (scope:view $fam) (scope:view $subj))))
     ($leaf (Chain $n $leaf)))))

(= (refl-summary $site)
  (case (scope:view (body-site $site))
    (((Children ($op $arg))
      (if (== (scope:view $op) (Leaf Refl))
        (ReflOf (succ-chain $arg 0))
        (NotRefl (scope:view $op))))
     ($other (NotRefl $other)))))

(= (verdict $res) (case $res (((Rejected $why $_q) (Rejected $why)) ($other (car-atom $other)))))

; 1. Family induction shape, native checks of &law and &neutral, non-selected
;    fork method on leaf, and closed instantiation at zero.
!(let* (((Has $lw $tlw) &law)
        ((Has $nt $tnt) &neutral)
        ((Preserved $vlw) (recheck-at $lw $tlw))
        ((Preserved $vnt) (recheck-at $nt $tnt))
        ((Preserved $clw) (recheck-at (quote (App (Ann $tlw $lw) zero))
          (quote (Id Nat (succ (succ (succ (succ zero)))) (succ (succ (succ (succ zero))))))))
        ($live-lw (App $lw zero)))
   (ReplyLaws
     (InductionHead (car-atom (type:induction Reply)))
     (CheckLaw (verdict (type:check $lw $tlw)))
     (CheckNeutral (verdict (type:check $nt $tnt)))
     (LawNorm (refl-summary (Contextual 0 $vlw)))
     (NeutralNorm (refl-summary (Contextual 0 $vnt)))
     (LeafChangedFork (verdict (type:check
       (fn x Nat (Refl x))
       (Pi x Nat
         (Id Nat
           (IndG Reply (Params Nat) (fn i (fn t Nat))
             (Cases
               (Case leaf (fn h (fn val val)))
               (Case fork (fn h (fn next (fn ih (succ (succ (App ih h))))))))
             (Indices x) (leaf Nat x x))
           (IndG Reply (Params Nat) (fn i (fn t Nat))
             (Cases
               (Case leaf (fn h (fn val val)))
               (Case fork (fn h (fn next (fn ih zero)))))
             (Indices x) (leaf Nat x x)))))))
     (ClosedAtZero (== $clw $live-lw) $clw)))

; 2. Negative controls: wrong iota RHS, changed leaf method on neutral residual,
;    shifted dependent-pair horizon, shifted IndG index, and parameter mismatch.
!(Negatives
   (WrongRhs (verdict (type:check
     (fn x Nat (Refl (succ (succ (succ x)))))
     (Pi x Nat
       (Id Nat
         (IndG Reply (Params Nat) (fn i (fn r Nat))
           (Cases
             (Case leaf (fn h (fn val val)))
             (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
           (Indices (succ x))
           (fork Nat x
             (fn req Nat
               (Pair (succ (succ req))
                 (fork Nat (succ req)
                   (fn sub Nat
                     (Pair sub (leaf Nat sub (succ sub)))))))))
         (succ (succ (succ x))))))))
   (NeutralChangedLeaf (verdict (type:check
     (fn x Nat (fn r (Reply Nat x)
       (Refl (succ
         (IndG Reply (Params Nat) (fn i (fn t Nat))
           (Cases
             (Case leaf (fn h (fn val (succ val))))
             (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
           (Indices x) r)))))
     (Pi x Nat (Pi r (Reply Nat x)
       (Id Nat
         (IndG Reply (Params Nat) (fn i (fn t Nat))
           (Cases
             (Case leaf (fn h (fn val val)))
             (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
           (Indices (succ x))
           (fork Nat x (fn req Nat (Pair x r))))
         (succ
           (IndG Reply (Params Nat) (fn i (fn t Nat))
             (Cases
               (Case leaf (fn h (fn val (succ val))))
               (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
             (Indices x) r))))))))
   (ShiftedPairHorizon (verdict (type:check
     (fn x Nat
       (IndG Reply (Params Nat) (fn i (fn r Nat))
         (Cases
           (Case leaf (fn h (fn val val)))
           (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
         (Indices (succ x))
         (fork Nat x (fn req Nat (Pair (succ req) (leaf Nat req req))))))
     (Pi x Nat Nat))))
   (ShiftedIndGIndex (verdict (type:check
     (fn x Nat
       (IndG Reply (Params Nat) (fn i (fn r Nat))
         (Cases
           (Case leaf (fn h (fn val val)))
           (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
         (Indices x)
         (fork Nat x (fn req Nat (Pair req (leaf Nat req req))))))
     (Pi x Nat Nat))))
   (WrongParam (verdict (type:check
     (fn x Nat
       (IndG Reply (Params Bool) (fn i (fn r Nat))
         (Cases
           (Case leaf (fn h (fn val zero)))
           (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
         (Indices x)
         (leaf Nat x x)))
     (Pi x Nat Nat)))))
