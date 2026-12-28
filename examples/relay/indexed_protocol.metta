; Proof-indexed higher-order protocol tree with a function-valued
; recursive field (Pi input Nat (Protocol w)), indexed by w : Id (Sort 1) Nat Nat.
; Demonstrates:
;   1. finite one-layer choice (step-once) and dependent fold (fold-protocol)
;      consuming that exact proof index on open w, explicit J w(p), and Refl Nat,
;   2. native type:check of implicit source pairs (strictly within Pi, Sigma,
;      Id/Refl, explicit fn domains, Nat, Protocol, reply, branch, Pair) using
;      p : Id (Sort 0) Nat Nat in constructors AND requested family, paired with
;      handwritten explicit J destinations, and
;   3. non-vacuous shifted-index and wrong-child refusals.

; Minimal universe for storing/indexing w : Id (Sort 1) Nat Nat is Sort 2.
(: Protocol (Inductive 0 (Pi w (Id (Sort 1) Nat Nat) (Sort 2))
  (Constructors
    (reply (Pi w (Id (Sort 1) Nat Nat) (Pi out Nat (Protocol w))))
    (branch (Pi w (Id (Sort 1) Nat Nat)
      (Pi probe Nat
        (Pi cont (Pi input Nat (Protocol w))
          (Protocol w))))))))

; Finite one-layer choice: peels exactly one branch at probe while
; preserving the exact proof index w (leaves reply and deeper layers intact).
(: step-once (Definition
  (Pi w (Id (Sort 1) Nat Nat) (Pi t (Protocol w) (Protocol w)))
  (fn w (fn t
    (IndG Protocol (Params)
      (fn u (fn tr (Protocol u)))
      (Cases
        (Case reply (fn u (fn v (reply u v))))
        (Case branch (fn u (fn probe (fn cont (fn ih (App cont probe)))))))
      (Indices w) t)))))

; Dependent fold: follows each finite probe through the function-valued
; recursive IH and returns (depth + leaf-value, Refl w) at the exact index w.
(: fold-protocol (Definition
  (Pi w (Id (Sort 1) Nat Nat) (Pi t (Protocol w)
    (Sigma out Nat (Id (Id (Sort 1) Nat Nat) w w))))
  (fn w (fn t
    (IndG Protocol (Params)
      (fn u (fn tr (Sigma out Nat (Id (Id (Sort 1) Nat Nat) u u))))
      (Cases
        (Case reply (fn u (fn v (Pair v (Refl u)))))
        (Case branch (fn u (fn probe (fn cont (fn ih
          (Pair (succ (Fst (App ih probe))) (Snd (App ih probe)))))))))
      (Indices w) t)))))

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

(= (step-summary $site)
  (case (scope:view (body-site $site))
    (((Children ($op $idx $probe $cont))
      (case (scope:view (body-site $cont))
        (((Children ($rop $ridx $rval))
          (StepShape (scope:view $op) (scope:view $idx) (site-nat $probe)
            (ReplyChild (scope:view $rop) (scope:view $ridx) (scope:view $rval))))
         ($other (StepOther $other)))))
     ($other (StepOther $other)))))

(= (witness-summary $site)
  (case (scope:view $site)
    (((Children ($op $_A $_a $_P $_base $_b $proof))
      (JOn (scope:view $op) (scope:view $proof)))
     ($other $other))))

(= (fold-summary $site)
  (case (scope:view (body-site $site))
    (((Children ($op $fst $snd))
      (case (scope:view $snd)
        (((Children ($r $arg))
          (FoldShape (scope:view $op) (site-nat $fst) (scope:view $r) (witness-summary $arg)))
         ($other (FoldOther $other)))))
     ($other (BodyOther $other)))))

(= (verdict $res) (case $res (((Rejected $why $_q) (Rejected $why)) ($other (car-atom $other)))))

; Implicit source pairs (strict fragment: Pi, Sigma, Id/Refl, explicit lambda
; domains, Nat, Protocol, reply, branch, Pair — no Ref/IndG/J/Ann/bare fn).
!(bind! &src-leaf (quote (Has
   (fn p (Id (Sort 0) Nat Nat) (reply p zero))
   (Pi p (Id (Sort 0) Nat Nat) (Protocol p)))))

!(bind! &src-branch (quote (Has
   (fn p (Id (Sort 0) Nat Nat)
     (branch p (succ zero) (fn k Nat (reply p k))))
   (Pi p (Id (Sort 0) Nat Nat) (Protocol p)))))

!(bind! &src-sigma (quote (Has
   (fn p (Id (Sort 0) Nat Nat)
     (Pair p (branch p (succ zero) (fn k Nat (reply p k)))))
   (Pi p (Id (Sort 0) Nat Nat) (Sigma q (Id (Sort 1) Nat Nat) (Protocol q))))))

; Handwritten explicit J destinations for the exact same three pairs.
!(bind! &dst-leaf (quote (Has
   (fn p (Id (Sort 0) Nat Nat)
     (reply (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
            zero))
   (Pi p (Id (Sort 0) Nat Nat)
     (Protocol (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p))))))

!(bind! &dst-branch (quote (Has
   (fn p (Id (Sort 0) Nat Nat)
     (branch (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
       (succ zero)
       (fn k Nat
         (reply (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
                k))))
   (Pi p (Id (Sort 0) Nat Nat)
     (Protocol (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p))))))

!(bind! &dst-sigma (quote (Has
   (fn p (Id (Sort 0) Nat Nat)
     (Pair (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
       (branch (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
         (succ zero)
         (fn k Nat
           (reply (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
                  k)))))
   (Pi p (Id (Sort 0) Nat Nat) (Sigma q (Id (Sort 1) Nat Nat) (Protocol q))))))

; 1. Family induction shape + finite one-layer choice & dependent fold on open w,
;    open explicit-J widened w(p), and concrete executable Refl Nat.
!(let* (($t-open-step (quote (Pi w (Id (Sort 1) Nat Nat) (Protocol w))))
        ($t-open-fold (quote (Pi w (Id (Sort 1) Nat Nat)
                        (Sigma out Nat (Id (Id (Sort 1) Nat Nat) w w)))))
        ($t-j-fold (quote (Pi p (Id (Sort 0) Nat Nat)
                     (Sigma out Nat
                       (Id (Id (Sort 1) Nat Nat)
                           (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
                           (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p))))))
        ((Preserved $v-step) (recheck-at
           (quote (fn w (Id (Sort 1) Nat Nat)
             (Ref step-once w
               (branch w (succ zero) (fn k Nat (branch w k (fn m Nat (reply w m))))))))
           $t-open-step))
        ((Preserved $v-fold) (recheck-at
           (quote (fn w (Id (Sort 1) Nat Nat)
             (Ref fold-protocol w
               (branch w (succ zero) (fn k Nat (branch w k (fn m Nat (reply w m))))))))
           $t-open-fold))
        ((Has $db $_tb) &dst-branch)
        ((Preserved $v-jfold) (recheck-at
           (quote (fn p (Id (Sort 0) Nat Nat)
             (Ref fold-protocol
               (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
               (App $db p))))
           $t-j-fold))
        ($live-step (Ref step-once (Refl Nat)
                      (branch (Refl Nat) (succ zero) (fn k Nat (reply (Refl Nat) (succ k))))))
        ($live-fold (Ref fold-protocol (Refl Nat)
                      (branch (Refl Nat) (succ zero)
                        (fn k Nat (branch (Refl Nat) k (fn m Nat (reply (Refl Nat) m))))))))
   (ProtocolOps
     (InductionHead (car-atom (type:induction Protocol)))
     (OpenStep (step-summary (Contextual 0 $v-step)))
     (OpenFold (fold-summary (Contextual 0 $v-fold)))
     (OpenJFold (fold-summary (Contextual 0 $v-jfold)))
     (LiveStep $live-step)
     (LiveFold $live-fold)))

; 2. Native type:check of implicit source pairs vs handwritten explicit J
;    destinations, plus open non-convertibility vs closed Refl agreement.
!(let* (((Has $sl $tl) &src-leaf)
        ((Has $sb $tb) &src-branch)
        ((Has $ss $ts) &src-sigma)
        ((Has $dl $tdl) &dst-leaf)
        ((Has $db $tdb) &dst-branch)
        ((Has $ds $tds) &dst-sigma)
        ((Preserved $_vsl) (recheck-at $sl $tl))
        ((Preserved $_vsb) (recheck-at $sb $tb))
        ((Preserved $_vss) (recheck-at $ss $ts))
        ((Preserved $_vdl) (recheck-at $dl $tdl))
        ((Preserved $_vdb) (recheck-at $db $tdb))
        ((Preserved $_vds) (recheck-at $ds $tds))
        ($closed-src-fold (Ref fold-protocol (Refl Nat) (App $sb (Refl Nat))))
        ($closed-dst-fold (Ref fold-protocol (Refl Nat) (App $db (Refl Nat)))))
   (ImplicitVsExplicit
     (CheckedSources
       (verdict (type:check $sl $tl))
       (verdict (type:check $sb $tb))
       (verdict (type:check $ss $ts)))
     (CheckedExplicitJ
       (verdict (type:check $dl $tdl))
       (verdict (type:check $db $tdb))
       (verdict (type:check $ds $tds)))
     (OpenSigmaDefEq (verdict (type:equal $ts $ss $ds)))
     (ClosedDefEq
       (verdict (type:equal (Protocol (Refl Nat))
         (App (Ann $tl $sl) (Refl Nat)) (App (Ann $tdl $dl) (Refl Nat))))
       (verdict (type:equal (Protocol (Refl Nat))
         (App (Ann $tb $sb) (Refl Nat)) (App (Ann $tdb $db) (Refl Nat))))
       (verdict (type:equal (Sigma q (Id (Sort 1) Nat Nat) (Protocol q))
         (App (Ann $ts $ss) (Refl Nat)) (App (Ann $tds $ds) (Refl Nat)))))
     (ClosedFoldAgree (== $closed-src-fold $closed-dst-fold) $closed-dst-fold)))

; 3. Negative shifted-index and wrong-child refusals (all against well-typed,
;    inhabited targets).
!(let* (((Has $sl $tl) &src-leaf)
        ((Has $dl $tdl) &dst-leaf))
   (Negatives
     (ShiftedReplyIndex (verdict (type:check
       (fn p (Id (Sort 1) Nat Nat) (fn q (Id (Sort 1) Nat Nat) (reply p zero)))
       (Pi p (Id (Sort 1) Nat Nat) (Pi q (Id (Sort 1) Nat Nat) (Protocol q))))))
     (ShiftedChildIndex (verdict (type:check
       (fn p (Id (Sort 1) Nat Nat) (fn q (Id (Sort 1) Nat Nat)
         (branch p zero (fn k Nat (reply q k)))))
       (Pi p (Id (Sort 1) Nat Nat) (Pi q (Id (Sort 1) Nat Nat) (Protocol p))))))
     (ShiftedImplicitReply (verdict (type:check
       (fn p (Id (Sort 0) Nat Nat) (fn q (Id (Sort 0) Nat Nat) (reply p zero)))
       (Pi p (Id (Sort 0) Nat Nat) (Pi q (Id (Sort 0) Nat Nat) (Protocol q))))))
     (ShiftedImplicitChild (verdict (type:check
       (fn p (Id (Sort 0) Nat Nat) (fn q (Id (Sort 0) Nat Nat)
         (branch p zero (fn k Nat (reply q k)))))
       (Pi p (Id (Sort 0) Nat Nat) (Pi q (Id (Sort 0) Nat Nat) (Protocol p))))))
     (ImplicitAtExplicitTarget (verdict (type:check $sl $tdl)))
     (ExplicitAtImplicitTarget (verdict (type:check $dl $tl)))
     (NonFunctionChild (verdict (type:check
       (fn p (Id (Sort 1) Nat Nat) (branch p zero (reply p zero)))
       (Pi p (Id (Sort 1) Nat Nat) (Protocol p)))))
     (WrongReturnChild (verdict (type:check
       (fn p (Id (Sort 1) Nat Nat) (branch p zero (fn k Nat k)))
       (Pi p (Id (Sort 1) Nat Nat) (Protocol p)))))
     (WrongDomainChild (verdict (type:check
       (fn p (Id (Sort 1) Nat Nat) (branch p zero (fn b Bool (reply p zero))))
       (Pi p (Id (Sort 1) Nat Nat) (Protocol p)))))
     (LargeIndexRefused (verdict (type:check
       (fn p (Id (Sort 2) Nat Nat) (Pair p (reply p zero)))
       (Pi p (Id (Sort 2) Nat Nat) (Sigma q (Id (Sort 1) Nat Nat) (Protocol q))))))))

; 4. Infer the transports in the local declaration interface. The
; handwritten destinations above are used only for comparison.
!(import! &self interface)
!(import-as! &self mathematics math)
!(bind! &protocol (math:freeze))
(= (cross $q (Has $expected $type) $projection)
   (let* (($route (interface:translate-one &protocol $q 2000000))
          ((Translation $key $slots $input (Has $value $result) $proof) $route)
          ($closed (quote (App (Ann $result $value) (Refl Nat))))
          ($tree (if (== $projection Second) (quote (Snd $closed)) $closed)))
     (Route (map-atom $slots (Slot $name $role $T) $name)
            (== $route (interface:replay &protocol $q $route 2000000))
            (verdict (type:equal $result $value $expected))
            (verdict (type:equal $type $expected $value))
            (type:normal (Ref fold-protocol (Refl Nat) $tree)))))
!(cross &src-leaf &dst-leaf Whole)
!(cross &src-branch &dst-branch Whole)
!(cross &src-sigma &dst-sigma Second)

; The same change can pass through the public type of a named fold.
; Its implementation remains in the module. Run the restored reference.
!(bind! &call (quote (Has
  (fn p (Id (Sort 0) Nat Nat)
    (Ref fold-protocol p (branch p (succ zero) (fn k Nat (reply p k)))))
  (Pi p (Id (Sort 0) Nat Nat) (Sigma out Nat (Id (Id (Sort 1) Nat Nat) p p))))))
!(let* (($route (interface:translate-one &protocol &call 3000000))
        ((Translation $key $slots $input (Has $f $T) $article) $route))
   (ThroughFold (map-atom $slots (Slot $name $role $type) $name)
      (== $route (interface:replay &protocol &call $route 3000000))
      (type:normal (App (Ann $T $f) (Refl Nat)))))
