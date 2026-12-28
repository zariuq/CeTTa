; Certified calibration records indexed by a profile pairing a curve
; (Nat -> Nat) with a sample point (Nat). Uses dependent transport J
; and record/proof consumers (IndG) to recheck:
;   1. a permitted pair + function eta expansion,
;   2. genuine non-convertible index changes (open computational and abstract),
;   3. refused index mismatches without a path,
;   4. Code/quote observations where literal syntax distinguishes what
;      conversion equates, and
;   5. which observations survive replacement of the curve.

(: Profile (Definition (Sort 0) (Sigma step (Pi n Nat Nat) Nat)))

(: Record (Inductive 0 (Pi spec (Ref Profile) (Sort 0))
  (Constructors
    (entry (Pi spec (Ref Profile) (Pi reading Nat
      (Pi ok (Id Nat (App (Fst spec) (Snd spec)) reading)
        (Record spec))))))))

; Dependent transport over Profile built directly from J.
(: transport (Definition
  (Pi P (Pi s (Ref Profile) (Sort 0))
    (Pi s1 (Ref Profile) (Pi s2 (Ref Profile)
      (Pi eq (Id (Ref Profile) s1 s2)
        (Pi r (App P s1) (App P s2))))))
  (fn P (fn s1 (fn s2 (fn eq (fn r
    (J (Ref Profile) s1
      (fn s (Ref Profile) (fn h (Id (Ref Profile) s1 s) (App P s)))
      r s2 eq))))))))

; Record consumer: extracts the reading and its transported proof via IndG.
(: reading-of (Definition (Pi spec (Ref Profile) (Pi r (Record spec) Nat))
  (fn spec (fn r
    (IndG Record (Params) (fn s (fn rec Nat))
      (Cases (Case entry (fn s (fn reading (fn ok reading)))))
      (Indices spec) r)))))

(: proof-of (Definition
  (Pi spec (Ref Profile) (Pi r (Record spec)
    (Id Nat (App (Fst spec) (Snd spec)) (Ref reading-of spec r))))
  (fn spec (fn r
    (IndG Record (Params)
      (fn s (fn rec (Id Nat (App (Fst s) (Snd s)) (Ref reading-of s rec))))
      (Cases (Case entry (fn s (fn reading (fn ok ok)))))
      (Indices spec) r)))))

; Combined pair-eta and function-eta on a Profile.
(: eta-profile (Definition (Pi s (Ref Profile) (Ref Profile))
  (fn s (Pair (fn n Nat (App (Fst s) n)) (Snd s)))))

; Right-zero arithmetic law proved by Nat induction + J, lifted to Profile.
(: plus (Definition (Pi m Nat (Pi n Nat Nat))
  (fn m (fn n (IndG Nat (Params) (fn k Nat)
    (Cases (Case zero n) (Case succ (fn k (fn ih (succ ih)))))
    (Indices) m)))))

(: plus-zero (Definition (Pi m Nat (Id Nat (Ref plus m zero) m))
  (fn m (IndG Nat (Params) (fn k (Id Nat (Ref plus k zero) k))
    (Cases (Case zero (Refl zero))
           (Case succ (fn k (fn ih
             (J Nat (Ref plus k zero)
               (fn y Nat (fn p (Id Nat (Ref plus k zero) y)
                 (Id Nat (succ (Ref plus k zero)) (succ y))))
               (Refl (succ (Ref plus k zero))) k ih)))))
    (Indices) m))))

(: pair-path (Definition
  (Pi f (Pi k Nat Nat) (Pi n Nat
    (Id (Ref Profile) (Pair f (Ref plus n zero)) (Pair f n))))
  (fn f (fn n
    (J Nat (Ref plus n zero)
      (fn y Nat (fn p (Id Nat (Ref plus n zero) y)
        (Id (Ref Profile) (Pair f (Ref plus n zero)) (Pair f y))))
      (Refl (Pair f (Ref plus n zero))) n (Ref plus-zero n))))))

(: bump (Definition (Pi n Nat Nat) (fn n (succ n))))

; Check at the target type and normalize via Ann in one step, then
; recheck the normalized value directly at that dependent target type.
(= (recheck-at $term $target)
  (case (type:normal (Ann $target $term))
    (((Normal $_nt $val)
      (case (type:check $val $target)
        (((Checked $_rt) (Preserved $val))
         ($bad (LostCheck $bad)))))
     ($err (Refused $err)))))

; Peel leading lambdas safely via scope:view on a Contextual site,
; returning (Bound i) when J iota-reduced or (Leaf J)/(Leaf IndG) when neutral.
(= (body-head $site)
  (case (scope:view $site)
    (((Children ($op $dom $body))
      (if (== (scope:view $op) (Leaf Lam)) (body-head $body) (scope:view $op)))
     ((Children ($op $body))
      (if (== (scope:view $op) (Leaf Lam)) (body-head $body) (scope:view $op)))
     ((Children $parts) (scope:view (car-atom $parts)))
     ($leaf $leaf))))

; End-to-end record + proof consumer on a concrete transported record.
(= (consume-record $target $rec)
  (case (recheck-at $rec (quote (Record $target)))
    (((Preserved $norm-rec)
      (case (recheck-at (quote (Ref reading-of $target $norm-rec)) (quote Nat))
        (((Preserved $reading)
          (case (recheck-at (quote (Ref proof-of $target $norm-rec))
                            (quote (Id Nat (App (Fst $target) (Snd $target)) $reading)))
            (((Preserved $proof) (Consumed $reading $proof))
             ($bad (BadProof $bad)))))
         ($bad (BadReading $bad)))))
     ($bad (BadRecord $bad)))))

(= (verdict $res) (case $res (((Rejected $why $_q) (Rejected $why)) ($other (car-atom $other)))))

; 1. Permitted eta expansion (pair + function): direct cast and J-on-Refl
;    both recheck, iota-reduce to the same plain variable body (idx), and
;    compute cleanly through the concrete record and proof consumer.
!(bind! &eta-type (quote (Pi s (Ref Profile) (Pi r (Record s) (Record (Ref eta-profile s))))))
!(bind! &eta-direct (quote (fn s (Ref Profile) (fn r (Record s) r))))
!(bind! &eta-via-j (quote (fn s (Ref Profile) (fn r (Record s)
   (Ref transport (fn u (Record u)) s (Ref eta-profile s) (Refl s) r)))))
!(let* (($ty &eta-type) ($direct &eta-direct) ($via-j &eta-via-j)
        ((Preserved $vd) (recheck-at $direct $ty))
        ((Preserved $vj) (recheck-at $via-j $ty))
        ($spec (quote (Pair (Ref bump) (succ zero))))
        ($sample (quote (entry $spec (succ (succ zero)) (Refl (succ (succ zero)))))))
   (Eta
     (ReducedHead (body-head (Contextual 0 $vj)))
     (SameNormal (== $vd $vj))
     (EqualVal (verdict (type:equal $ty $direct $via-j)))
     (DirectConcrete (consume-record (quote (Ref eta-profile $spec)) $sample))
     (ViaJConcrete (consume-record (quote (Ref eta-profile $spec))
        (quote (Ref transport (fn u (Record u)) $spec (Ref eta-profile $spec) (Refl $spec) $sample))))))

; 2. Genuine non-convertible index changes:
;    (a) open computational change Pair(f, plus n 0) -> Pair(f, n) via J + plus-zero,
;    (b) abstract change s1 -> s2 along an arbitrary path eq, plus proof extraction,
;    (c) concrete consumption computing through J iota-reduction.
!(bind! &open-type (quote (Pi f (Pi k Nat Nat) (Pi n Nat
   (Pi r (Record (Pair f (Ref plus n zero))) (Record (Pair f n)))))))
!(let* (($open-transport (quote (fn f (Pi k Nat Nat) (fn n Nat
           (fn r (Record (Pair f (Ref plus n zero)))
             (Ref transport (fn u (Record u))
               (Pair f (Ref plus n zero)) (Pair f n) (Ref pair-path f n) r))))))
        ($abs-type (quote (Pi s1 (Ref Profile) (Pi s2 (Ref Profile)
           (Pi eq (Id (Ref Profile) s1 s2) (Pi r (Record s1) (Record s2)))))))
        ($abs-transport (quote (fn s1 (Ref Profile) (fn s2 (Ref Profile)
           (fn eq (Id (Ref Profile) s1 s2) (fn r (Record s1)
             (Ref transport (fn u (Record u)) s1 s2 eq r)))))))
        ($abs-proof-type (quote (Pi s1 (Ref Profile) (Pi s2 (Ref Profile)
           (Pi eq (Id (Ref Profile) s1 s2) (Pi r (Record s1)
             (Id Nat (App (Fst s2) (Snd s2))
               (Ref reading-of s2 (Ref transport (fn u (Record u)) s1 s2 eq r)))))))))
        ($abs-proof (quote (fn s1 (Ref Profile) (fn s2 (Ref Profile)
           (fn eq (Id (Ref Profile) s1 s2) (fn r (Record s1)
             (Ref proof-of s2 (Ref transport (fn u (Record u)) s1 s2 eq r))))))))
        ((Preserved $vo) (recheck-at $open-transport &open-type))
        ((Preserved $va) (recheck-at $abs-transport $abs-type))
        ((Preserved $vp) (recheck-at $abs-proof $abs-proof-type))
        ($n (quote (succ zero)))
        ($src (quote (Pair (Ref bump) (Ref plus $n zero))))
        ($dst (quote (Pair (Ref bump) $n)))
        ($rec (quote (entry $src (succ (succ zero)) (Refl (succ (succ zero)))))))
   (IndexChange
     (OpenNeutral (body-head (Contextual 0 $vo)))
     (AbstractNeutral (body-head (Contextual 0 $va)))
     (AbstractProofNeutral (body-head (Contextual 0 $vp)))
     (ConcreteTransport (consume-record $dst
        (quote (Ref transport (fn u (Record u)) $src $dst (Ref pair-path (Ref bump) $n) $rec))))))

; 3. Non-convertible index mismatches without a valid path are refused.
!(let $ot &open-type
   (RefusedCases
     (DirectWithoutPath (verdict (type:check
        (fn f (Pi k Nat Nat) (fn n Nat (fn r (Record (Pair f (Ref plus n zero))) r)))
        $ot)))
     (ReflOnNonConvertible (verdict (type:check
        (fn f (Pi k Nat Nat) (fn n Nat (Refl (Pair f (Ref plus n zero)))))
        (Pi f (Pi k Nat Nat) (Pi n Nat (Id (Ref Profile) (Pair f (Ref plus n zero)) (Pair f n)))))))
     (ShiftedCurve (verdict (type:check
        (fn s (Ref Profile) (fn r (Record s) r))
        (Pi s (Ref Profile) (Pi r (Record s)
          (Record (Pair (fn n Nat (App (Fst s) (succ n))) (Snd s))))))))
     (WrongReading (verdict (type:check
        (entry (Pair (Ref bump) zero) zero (Refl zero))
        (Record (Pair (Ref bump) zero)))))))

; 4. Quoting observes differences that conversion erases:
;    - eta-expanded vs plain Profile function,
;    - direct eta-cast vs J-on-Refl transport,
;    - staged CodeApp consumer (accepts eta-equivalent index at type level,
;      stays literally distinct from its normal value under Code Nat, and
;      normalizes back after Unquote).
!(let* (($prof-ty (quote (Pi s (Ref Profile) (Ref Profile))))
        ($id-src (quote (fn s (Ref Profile) s)))
        ($eta-src (quote (fn s (Ref Profile) (Pair (fn n Nat (App (Fst s) n)) (Snd s)))))
        ($et &eta-type) ($ed &eta-direct) ($ej &eta-via-j)
        ($staged (quote (CodeApp
           (quote (fn r (Record (Ref eta-profile (Pair (Ref bump) (succ zero))))
             (Ref reading-of (Ref eta-profile (Pair (Ref bump) (succ zero))) r)))
           (quote (entry (Pair (Ref bump) (succ zero)) (succ (succ zero)) (Refl (succ (succ zero)))))))))
   (Quoting
     (ProfileEta
       (verdict (type:equal $prof-ty $id-src $eta-src))
       (verdict (type:equal (Code $prof-ty) (quote $id-src) (quote $eta-src)))
       (verdict (type:equal $prof-ty (Unquote (quote $id-src)) (Unquote (quote $eta-src)))))
     (TransportVsDirect
       (verdict (type:equal $et $ed $ej))
       (verdict (type:equal (Code $et) (quote $ed) (quote $ej)))
       (verdict (type:equal $et (Unquote (quote $ed)) (Unquote (quote $ej)))))
     (StagedConsumer
       (verdict (type:equal (Code Nat) $staged (quote (succ (succ zero)))))
       (type:normal (Unquote $staged)))))

; 5. Replace the curve n + 1 by the constant 2. At 1, the reading
; and its proof survive, but the record indexed by the entire curve
; does not. At 0, the quoted call survives but its value changes.
!(import-as! &self mathematics math)
!(bind! &original (math:freeze))
!(bind! &at-one (quote (Pair (Ref bump) (succ zero))))
!(bind! &sample (let $s &at-one (quote (entry $s (succ (succ zero)) (Refl (succ (succ zero)))))))
!(bind! &read-original (math:reviewer &original))
(= (saved $t) (App &read-original (quote (type:normal $t))))
!(bind! &reading (let ($s $r) (&at-one &sample) (saved (quote (Ref reading-of $s $r)))))
!(bind! &evidence (let ($s $r) (&at-one &sample) (saved (quote (Ref proof-of $s $r)))))
!(bind! &row (saved &sample))
!(bind! &program (saved (quote (quote (Ref bump zero)))))
!(bind! &at-zero (saved (quote (Ref bump zero))))
!(remove-atom &self (quote (: bump (Definition (Pi n Nat Nat) (fn n (succ n))))))
(: bump (Definition (Pi n Nat Nat) (fn n (succ (succ zero)))))
!(bind! &replacement (math:freeze))
(= (survives $review)
  (case $review
    (((Judged $key $goal $new) (verdict $new))
     ($other $other))))
!(let ($read $proof $record $code $value)
      (math:carry-all &original &replacement (&reading &evidence &row &program &at-zero))
   (Revision
      (StrictReplay (math:recheck &replacement &reading))
      (AtOne (survives $read) (survives $proof))
      (IndexedRecord (survives $record))
      (AtZero (Quoted (survives $code)) (Value (survives $value)))))
