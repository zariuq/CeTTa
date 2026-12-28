; Prepared constructor evaluation across changing referenced definitions:
;   - Family: HTree : Inductive 1 (Pi A (Sort 0) (Pi d Nat (Sort 0)))
;     - leaf : depth 0 pure payload A
;     - tag  : depth 0 payload transformed by (Ref g) (disabled at index 2)
;     - wrap : depth d -> succ d unary recursive child (adds 1; no Ref)
;     - fan  : depth d -> succ d higher-order child (Pi k Nat (HTree A d)) using (Ref f)
;   - &before / &after keep HTree and &head identical while changing f and g.
;   - &subject   : top fan uses (Ref f) directly -> same next expr, value 3 -> 4.
;   - &sibling   : wrap/wrap/leaf avoids f and g -> same next expr, value 3 -> 3.
;   - &child-fan : wrap/fan/leaf reaches f only in the recursive child -> 3 -> 4.
;   - &child-tag : wrap/wrap/tag reaches g only at depth 0 grandchild  -> 3 -> 6.
;   - &incompatible changes f's type to Bool -> refused by native and prepare-layer.

!(import! &self interface)
!(import-as! &self mathematics math)

(= (make-sig $f-decl $g-decl)
   (module:install (quote (Source
     (Record (: HTree (Inductive 1 (Pi A (Sort 0) (Pi d Nat (Sort 0)))
       (Constructors
         (leaf (Pi A (Sort 0) (Pi val A (HTree A zero))))
         (tag  (Pi A (Sort 0) (Pi val A (HTree A zero))))
         (wrap (Pi A (Sort 0) (Pi d Nat (Pi child (HTree A d) (HTree A (succ d))))))
         (fan  (Pi A (Sort 0) (Pi d Nat (Pi probe Nat (Pi next (Pi k Nat (HTree A d)) (HTree A (succ d)))))))))))
     (Record $f-decl)
     (Record $g-decl)))))

!(bind! &before (make-sig
  (quote (: f (Definition (Pi n Nat Nat) (fn n (succ n)))))
  (quote (: g (Definition (Pi n Nat Nat) (fn n n))))))

!(bind! &after (make-sig
  (quote (: f (Definition (Pi n Nat Nat) (fn n (succ (succ n))))))
  (quote (: g (Definition (Pi n Nat Nat) (fn n (succ (succ (succ n)))))))))

!(bind! &incompatible (make-sig
  (quote (: f (Definition Bool True)))
  (quote (: g (Definition (Pi n Nat Nat) (fn n n))))))

!(bind! &head (quote (IndG HTree (Params Nat) (fn k (fn t Nat))
  (Cases
    (Case leaf (fn v v))
    (Case tag  (fn v (Ref g v)))
    (Case wrap (fn k (fn ch (fn ih (succ ih)))))
    (Case fan  (fn k (fn pr (fn nx (fn ih (Ref f (App ih pr))))))))
  (Indices (succ (succ zero))))))

!(bind! &subject   (quote (fan Nat (succ zero) (succ zero) (fn k Nat (wrap Nat zero (leaf Nat k))))))
!(bind! &sibling   (quote (wrap Nat (succ zero) (wrap Nat zero (leaf Nat (succ zero))))))
!(bind! &child-fan (quote (wrap Nat (succ zero) (fan Nat zero (succ zero) (fn k Nat (leaf Nat k))))))
!(bind! &child-tag (quote (wrap Nat (succ zero) (wrap Nat zero (tag Nat (succ zero))))))

(= (apply-head $h $s)
   (let ($op $fam $params $motive $cases $idx) $h
     (quote ($op $fam $params $motive $cases $idx $s))))

(= (norm-in $rev $term)
   (let (Judged $_k $_g $r) (App $rev (quote (type:normal $term)))
     (case $r
       (((Normal Nat $v) $v)
        ((Rejected $why $_q) (Rejected $why))
        ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other))))))

(= (compare-subject $rb $ra $pb $pa $label $s)
   (let* (($full (apply-head &head $s))
          ((Step $_kb $_ib $_Tb $outb) (App $pb $s))
          ((Step $_ka $_ia $_Ta $outa) (App $pa $s)))
     (Case $label
       (SameNext (== $outb $outa))
       (BeforeNative (norm-in $rb $full))
       (BeforePrepared (norm-in $rb $outb))
       (AfterNative (norm-in $ra $full))
       (AfterPrepared (norm-in $ra $outa)))))

; --- SUMMARY ---
!(let* (($rb (math:reviewer &before))
        ($ra (math:reviewer &after))
        ($ri (math:reviewer &incompatible))
        ((Prepared (Dispatch $sb $hb $tb $ab) $pb) (interface:prepare-layer &before &head 0))
        ((Prepared (Dispatch $sa $ha $ta $aa) $pa) (interface:prepare-layer &after &head 0))
        ((Step $_ks $_is $_Ts $subj-out) (App $pb &subject)))
   (ChangingFold
     (PreparedPlans
       (DiffSigs (not (== $sb $sa)))
       (SameHead (== $hb $ha))
       (SameType (== $tb $ta))
       (SameArms (== $ab $aa))
       (IncompatiblePrepare (car-atom (interface:prepare-layer &incompatible &head 0)))
       (IncompatibleNative (norm-in $ri (apply-head &head &subject))))
     (SubjectChecks
       (compare-subject $rb $ra $pb $pa subject &subject)
       (compare-subject $rb $ra $pb $pa sibling &sibling)
       (compare-subject $rb $ra $pb $pa child-fan &child-fan)
       (compare-subject $rb $ra $pb $pa child-tag &child-tag))
     (SubjectNext $subj-out)))
