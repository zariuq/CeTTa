; Dependent questionnaire over a user-declared depth-indexed inductive family QTree:
;   QTree : Inductive 0 (Pi d Nat (Sort 0))
;     leaf   : Pi expected Nat (QTree zero)
;     step   : Pi d Nat (Pi req Nat (Pi next (QTree d) (QTree (succ d))))           [plain branch]
;     branch : Pi d Nat (Pi children (Pi choice Nat (QTree d)) (QTree (succ d)))   [Nat->child branch]
;   AskType : Pi d Nat (Pi q (QTree d) (Sort 0))   [canonical IndG QTree, motive landing in Sort 0]
;     leaf exp      -> Sigma out Nat (Id Nat out exp)
;     step d req nx -> Pi w (Sigma m Nat (Id Nat m req)) ih
;     branch d ch   -> Pi choice Nat (App ih choice)
;   answer  : Pi d Nat (Pi q (QTree d) (App (App (Ref AskType) d) q))
; Accessible bindings for integration: &m, &rev, &head, &type-head, &t-leaf, &t-step,
; &t-branch, &t-nested, &t-depth1, &ty-step, &ty-branch, &dir-step, &bad-dir-wit,
; &args-leaf, &args-step, &args-step-conv, &args-br0, &args-br2, &args-nest,
; &bad-extra, &bad-wrong-idx, &bad-wrong-wit-step, &bad-wrong-wit-br, &bad-swap.

!(import-as! &self mathematics math)

(: add (Definition (Pi a Nat (Pi b Nat Nat))
  (fn a (fn b (IndG Nat (Params) (fn k Nat)
    (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih)))))
    (Indices) a)))))

(: QTree (Inductive 0 (Pi d Nat (Sort 0))
  (Constructors
    (leaf   (Pi expected Nat (QTree zero)))
    (step   (Pi d Nat (Pi req Nat (Pi next (QTree d) (QTree (succ d))))))
    (branch (Pi d Nat (Pi children (Pi choice Nat (QTree d)) (QTree (succ d))))))))

(: AskType (Definition (Pi d Nat (Pi q (QTree d) (Sort 0)))
  (fn d Nat (fn q (QTree d)
    (IndG QTree (Params) (fn k (fn t (Sort 0)))
      (Cases
        (Case leaf   (fn exp (Sigma out Nat (Id Nat out exp))))
        (Case step   (fn k (fn req (fn nx (fn ih (Pi w (Sigma m Nat (Id Nat m req)) ih))))))
        (Case branch (fn k (fn ch (fn ih (Pi choice Nat (App ih choice)))))))
      (Indices d) q)))))

(: answer (Definition (Pi d Nat (Pi q (QTree d) (App (App (Ref AskType) d) q)))
  (fn d Nat (fn q (QTree d)
    (IndG QTree (Params) (fn k (fn t (App (App (Ref AskType) k) t)))
      (Cases
        (Case leaf   (fn exp (Pair exp (Refl exp))))
        (Case step   (fn k (fn req (fn nx (fn ih (fn w (Sigma m Nat (Id Nat m req)) ih))))))
        (Case branch (fn k (fn ch (fn ih (fn choice Nat (App ih choice)))))))
      (Indices d) q)))))

!(bind! &m   (math:freeze))
!(bind! &rev (math:reviewer &m))
!(bind! &head      (quote (Ref answer)))
!(bind! &type-head (quote (Ref AskType)))

; Subjects: depth 0 leaf, three depth-2 trees demanding different evidence, and depth-1 wrong-index tree.
!(bind! &t-leaf   (quote (leaf (succ zero))))
!(bind! &t-step   (quote (step (succ zero) (succ (succ zero)) (branch zero (fn c Nat (leaf (succ c)))))))
!(bind! &t-branch (quote (branch (succ zero) (fn c Nat (step zero (succ c) (leaf (succ (succ c))))))))
!(bind! &t-nested (quote (branch (succ zero) (fn a Nat (branch zero (fn b Nat (leaf (App (App (Ref add) a) b))))))))
!(bind! &t-depth1 (quote (step zero (succ zero) (leaf (succ zero)))))

; Witnesses, expected types & bare direct methods:
!(bind! &w1      (quote (Pair (succ zero) (Refl (succ zero)))))
!(bind! &w2      (quote (Pair (succ (succ zero)) (Refl (succ (succ zero))))))
!(bind! &w2-conv (quote (Pair (succ (succ zero)) (Refl (Fst (Pair (succ (succ zero)) zero))))))
!(bind! &w3      (quote (Pair (succ (succ (succ zero))) (Refl (succ (succ (succ zero)))))))
!(bind! &ty-step   (let $t &t-step   (quote (App (App (Ref AskType) (succ (succ zero))) $t))))
!(bind! &ty-branch (let $t &t-branch (quote (App (App (Ref AskType) (succ (succ zero))) $t))))
!(bind! &dir-step    (quote (fn w (fn c (Pair (succ c) (Refl (succ c)))))))
!(bind! &bad-dir-wit (quote (fn w (fn c (Pair zero (Refl zero))))))

; Positive argument lists for (Ref answer):
!(bind! &args-leaf      (let $t &t-leaf (quote (zero $t))))
!(bind! &args-step      (let* (($t &t-step) ($w &w2)) (quote ((succ (succ zero)) $t $w (succ zero)))))
!(bind! &args-step-conv (let* (($t &t-step) ($w &w2-conv)) (quote ((succ (succ zero)) $t $w (succ zero)))))
!(bind! &args-br0       (let* (($t &t-branch) ($w &w1)) (quote ((succ (succ zero)) $t zero $w))))
!(bind! &args-br2       (let* (($t &t-branch) ($w &w3)) (quote ((succ (succ zero)) $t (succ (succ zero)) $w))))
!(bind! &args-nest      (let $t &t-nested (quote ((succ (succ zero)) $t (succ zero) (succ (succ zero))))))

; Negative argument lists (extra arg, wrong index, wrong witnesses, swapped evidence order):
!(bind! &bad-extra          (let* (($t &t-step) ($w &w2)) (quote ((succ (succ zero)) $t $w (succ zero) zero))))
!(bind! &bad-wrong-idx      (let $t &t-depth1 (quote ((succ (succ zero)) $t))))
!(bind! &bad-wrong-wit-step (let* (($t &t-step) ($w &w1)) (quote ((succ (succ zero)) $t $w (succ zero)))))
!(bind! &bad-wrong-wit-br   (let* (($t &t-branch) ($w &w1)) (quote ((succ (succ zero)) $t (succ (succ zero)) $w))))
!(bind! &bad-swap           (let* (($t &t-step) ($w &w2)) (quote ((succ (succ zero)) $t zero $w))))

(= (apply-args $h $args) (foldl-atom $args $h $acc $x (quote (App $acc $x))))

(= (verdict $res)
   (case $res
     (((Checked $_t) Checked)
      ((Rejected $why $_q) (Rejected $why))
      ((Residual $why $_q) (Residual $why))
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))

(= (check-in $rev $term $ty)
   (let (Judged $_k $_q $res) (App $rev (quote (type:check $term $ty))) (verdict $res)))

(= (spine-obs $rev $h $args)
   (let (Judged $_k $_q (Spine $path $_out $stop)) (App $rev (quote (type:spine $h $args)))
     (Shape (map-atom $path $s (car-atom $s))
            (case $stop (((Rejected $why $_d) (Rejected $why)) ($other $other))))))

(= (eval-q $rev $h $args)
   (let* (($term (apply-args $h $args))
          ((Judged $k1 $_q1 (Spine $path $_out Done)) (App $rev (quote (type:spine $h $args))))
          ((Judged $k2 $_q2 (Normal (Sigma Nat (Id Nat (idx 0) $rhs)) (Pair $val (Refl $ev))))
           (App $rev (quote (type:normal $term)))))
     (QObs (Steps (map-atom $path $s (car-atom $s))) (Normal $val)
           (Consistent (and (== $k1 $k2) (and (== $val $rhs) (== $val $ev)))))))

; --- SUMMARY ---
!(BranchQuestions
   (Accepted
     (Leaf     (eval-q &rev &head &args-leaf))
     (Step     (eval-q &rev &head &args-step))
     (StepConv (eval-q &rev &head &args-step-conv))
     (Branch0  (eval-q &rev &head &args-br0))
     (Branch2  (eval-q &rev &head &args-br2))
     (Nested   (eval-q &rev &head &args-nest)))
   (DirectChecks
     (DirStepOk       (check-in &rev &dir-step &ty-step))
     (DirStepOnBranch (check-in &rev &dir-step &ty-branch))
     (DirBadWitness   (check-in &rev &bad-dir-wit &ty-step)))
   (NegativeSpines
     (ExtraArg     (spine-obs &rev &head &bad-extra))
     (WrongIndex   (spine-obs &rev &head &bad-wrong-idx))
     (WrongWitStep (spine-obs &rev &head &bad-wrong-wit-step))
     (WrongWitBr   (spine-obs &rev &head &bad-wrong-wit-br))
     (SwappedOrder (spine-obs &rev &head &bad-swap))))
