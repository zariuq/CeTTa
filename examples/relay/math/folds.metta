; GSLT/algebra-driven list, bag, and finite-set folds in Relay.
; Run: ./cetta --quiet --lang relay --relay-text laws langdef/relay/math/Algebra.module --relay-text folds langdef/relay/math/Folds.module examples/relay/math/folds.metta
;
; Algebraic obligation ladder on closed data:
;   List   (StdMonoid, Algebra.module)             : Assoc, LeftUnit, RightUnit
;   Bag    (StdCommutativeMonoid, Algebra.module)  : + Comm (order-insensitive)
;   FinSet (StdBoundedSemilattice, Folds.module)   : + Idem (duplicate-insensitive)
;   Idem   (StdIdempotentMonoid, Folds.module)     : + Idem without Comm (independence)
;
; Public folds accept a concrete Carrier, finite domain, and closed batch of
; sequences, certifying the receiver-selected GSLT theory once via
; algebra:check-finite-model before folding over the freshly frozen Table.
; Caller-supplied CheckedFiniteModel or Table tags are never trusted.
!(import! &self algebra)
!(import! &self rewrite)
!(import! &self relay (fold map reverse))
!(import! &self lists (List nil append assoc append-nil))

!(bind! &alg     (algebra:parse-module "Algebra" (document:text &laws)))
!(bind! &fmod    (algebra:parse-module "Folds"   (document:text &folds)))
!(bind! &ListLaw (algebra:theory &alg  "StdMonoid"))
!(bind! &BagLaw  (algebra:theory &alg  "StdCommutativeMonoid"))
!(bind! &IdemLaw (algebra:theory &fmod "StdIdempotentMonoid"))
!(bind! &SetLaw  (algebra:theory &fmod "StdBoundedSemilattice"))

; Internal table-backed fold over a freshly checked frozen Table using lib/relay.metta's fold.
(= (expr-of-head? $x $len $head)
   (if (== (get-metatype $x) Expression)
     (if (== (size-atom $x) $len) (== (car-atom $x) $head) False)
     False))

(= (table-step (FoldOk $table $op $acc) $x)
   (let $next (algebra:apply $table $op (algebra:mk2 $acc $x))
     (if (algebra:eval-error? $next) (FoldError $next)
       (FoldOk $table $op $next))))
(= (table-step (FoldError $err) $x) (FoldError $err))

(= (fold-table $table $unit $op $xs)
   (if (not (expr-of-head? $table 4 Table)) (FoldError ExpectedTable)
     (case (scope:generalize (quote ($table $xs)))
       (((Contextual 0 $closed)
         (if (not (== (get-metatype $xs) Expression)) (FoldError ExpectedSequence)
           (let $z (algebra:apply $table $unit ())
             (if (algebra:eval-error? $z) (FoldError $z)
               (case (fold table-step (FoldOk $table $op $z) $xs)
                 (((FoldOk $t $o $res) (Folded $res))
                  ((FoldError $err) (FoldError $err))))))))
        ($other (FoldError ExpectedClosedData))))))

; Public receiver-selected-law batch fold: validates closed batch & Carrier shape,
; checks $want once via algebra:check-finite-model, and folds every sequence on the
; freshly built frozen Table.
(= (fold-checked $want $unit $op $carrier $domain $seqs)
   (case (scope:generalize (quote $seqs))
     (((Contextual 0 $closed)
       (if (not (== (get-metatype $seqs) Expression)) (FoldRefused ExpectedSequenceBatch)
         (if (not (expr-of-head? $carrier 4 Carrier)) (FoldRefused ExpectedCarrier)
           (case (algebra:check-finite-model $want $carrier $domain)
             (((CheckedFiniteModel $T $table $stats)
               (FoldBatch $stats (map-atom $seqs $xs (fold-table $table $unit $op $xs))))
              ($err (FoldRefused $err)))))))
      ($other (FoldRefused ExpectedClosedData)))))

(= (fold-list $carrier $domain $seqs) (fold-checked &ListLaw "One"  "Mult" $carrier $domain $seqs))
(= (fold-bag  $carrier $domain $seqs) (fold-checked &BagLaw  "Zero" "Plus" $carrier $domain $seqs))
(= (fold-set  $carrier $domain $seqs) (fold-checked &SetLaw  "Zero" "Plus" $carrier $domain $seqs))
(= (fold-idem $carrier $domain $seqs) (fold-checked &IdemLaw "Zero" "Plus" $carrier $domain $seqs))

; 1a. Dependent-kernel certification of inductive List A (nil/append in lib/relay_lists)
;     as a StdMonoid. Separate from executable Relay tuple union-atom below.
!(bind! &lists-kernel
   (algebra:check-laws &ListLaw (Carrier "Lists" &self (quote (("One" nil) ("Mult" append))))
     (quote ((A (Sort 0)))) (quote (List A))
     (quote (("Assoc" (Ref assoc))
             ("LeftUnit" (fn A (fn xs (Refl xs))))
             ("RightUnit" (Ref append-nil))))))

; 1b. Executable unbounded tuple concatenation (uncertified by &lists-kernel;
;     refuted against Comm and Idem below).
(= (concat-seq $a $b) (union-atom $a $b))
(= (singleton $x) (cons-atom $x ()))
!(bind! &tuple-carrier (Carrier "TupleConcat" &self (quote (("Zero" ()) ("Plus" concat-seq)))))

; 2. Four finite models over generators {a, b} covering all 4 corners of (Comm, Idem),
;    plus a commutative, idempotent, unital, non-associative control (RPS).
(= (wcat W0 $y) $y)
(= (wcat (W1 $x) W0) (W1 $x))
(= (wcat (W1 $x) (W1 $y)) (W2 $x $y))
(= (wcat (W1 $x) (W2 $y $z)) Over) (= (wcat (W1 $x) Over) Over)
(= (wcat (W2 $x $y) W0) (W2 $x $y))
(= (wcat (W2 $x $y) (W1 $z)) Over) (= (wcat (W2 $x $y) (W2 $z $w)) Over) (= (wcat (W2 $x $y) Over) Over)
(= (wcat Over W0) Over) (= (wcat Over (W1 $z)) Over) (= (wcat Over (W2 $z $w)) Over) (= (wcat Over Over) Over)
!(bind! &dom-word (quote (W0 (W1 a) (W1 b) (W2 a a) (W2 a b) (W2 b a) (W2 b b) Over)))
!(bind! &c-word-m (Carrier "WordCap2" &self (quote (("One"  W0) ("Mult" wcat)))))
!(bind! &c-word-a (Carrier "WordCap2" &self (quote (("Zero" W0) ("Plus" wcat)))))

(= (lw none $y) $y)
(= (lw a none) a) (= (lw a a) a) (= (lw a b) b)
(= (lw b none) b) (= (lw b a) a) (= (lw b b) b)
!(bind! &dom-lw (quote (none a b)))
!(bind! &c-lw-a (Carrier "LastWrite" &self (quote (("Zero" none) ("Plus" lw)))))

(= (cap2 $x $y) (let $s (+ $x $y) (if (> $s 2) 2 $s)))
(= (bag-add (Bag $a $b) (Bag $c $d)) (Bag (cap2 $a $c) (cap2 $b $d)))
!(bind! &dom-bag (quote ((Bag 0 0) (Bag 0 1) (Bag 0 2) (Bag 1 0) (Bag 1 1) (Bag 1 2) (Bag 2 0) (Bag 2 1) (Bag 2 2))))
!(bind! &c-bag (Carrier "BagCap2" &self (quote (("Zero" (Bag 0 0)) ("Plus" bag-add)))))

(= (bor 0 0) 0) (= (bor 0 1) 1) (= (bor 1 0) 1) (= (bor 1 1) 1)
(= (set-union (Set $a $b) (Set $c $d)) (Set (bor $a $c) (bor $b $d)))
!(bind! &dom-set (quote ((Set 0 0) (Set 0 1) (Set 1 0) (Set 1 1))))
!(bind! &c-set (Carrier "Set2" &self (quote (("Zero" (Set 0 0)) ("Plus" set-union)))))

(= (rps 0 $y) $y)
(= (rps r 0) r) (= (rps p 0) p) (= (rps s 0) s)
(= (rps r r) r) (= (rps p p) p) (= (rps s s) s)
(= (rps r p) p) (= (rps p r) p) (= (rps p s) s) (= (rps s p) s) (= (rps s r) r) (= (rps r s) r)
!(bind! &dom-rps (quote (0 r p s)))
!(bind! &c-rps (Carrier "RPS" &self (quote (("One" 0) ("Mult" rps)))))

; 3. Generic fold-invariance proofs and forgetful theory maps across the ladder.
;    Note: AC + Idem in &SetLaw hits OutOfFuel in non-AC KB; its partial rules
;    still prove 2-var dedup+perm (re-checked by algebra:check-proof), while 3-var
;    permutation transports from saturated &BagLaw via &m-bs.
!(bind! &sL (rewrite:complete &ListLaw 80))
!(bind! &sB (rewrite:complete &BagLaw  120))
!(bind! &sS (rewrite:complete &SetLaw  40))

!(bind! &pf-list (rewrite:prove-with &sL list-reassoc (quote (a b c))
   (quote (Mult (Mult (Mult One a) b) (Mult c One))) (quote (Mult a (Mult b c))) 40))
!(bind! &pf-bag  (rewrite:prove-with &sB bag-perm (quote (a b c))
   (quote (Plus (Plus a b) c)) (quote (Plus (Plus c a) b)) 40))
!(bind! &pf-set  (rewrite:prove-with &sS set-dedup-perm (quote (a b))
   (quote (Plus (Plus b a) a)) (quote (Plus a b)) 40))

!(bind! &m-lb (rewrite:check-map &ListLaw &BagLaw "list->bag" (quote (("Elem" "Elem")))
   (quote ((OpImage "One" () (App "Zero" ()))
           (OpImage "Mult" ("x" "y") (App "Plus" ((Var "x") (Var "y")))))) 120))
!(bind! &m-bs (algebra:check-map &BagLaw &SetLaw
   (algebra:rename-map "bag->set" (quote (("Elem" "Elem")))
     (quote (("Zero" "Zero" ()) ("Plus" "Plus" ("x" "y"))))
     (quote (
       (Obligation "Assoc"     (Axiom "Assoc"     (("x" (Var "x")) ("y" (Var "y")) ("z" (Var "z")))))
       (Obligation "LeftUnit"  (Axiom "LeftUnit"  (("x" (Var "x")))))
       (Obligation "RightUnit" (Axiom "RightUnit" (("x" (Var "x")))))
       (Obligation "Comm"      (Axiom "Comm"      (("x" (Var "x")) ("y" (Var "y"))))))))))
!(bind! &m-ls (algebra:compose-maps "list->set" &m-lb &m-bs))

(= (as-word a) (W1 a)) (= (as-word b) (W1 b))
(= (as-bag  a) (Bag 1 0)) (= (as-bag  b) (Bag 0 1))
(= (as-set  a) (Set 1 0)) (= (as-set  b) (Set 0 1))

; === DEMO ===
!(let* (((CheckedLaws $lt $ln $lty $lts $lfs $lps $lk) &lists-kernel)
        ((RewriteProved $tl $sl) &pf-list)
        ((RewriteProved $tb $sb) &pf-bag)
        ((RewriteProved $ts $ss) &pf-set)
        ((CheckedProof $pt1 $pc1 $pl1 $pr1 $pp1 $nL)
           (algebra:check-proof &ListLaw (algebra:theorem-ctx $tl) (algebra:theorem-lhs $tl) (algebra:theorem-rhs $tl) (algebra:theorem-proof $tl)))
        ((CheckedProof $pt2 $pc2 $pl2 $pr2 $pp2 $nB)
           (algebra:check-proof &BagLaw  (algebra:theorem-ctx $tb) (algebra:theorem-lhs $tb) (algebra:theorem-rhs $tb) (algebra:theorem-proof $tb)))
        ((CheckedProof $pt3 $pc3 $pl3 $pr3 $pp3 $nS)
           (algebra:check-proof &SetLaw  (algebra:theorem-ctx $ts) (algebra:theorem-lhs $ts) (algebra:theorem-rhs $ts) (algebra:theorem-proof $ts)))
        ((TransportedTheorem $dn1 $dm1 $dt1 $dc1 $dl1 $dr1 $dp1 $tc1) (algebra:transport &m-ls $tl))
        ((TransportedTheorem $dn2 $dm2 $dt2 $dc2 $dl2 $dr2 $dp2 $tc2) (algebra:transport &m-bs $tb))
        ($ab  (quote (a b)))
        ($ba  (reverse $ab))
        ($aab (quote (a a b)))
        ($aba (quote (a b a)))
        ($baa (quote (b a a)))
        ((Refuted $ut1 $uc1 $ulaw1 $uenv1 $ul1 $ur1)
           (algebra:refute-model &BagLaw  &tuple-carrier (quote (() (a) (b)))))
        ((Refuted $ut2 $uc2 $ulaw2 $uenv2 $ul2 $ur2)
           (algebra:refute-model &IdemLaw &tuple-carrier (quote (() (a) (b)))))
        ($w-batch (map-atom (quote ((a b) (b a) (a) (a a))) $s (map as-word $s)))
        ($b-batch (map-atom (quote ((a b) (b a) (a a b) (b a a))) $s (map as-bag $s)))
        ($s-batch (map-atom (quote ((a b) (b a) (a a b) (b a a))) $s (map as-set $s)))
        ((FoldBatch $st-w  $res-w)  (fold-list &c-word-m &dom-word $w-batch))
        ((FoldBatch $st-lw $res-lw) (fold-idem &c-lw-a   &dom-lw   (quote ((a b) (b a) (a a b) (a b a)))))
        ((FoldBatch $st-b  $res-b)  (fold-bag  &c-bag    &dom-bag  $b-batch))
        ((FoldBatch $st-s  $res-s)  (fold-set  &c-set    &dom-set  $s-batch))
        ((FoldBatch $st-sb $res-sb) (fold-bag  &c-set    &dom-set  $s-batch))
        ((FoldRefused (ModelRefuted $wt $wc $wlaw $wenv $wl $wr))
           (fold-bag &c-word-a &dom-word (quote (((W1 a) (W1 b)) ((W1 b) (W1 a))))))
        ((FoldRefused (ModelRefuted $lt2 $lc2 $llaw $lenv $ll $lr))
           (fold-bag &c-lw-a &dom-lw (quote ((a b) (b a)))))
        ((FoldRefused (ModelRefuted $bt $bc $blaw $benv $bl $br))
           (fold-set &c-bag &dom-bag (quote (((Bag 1 0) (Bag 0 1))))))
        ((FoldRefused (ModelRefuted $rt $rc $rlaw $renv $rl $rr))
           (fold-list &c-rps &dom-rps (quote ((r p s))))))
   (Folds
     (ListKernel $lk)
     (TupleConcat (fold concat-seq () (map singleton $ab))
                  (fold concat-seq () (map singleton $ba))
                  $ulaw1 $ulaw2)
     (Proofs (RewriteStatus (rewrite:system-status &sL) (rewrite:system-status &sB) (rewrite:system-status &sS))
             $nL $nB $nS $tc1 $tc2 (algebra:map-stats &m-ls))
     (WordList  $st-w  $res-w)
     (IdemOnly  $st-lw $res-lw)
     (Bag       $st-b  $res-b)
     (FinSet    $st-s  $res-s)
     (SetAsBag  $st-sb $res-sb)
     (Controls
       (WordNotBag $wlaw $wl $wr)
       (LWNotBag   $llaw $ll $lr)
       (BagNotSet  $blaw $bl $br)
       (RPSNotList $rlaw $rl $rr))))
