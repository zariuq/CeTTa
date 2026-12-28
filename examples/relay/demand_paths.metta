; Path-sensitive algebraic analysis of bound reply uses for RequestReplay via syntax:fold.
; Run: ./cetta --quiet --lang relay examples/relay/demand_paths.metta
;
; Fragment covered: Return, Fail, Choose, AskFor, Pair, Succ, Zero (with empty resets).
; Constructors of the wider RequestReplay dialect (Use, Force, Inside, Guard, BindFrame,
; etc.) are explicitly flagged as (Unsupported <op>); no claims are made about them.
;
; Semantic assumptions about available replies (with respect to Relay.module):
;   1. Total replies on reached queries: every reached (AskFor q (fn x k)) receives an
;      available reply via Reply rather than suspending in Wait (Stop) on a missing key
;      (or any Wait is resumed monotonically without invalidating prior Reads), so q is
;      demanded and k is entered.
;   2. Unconditional Choose and syntactic binder tracking: Choose follows Fork
;      unconditionally (no Guard pruning in this fragment); each AskFor binder is tracked
;      syntactically without aliasing identical queries under a consistent World table,
;      and an unused binder still operationally performs its AskFor read.
;
; Keep a fixed number of counters per free variable per proof node.
; Association-list lookups still scan the variables in scope.
;   - Path multiplicity in {Zero, One, Many} separately for returning (Ok) and failing
;     (Fail) paths. Dead branches (Zero) are identities for Choose join.
;   - On Ok paths, each variable tracks the minimum and maximum of request uses (Req, inside
;     AskFor questions), return uses (Ret, inside Return values), and total uses (Tot).
;   - On Fail paths, each variable tracks exact [min, max] for request uses (FailReq),
;     separating reaching a request before Fail from observing a returned value.
;   - Known summary loss (contrasted against explicit path enumeration below):
;     per-variable intervals lose cross-binder correlation (exclusive vs paired use)
;     and non-convex interval gaps ({0,2} vs {0,1,2}).
;   - Complexity caveats: Binders lists syntactic AskFor occurrences in preorder (so an
;     AskFor below a shared Choose DAG expands with unfolded occurrences), and syntax:prove
;     still pays linear frontend cost in the unfolded input AST before DAG compression.
!(import! &self syntax)

(= (imin $a $b) (if (< $a $b) $a $b))
(= (imax $a $b) (if (> $a $b) $a $b))

(= (mult-add Zero $m) $m)
(= (mult-add One Zero) One)
(= (mult-add One One) Many)
(= (mult-add One Many) Many)
(= (mult-add Many $m) Many)

(= (kv-lookup $key $pairs)
   (foldl-atom $pairs None $found $pair
     (if (== $found None)
       (let ($k $v) $pair (if (== $k $key) (Found $v) None))
       $found)))

(= (kv-drop $key $pairs)
   (filter-atom $pairs $pair (not (== (car-atom $pair) $key))))

(= (kv-keys $p1 $p2)
   (unique-atom (union-atom (map-atom $p1 $a (car-atom $a))
                            (map-atom $p2 $b (car-atom $b)))))

; Datum multiset addition: pointwise sum of variable occurrences.
(= (datum-get $k $du)
   (case (kv-lookup $k $du) (((Found $n) $n) (None 0))))

(= (datum-add $d1 $d2)
   (map-atom (kv-keys $d1 $d2) $k
     ($k (+ (datum-get $k $d1) (datum-get $k $d2)))))

; Returning-path variable summary: (Use (Req rlo rhi) (Ret vlo vhi) (Tot tlo thi)).
(= (use-zero) (Use (Req 0 0) (Ret 0 0) (Tot 0 0)))

(= (ok-get $k $env)
   (case (kv-lookup $k $env) (((Found $u) $u) (None (use-zero)))))

(= (use-join (Use (Req $r1 $R1) (Ret $v1 $V1) (Tot $t1 $T1))
             (Use (Req $r2 $R2) (Ret $v2 $V2) (Tot $t2 $T2)))
   (Use (Req (imin $r1 $r2) (imax $R1 $R2))
        (Ret (imin $v1 $v2) (imax $V1 $V2))
        (Tot (imin $t1 $t2) (imax $T1 $T2))))

(= (use-shift-req $c (Use (Req $r $R) (Ret $v $V) (Tot $t $T)))
   (Use (Req (+ $r $c) (+ $R $c))
        (Ret $v $V)
        (Tot (+ $t $c) (+ $T $c))))

(= (ok-env-join $m1 $e1 $m2 $e2)
   (if (== $m1 Zero) (if (== $m2 Zero) () $e2)
     (if (== $m2 Zero) $e1
       (map-atom (kv-keys $e1 $e2) $k
         ($k (use-join (ok-get $k $e1) (ok-get $k $e2)))))))

(= (ok-env-shift $m $qdu $env)
   (if (== $m Zero) ()
     (map-atom (kv-keys $qdu $env) $k
       ($k (use-shift-req (datum-get $k $qdu) (ok-get $k $env))))))

; Failing-path variable summary: (FailReq flo fhi).
(= (fail-get $k $env)
   (case (kv-lookup $k $env) (((Found $iv) $iv) (None (FailReq 0 0)))))

(= (fail-join (FailReq $a $A) (FailReq $b $B))
   (FailReq (imin $a $b) (imax $A $B)))

(= (fail-shift $c (FailReq $a $A))
   (FailReq (+ $a $c) (+ $A $c)))

(= (fail-env-join $m1 $e1 $m2 $e2)
   (if (== $m1 Zero) (if (== $m2 Zero) () $e2)
     (if (== $m2 Zero) $e1
       (map-atom (kv-keys $e1 $e2) $k
         ($k (fail-join (fail-get $k $e1) (fail-get $k $e2)))))))

(= (fail-env-shift $m $qdu $env)
   (if (== $m Zero) ()
     (map-atom (kv-keys $qdu $env) $k
       ($k (fail-shift (datum-get $k $qdu) (fail-get $k $env))))))

(= (first-unsupported $kids)
   (foldl-atom $kids None $hit $k
     (if (== $hit None)
       (case $k (((Unsupported $op) (Found (Unsupported $op))) ($other None)))
       $hit)))

(= (in-fragment? $op)
   (foldl-atom (quote ("Zero" "Succ" "Pair" "Return" "Fail" "Choose" "AskFor"))
     False $ok $x (or $ok (== $op $x))))

; 1. Fold without enumerating the paths through Choose.
(= (demand-step (Variable $sort $stage $x) ())
   (if (== $sort "Datum") (DatumUse (($x 1))) (Unsupported (VarSort $sort))))

(= (demand-step (Constructor $op $sort $ports $fresh) $kids)
   (if (not (in-fragment? $op)) (Unsupported $op)
     (case (first-unsupported $kids)
       (((Found $u) $u)
        (None
         (case $op
           (("Zero" (DatumUse ()))
            ("Succ" (car-atom $kids))
            ("Pair"
             (let ((DatumUse $d1) (DatumUse $d2)) $kids
               (DatumUse (datum-add $d1 $d2))))
            ("Return"
             (let ((DatumUse $du)) $kids
               (Prog One Zero
                 (map-atom $du ($k $c) ($k (Use (Req 0 0) (Ret $c $c) (Tot $c $c))))
                 () ())))
            ("Fail" (Prog Zero One () () ()))
            ("Choose"
             (let ((Prog $ok1 $fl1 $oe1 $fe1 $b1) (Prog $ok2 $fl2 $oe2 $fe2 $b2)) $kids
               (Prog (mult-add $ok1 $ok2) (mult-add $fl1 $fl2)
                     (ok-env-join $ok1 $oe1 $ok2 $oe2)
                     (fail-env-join $fl1 $fe1 $fl2 $fe2)
                     (union-atom $b1 $b2))))
            ("AskFor"
             (let* ((((DatumUse $qdu) (Prog $ok $fl $oe $fe $bs)) $kids)
                    ($x (car-atom $fresh))
                    ($x-ok (if (== $ok Zero) NoPaths (ok-get $x $oe)))
                    ($x-fl (if (== $fl Zero) NoPaths (fail-get $x $fe)))
                    ($here (Bind (Ok $ok $x-ok) (Fail $fl $x-fl)))
                    ($oe-out (ok-env-shift $ok $qdu (kv-drop $x $oe)))
                    ($fe-out (fail-env-shift $fl $qdu (kv-drop $x $fe))))
               (Prog $ok $fl $oe-out $fe-out (cons-atom $here $bs)))))))))))

(= (analyze-demand $term $budget)
   (case (syntax:fold RequestReplay () "Program" $term demand-step $budget)
     (((Folded (Prog $ok $fl $oe $fe $bs))
       (if (and (== $oe ()) (== $fe ()))
         (DemandSummary (OkPaths $ok) (FailPaths $fl) (Binders $bs))
         (InternalResidual $oe $fe)))
      ((Folded (Unsupported $op)) (Unsupported $op))
      ($other $other))))

; 2. Simple path-enumerating fold (exponential in Choose depth; used as concrete baseline
;    to show exact agreement on marginals and what summarizing loses).
(= (path-shift $qdu $x $path)
   (case $path
     (((OkPath $req $ret)
       (OkPath (datum-add $qdu (kv-drop $x $req)) (kv-drop $x $ret)))
      ((FailPath $req)
       (FailPath (datum-add $qdu (kv-drop $x $req)))))))

(= (path-var-use $x $path)
   (case $path
     (((OkPath $req $ret) (OkU (datum-get $x $req) (datum-get $x $ret)))
      ((FailPath $req)    (FailU (datum-get $x $req))))))

(= (enum-step (Variable $sort $stage $x) ())
   (if (== $sort "Datum") (DatumUse (($x 1))) (Unsupported (VarSort $sort))))

(= (enum-step (Constructor $op $sort $ports $fresh) $kids)
   (if (not (in-fragment? $op)) (Unsupported $op)
     (case (first-unsupported $kids)
       (((Found $u) $u)
        (None
         (case $op
           (("Zero" (DatumUse ()))
            ("Succ" (car-atom $kids))
            ("Pair" (let ((DatumUse $d1) (DatumUse $d2)) $kids (DatumUse (datum-add $d1 $d2))))
            ("Return" (let ((DatumUse $du)) $kids (EnumProg ((OkPath () $du)) ())))
            ("Fail"   (EnumProg ((FailPath ())) ()))
            ("Choose"
             (let ((EnumProg $ps1 $bs1) (EnumProg $ps2 $bs2)) $kids
               (EnumProg (union-atom $ps1 $ps2) (union-atom $bs1 $bs2))))
            ("AskFor"
             (let* ((((DatumUse $qdu) (EnumProg $ps $bs)) $kids)
                    ($x (car-atom $fresh))
                    ($here (EnumBind (map-atom $ps $p (path-var-use $x $p))))
                    ($ps-out (map-atom $ps $p (path-shift $qdu $x $p))))
               (EnumProg $ps-out (cons-atom $here $bs)))))))))))

(= (path-closed? $path)
   (case $path
     (((OkPath $req $ret) (if (== $req ()) (== $ret ()) False))
      ((FailPath $req)    (== $req ())))))

(= (enumerate-paths $term $budget)
   (case (syntax:fold RequestReplay () "Program" $term enum-step $budget)
     (((Folded (EnumProg $ps $bs))
       (if (foldl-atom $ps True $ok $p (if $ok (path-closed? $p) False))
         (Enumerated (size-atom $ps) $bs)
         (InternalResidual $ps)))
      ((Folded (Unsupported $op)) (Unsupported $op))
      ($other $other))))

; Scoped ABT builder (via scope:make) for deep repeated Choose towers without path explosion.
(= (mk2 $a $b) (cons-atom $a (cons-atom $b ())))
(= (mk3 $a $b $c) (cons-atom $a (cons-atom $b (cons-atom $c ()))))
(= (leaf0 $x) (scope:make (Contextual 0 zero) (mk2 Leaf $x)))
(= (ch0 $xs)  (scope:make (Contextual 0 zero) (mk2 Children $xs)))
(= (leaf1 $x) (scope:make (Contextual 1 (lam zero)) (mk2 Leaf $x)))
(= (ch1 $xs)  (scope:make (Contextual 1 (lam zero)) (mk2 Children $xs)))

(= (mk-dup1 $n $p)
   (if (<= $n 0) $p
     (let $sub (mk-dup1 (- $n 1) $p) (ch1 (mk3 (leaf1 Choose) $sub $sub)))))

(= (ask-dup-tower $depth)
   (let* (($base (ch1 (mk3 (leaf1 Choose)
                           (ch1 (mk2 (leaf1 Return) (scope:make (Contextual 1 (lam zero)) (mk2 Bound 0))))
                           (ch1 (mk2 (leaf1 Return) (leaf1 Zero))))))
          ((Contextual 0 $prog)
           (ch0 (mk3 (leaf0 AskFor) (leaf0 Zero) (ch0 (mk2 (leaf0 Lam) (mk-dup1 $depth $base)))))))
     $prog))

; === DEMO ===
!(bind! &single-use      (quote (AskFor Zero (fn x (Return x)))))
!(bind! &two-one-path    (quote (AskFor Zero (fn x (Return (Pair x x))))))
!(bind! &two-disjoint    (quote (AskFor Zero (fn x (Choose (Return x) (Return (Succ x)))))))
!(bind! &two-mixed-roles (quote (AskFor Zero (fn x (Choose (AskFor x (fn y (Return Zero))) (Return x))))))
!(bind! &zero-paths      (quote (AskFor Zero (fn x Fail))))
!(bind! &unused-ok       (quote (AskFor Zero (fn x (Return Zero)))))
!(bind! &repeated-branch (quote (AskFor Zero (fn x (Choose (Return x) (Return x))))))
!(bind! &shadow-hide     (quote (AskFor Zero (fn x (AskFor Zero (fn x (Return x)))))))
!(bind! &shadow-req-ret  (quote (AskFor Zero (fn x (AskFor x (fn x (Return x)))))))
!(bind! &req-then-fail   (quote (AskFor Zero (fn x (AskFor x (fn y Fail))))))
!(bind! &req-fail-or-ok  (quote (AskFor Zero (fn x (Choose (AskFor x (fn y Fail)) (Return Zero))))))
!(bind! &deep-1024       (ask-dup-tower 9))
; Precision-loss pairs:
;   1) Cross-binder correlation: exclusive (x+y=1) vs paired (x+y in {0,2}); EnumBind
;      preserves left-to-right path alignment (and unordered joint multisets also differ).
!(bind! &loss-excl       (quote (AskFor Zero (fn x (AskFor Zero (fn y (Choose (Return x) (Return y))))))))
!(bind! &loss-pair       (quote (AskFor Zero (fn x (AskFor Zero (fn y (Choose (Return (Pair x y)) (Return Zero))))))))
;   2) Alignment-free single-binder non-convex gap: ret(x) in {0,2} vs {0,1,2}.
!(bind! &loss-gap-02     (quote (AskFor Zero (fn x (Choose (Return Zero) (Return (Pair x x)))))))
!(bind! &loss-gap-012    (quote (AskFor Zero (fn x (Choose (Return Zero) (Choose (Return x) (Return (Pair x x))))))))
; Out-of-fragment dialect control:
!(bind! &out-of-frag     (quote (Use Eager (Return Zero) (Give Zero))))

!(let* (($s-excl   (analyze-demand  &loss-excl    60000))
        ($s-pair   (analyze-demand  &loss-pair    60000))
        ($e-excl   (enumerate-paths &loss-excl    60000))
        ($e-pair   (enumerate-paths &loss-pair    60000))
        ($s-gap02  (analyze-demand  &loss-gap-02  60000))
        ($s-gap012 (analyze-demand  &loss-gap-012 60000))
        ($e-gap02  (enumerate-paths &loss-gap-02  60000))
        ($e-gap012 (enumerate-paths &loss-gap-012 60000)))
   (DemandPathsDemo
     (SingleUse      (analyze-demand &single-use      60000))
     (TwoOnePath     (analyze-demand &two-one-path    60000))
     (TwoDisjoint    (analyze-demand &two-disjoint    60000))
     (TwoMixedRoles  (analyze-demand &two-mixed-roles 60000))
     (ZeroPaths      (analyze-demand &zero-paths      60000))
     (UnusedOk       (analyze-demand &unused-ok       60000))
     (RepeatedBranch (analyze-demand &repeated-branch 60000))
     (ShadowHide     (analyze-demand &shadow-hide     60000))
     (ShadowReqRet   (analyze-demand &shadow-req-ret  60000))
     (ReqThenFail    (analyze-demand &req-then-fail   60000))
     (ReqFailOrOk    (analyze-demand &req-fail-or-ok  60000))
     (Deep1024       (analyze-demand &deep-1024       250000))
     (LossCorr       (SummarySame (== $s-excl $s-pair)) (EnumSame (== $e-excl $e-pair)) $e-excl $e-pair)
     (LossGap        (SummarySame (== $s-gap02 $s-gap012)) (EnumSame (== $e-gap02 $e-gap012)) $e-gap02 $e-gap012)
     (OutOfFragment  (analyze-demand &out-of-frag     60000))))
