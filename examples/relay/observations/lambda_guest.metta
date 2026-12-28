; Untyped lambda calculus with deterministic call-by-name weak-head evaluation,
; hosted from the granted GSLT document examples/relay/observations/Lambda.module.
;
; Run with:
;   ./cetta --quiet --lang relay \
;     --relay-text source examples/relay/observations/Lambda.module \
;     examples/relay/observations/lambda_guest.metta

!(import! &self guest)

; Parse and compile the granted document once into a reusable Prepared entry,
; then attach both an unchecked Open receiver and a sort-checked Scoped receiver.
!(bind! &book (guest:book (document:text &source)))
!(bind! &prepared (let (Book $pick) &book ($pick (quote (Prepare "CBN")))))
!(bind! &open (let (Prepared $select) &prepared ($select Open)))
!(bind! &scoped (let (Prepared $select) &prepared ($select (quote (Scoped ())))))

(= (ask $svc $q) (let (Guest $id $v $f) $svc ($f $q)))
(= (svc-id (Guest $id $v $f)) $id)

; Helpers for building fuel numerals and testing inference + replay + altered replay.
(= (fuel $n)
   (if (<= $n 0) Zero (let $p (fuel (- $n 1)) (quote (Succ $p)))))

(= (infer-and-replay $svc $query $altered $budget)
   (let $expected-id (svc-id $svc)
     (case (ask $svc (quote (Query Infer $query $budget)))
       (((Inferred $id $claim $art)
         (let* (($ok (ask $svc (quote (Query (Replay $art) $claim $budget))))
                ($bad (ask $svc (quote (Query (Replay $art) $altered $budget)))))
           (Outcome $claim (and (== $id $expected-id) (== $ok (Checked $expected-id))) $bad)))
        ($other $other)))))

(= (prove-and-replay $svc $from $rel $to $altered-rel $altered-to $budget)
   (let $expected-id (svc-id $svc)
     (case (ask $svc (quote (Proof Find "Term" $from $rel $to $budget)))
       (((Proved $id $w)
         (let* (($ok (ask $svc (quote (Proof (Replay $w) "Term" $from $rel $to $budget))))
                ($bad-to (ask $svc (quote (Proof (Replay $w) "Term" $from $rel $altered-to $budget))))
                ($bad-rel (ask $svc (quote (Proof (Replay $w) "Term" $from $altered-rel $to $budget)))))
           (PathOutcome (and (== $id $expected-id) (== $ok (Checked $expected-id))) $bad-to $bad-rel)))
        ($other $other)))))

; Standard pure untyped lambda terms (native Relay binders -> GSLT Abs/Call).
!(bind! &I (quote (Abs (fn x x))))
!(bind! &K (quote (Abs (fn x (Abs (fn y x))))))
!(bind! &KI (quote (Abs (fn x (Abs (fn y y))))))
!(bind! &S (quote (Abs (fn x (Abs (fn y (Abs (fn z (Call (Call x z) (Call y z))))))))))
!(bind! &w2 (quote (Abs (fn x (Call x x)))))
!(bind! &Omega (let $w &w2 (quote (Call $w $w))))
!(bind! &w3 (quote (Abs (fn x (Call (Call x x) x)))))
!(bind! &Omega3 (let $w &w3 (quote (Call $w $w))))
!(bind! &Y (quote (Abs (fn f (Call (Abs (fn x (Call f (Call x x))))
                                   (Abs (fn x (Call f (Call x x)))))))))

; Church booleans, pairs, and numerals.
!(bind! &true &K)
!(bind! &false &KI)
!(bind! &not (let* (($t &true) ($f &false)) (quote (Abs (fn b (Call (Call b $f) $t))))))
!(bind! &pair (quote (Abs (fn a (Abs (fn b (Abs (fn p (Call (Call p a) b)))))))))
!(bind! &fst (let $t &true (quote (Abs (fn p (Call p $t))))))
!(bind! &snd (let $f &false (quote (Abs (fn p (Call p $f))))))
!(bind! &c0 (quote (Abs (fn f (Abs (fn x x))))))
!(bind! &c1 (quote (Abs (fn f (Abs (fn x (Call f x)))))))
!(bind! &c2 (quote (Abs (fn f (Abs (fn x (Call f (Call f x))))))))
!(bind! &plus (quote (Abs (fn m (Abs (fn n (Abs (fn f (Abs (fn x (Call (Call m f) (Call (Call n f) x))))))))))))
!(bind! &iszero (let* (($t &true) ($f &false))
                  (quote (Abs (fn n (Call (Call n (Abs (fn ignored $f))) $t))))))

; ---------------------------------------------------------------------------
; 1. Zero steps and weak-head / call-by-name strategy boundaries
; ---------------------------------------------------------------------------
!(bind! &under-redex (let $i &I (quote (Abs (fn x (Call $i $i))))))
!(bind! &under-reduced (let $i &I (quote (Abs (fn x $i)))))
!(bind! &arg-redex (let* (($k &K) ($i &I)) (quote (Call $k (Call $i $i)))))
!(bind! &arg-reduced (let* (($k &K) ($i &I)) (quote (Call $k $i))))
!(bind! &arg-beta (let $i &I (quote (Abs (fn y (Call $i $i))))))

!(Step1A (let* (($i &I) ($k &K))
           (ZeroStep
             (infer-and-replay &open (quote (eval $i)) (quote (eval $i $k)) 60000)
             (infer-and-replay &open (quote (steps Zero $i)) (quote (steps Zero $i $k)) 60000)
             (infer-and-replay &open (quote (observe Zero $i)) (quote (observe Zero $i (Pending $i))) 60000)
             (== (ask &open (quote (Query Check (whnf $i) 60000))) (Checked (svc-id &open)))
             (car-atom (ask &open (quote (Query Infer (step $i) 60000))))
             (prove-and-replay &open $i ~>* $i ~> $k 60000))))

; Weak-head discipline: no reduction under Abs and no reduction in argument position.
!(Step1B (let* (($u &under-redex) ($ur &under-reduced)
                ($a &arg-redex) ($ar &arg-reduced) ($ab &arg-beta) ($k &K))
           (Strategy
             (infer-and-replay &open (quote (eval $u)) (quote (eval $u $ur)) 60000)
             (car-atom (ask &open (quote (Query Infer (step $u) 60000))))
             (car-atom (ask &open (quote (Proof Find "Term" $u ~> $ur 60000))))
             (car-atom (ask &open (quote (Proof Find "Term" $a ~> $ar 60000))))
             (prove-and-replay &open $a ~> $ab = $ar 60000)
             (infer-and-replay &open (quote (eval $a)) (quote (eval $a $k)) 60000))))

; ---------------------------------------------------------------------------
; 2. Multi-step CBN evaluation: combinators, Church data, and CBN fixed point
; ---------------------------------------------------------------------------
!(bind! &ki-omega (let* (($k &K) ($i &I) ($o &Omega)) (quote (Call (Call $k $i) $o))))
!(bind! &skk-i (let* (($s &S) ($k &K) ($i &I)) (quote (Call (Call (Call $s $k) $k) $i))))
!(bind! &not-true (let* (($n &not) ($t &true)) (quote (Call $n $t))))
!(bind! &fst-pair (let* (($fst &fst) ($p &pair) ($i &I) ($o &Omega))
                    (quote (Call $fst (Call (Call $p $i) $o)))))
!(bind! &iszero-0 (let* (($z &iszero) ($c0 &c0)) (quote (Call $z $c0))))
!(bind! &iszero-1 (let* (($z &iszero) ($c1 &c1)) (quote (Call $z $c1))))

!(Step2A (let* (($t &ki-omega) ($i &I) ($k &K))
           (KIOmega
             (infer-and-replay &open (quote (eval $t)) (quote (eval $t $k)) 60000)
             (infer-and-replay &open (quote (steps (Succ (Succ Zero)) $t)) (quote (steps (Succ (Succ Zero)) $t $k)) 60000)
             (prove-and-replay &open $t ~>* $i = $k 60000))))

!(Step2B (let* (($skk &skk-i) ($nt &not-true) ($fp &fst-pair)
                ($z0 &iszero-0) ($z1 &iszero-1) ($i &I) ($k &K))
           (Combinators
             (infer-and-replay &open (quote (eval $skk)) (quote (eval $skk $k)) 60000)
             (infer-and-replay &open (quote (eval $nt)) (quote (eval $nt $i)) 60000)
             (infer-and-replay &open (quote (eval $fp)) (quote (eval $fp $k)) 60000)
             (infer-and-replay &open (quote (eval $z0)) (quote (eval $z0 $i)) 60000)
             (infer-and-replay &open (quote (eval $z1)) (quote (eval $z1 $i)) 60000))))

; CBN fixed point Y (fn r (fn x x)) terminates in exact 3 steps (diverges in CBV).
!(bind! &y-const (let $y &Y (quote (Call $y (Abs (fn r (Abs (fn x x))))))))
!(Step2C (let* (($yc &y-const) ($i &I) ($k &K) ($f2 (fuel 2)) ($f3 (fuel 3)))
           (CBNFixpoint
             (infer-and-replay &open (quote (observe $f2 $yc)) (quote (observe $f2 $yc (Value $i))) 60000)
             (infer-and-replay &open (quote (observe $f3 $yc)) (quote (observe $f3 $yc (Pending $i))) 60000)
             (infer-and-replay &open (quote (eval $yc)) (quote (eval $yc $k)) 60000))))

; ---------------------------------------------------------------------------
; 3. Native higher-order binders, capture-avoiding substitution, and open WHNFs
; ---------------------------------------------------------------------------
; Capture test 1: under free x, ((fn y (fn x y)) x) must become (fn z x), NOT (fn z z).
!(bind! &cap1 (quote (WithVar (fn x (Close (Call (Abs (fn y (Abs (fn x y)))) x))))))
!(bind! &cap1-wrong (quote (WithVar (fn x (Close (Abs (fn z z)))))))

; Capture test 2: two free variables x, y with nested shadowing -> neutral WHNF (Call x y).
!(bind! &cap2 (quote (WithVar (fn x (WithVar (fn y
                (Close (Call (Call (Abs (fn f (Abs (fn x (Call f x)))))
                                   (Abs (fn z (Call x z))))
                             y))))))))
!(bind! &cap2-wrong (quote (WithVar (fn x (WithVar (fn y (Close (Call y x))))))))

; Open neutral term with diverging argument: WHNF in 0 steps, never evaluates Omega.
!(bind! &open-neutral (let $o &Omega (quote (WithVar (fn x (Close (Call x $o)))))))

; Church addition applied to two free variables (f, x): plus c2 c1 f x -> f (f (c1 f x)).
!(bind! &open-plus (let* (($p &plus) ($c2 &c2) ($c1 &c1))
                     (quote (WithVar (fn f (WithVar (fn x
                              (Close (Call (Call (Call (Call $p $c2) $c1) f) x)))))))))
!(bind! &open-plus-wrong (quote (WithVar (fn f (WithVar (fn x (Close x)))))))

!(Step3A (let* (($c1 &cap1) ($w1 &cap1-wrong) ($c2 &cap2) ($w2 &cap2-wrong))
           (CaptureAvoiding
             (infer-and-replay &open (quote (openStep $c1)) (quote (openStep $c1 $w1)) 60000)
             (infer-and-replay &open (quote (openEval $c1)) (quote (openEval $c1 $w1)) 60000)
             (infer-and-replay &open (quote (openEval $c2)) (quote (openEval $c2 $w2)) 60000))))

!(Step3B (let* (($n &open-neutral) ($op &open-plus) ($opw &open-plus-wrong))
           (OpenWHNF
             (== (ask &open (quote (Query Check (openWhnf $n) 60000))) (Checked (svc-id &open)))
             (car-atom (ask &open (quote (Query Infer (openStep $n) 60000))))
             (infer-and-replay &open (quote (openObserve Zero $n))
               (quote (openObserve Zero $n (WithVarObs (fn x (CloseObs (Pending x)))))) 60000)
             (infer-and-replay &open (quote (openEval $op)) (quote (openEval $op $opw)) 60000))))

; ---------------------------------------------------------------------------
; 4. Finite observations of divergence: cyclic Omega, growing Omega3, and Y I
; ---------------------------------------------------------------------------
!(bind! &o3-step1 (let* (($o3 &Omega3) ($w3 &w3)) (quote (Call $o3 $w3))))
!(bind! &o3-step2 (let* (($s1 &o3-step1) ($w3 &w3)) (quote (Call $s1 $w3))))
!(bind! &y-i (let* (($y &Y) ($i &I)) (quote (Call $y $i))))

!(Step4A (let* (($o &Omega) ($i &I) ($f3 (fuel 3)))
           (CyclicDivergence
             (infer-and-replay &open (quote (observe Zero $o)) (quote (observe Zero $o (Value $o))) 60000)
             (infer-and-replay &open (quote (observe $f3 $o)) (quote (observe $f3 $o (Pending $i))) 60000)
             (infer-and-replay &open (quote (steps (Succ Zero) $o)) (quote (steps (Succ Zero) $o $i)) 60000)
             (prove-and-replay &open $o ~> $o = $i 60000)
             (car-atom (ask &open (quote (Query Infer (eval $o) 4000))))
             (car-atom (ask &open (quote (Proof Find "Term" $o ~>* $i 4000)))))))

!(Step4B (let* (($o3 &Omega3) ($s1 &o3-step1) ($s2 &o3-step2) ($yi &y-i) ($i &I) ($f2 (fuel 2)) ($f3 (fuel 3)))
           (GrowingDivergence
             (infer-and-replay &open (quote (steps (Succ Zero) $o3)) (quote (steps (Succ Zero) $o3 $o3)) 60000)
             (infer-and-replay &open (quote (steps $f2 $o3)) (quote (steps $f2 $o3 $s1)) 60000)
             (infer-and-replay &open (quote (observe $f2 $o3)) (quote (observe $f2 $o3 (Value $s2))) 60000)
             (prove-and-replay &open $o3 ~>* $s2 = $s1 60000)
             (ask &open (quote (Query Infer (eval $o3) 3000)))
             (ask &open (quote (Proof Find "Term" $o3 ~>* $i 3000)))
             (infer-and-replay &open (quote (observe $f3 $yi)) (quote (observe $f3 $yi (Value $i))) 60000))))

; ---------------------------------------------------------------------------
; 5. Exact result checks, altered-input/fuel replay refusals, and Scoped guards
; ---------------------------------------------------------------------------
!(Step5A (let* (($t &ki-omega) ($i &I) ($k &K) ($oid (svc-id &open))
                ($eval-res (ask &open (quote (Query Infer (eval $t) 60000))))
                ($obs-res (ask &open (quote (Query Infer (observe (Succ Zero) $t) 60000)))))
           (case ($eval-res $obs-res)
             ((((Inferred $id $claim $art) (Inferred $id2 $obs-claim $obs-art))
               (let* (($exact-ok (ask &open (quote (Query Check (eval $t $i) 60000))))
                      ($exact-wrong (ask &open (quote (Query Check (eval $t $k) 60000))))
                      ($bad-input (ask &open (quote (Query (Replay $art) (eval $i $i) 60000))))
                      ($bad-fuel (ask &open (quote (Query (Replay $obs-art) (observe Zero $t (Pending $t)) 60000)))))
                 (ExactChecks
                   (and (== $id $oid) (== $exact-ok (Checked $oid)))
                   (car-atom $exact-wrong)
                   $bad-input
                   $bad-fuel)))
              ($bad (ExactChecksFailed $bad))))))

!(Step5B (let* (($t &ki-omega) ($i &I) ($c1 &cap1))
           (ScopedAndBoundaries
             (infer-and-replay &scoped (quote (eval $t)) (quote (eval $t $t)) 60000)
             (infer-and-replay &scoped (quote (openEval $c1)) (quote (openEval $c1 $c1)) 60000)
             (ask &scoped (quote (Query Check (eval Zero Zero) 60000)))
             (ask &scoped (quote (Query Infer (observe $i $i) 60000)))
             (ask &open (quote (Query Check (eval $open $i) 60000)))
             (ask &open (quote (Query Infer (eval $t) 0)))
             (ask &open (quote (Query Infer (eval $t) 1)))
             (ask &open (quote (Query Check (eval $t) 60000)))
             (ask &open (quote (Proof Find "Term" $t bogus $i 60000)))
             (ask &open (quote (Proof (Replay NotAWitness) "Term" $t ~>* $i 60000))))))
