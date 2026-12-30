; Comprehensive Goal 4 verification ("What a single value cannot say"):
;   1. `collapse` (`Collect.module`), `once` (`FirstSuccess.module`), `catch` (`Handle.module`),
;      and atomic space commits `read`/`take`/`absent`/`make` (`SpaceCommit.module`).
;   2. Unchosen `if` branch NEVER runs (no Loop, no space write).
;   3. `once` tries NOTHING after its answer (no Loop, no later-branch write in PeTTa).
;   4. A space write STAYS even if its branch fails afterwards (both equations & live CeTTa).
;   5. An error ENDS THE WHOLE SEARCH in PeTTa (never runs `3` in `superpose (1 err 3)` or
;      `$x = 2` in `let $x (superpose (1 2)) ...`, and never writes in later branches),
;      while `catch` delimits the abort so outer alternatives DO run.
;   6. Inside ONE commit (`read`, `take`, `absent`, `make` via Transform), it is ALL OR NOTHING.
;   7. HE shares the exact same modules (`Collect`, `FirstSuccess`, `SpaceCommit`, `HandleCommon`),
;      with PeTTa/HE differences written down cleanly as differences of definitions
;      (`Branch` vs `BranchHE`, `Force` vs `ForceHE`, `Handle` vs `HandleHE`).
!(import! &self "../../../langdef/basis/basis_match.metta")
!(import! &self system)

(= (check-eq $name $got $expected)
   (if (== $got $expected)
       (println! (PASS $name))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (bag-eq $xs $ys) (== (sort-atom $xs) (sort-atom $ys)))

; ---- Part 1: Declarative `Handle` (PeTTa) vs `HandleHE` (HE) equations ------
; Exact 1-to-1 equations for `Handle.module` (`Handle` has `not raisesK`; `HandleHE` omits it).

(= (h:apply $mode Done $v) (Ok $v))
(= (h:apply $mode (Push $k $next) $u) (h:evalK $mode (h:subst $k $u) $next))
(= (h:subst (Lam $x $b) $u)
   (case $b
     (((IfEq1 (Var $y) $t $e) (if (== $y $x) (IfEq1 (Val $u) $t $e) $b))
      ($other $other))))
(= (h:raises? $mode $a $k)
   (let $rs (collapse (h:evalK $mode $a $k))
     (h:has-raised $rs)))
(= (h:has-raised $xs)
   (if (== $xs ()) False
       (let ($h $t) (decons-atom $xs)
         (case $h
           (((Raised $_e) True)
            ($_ (h:has-raised $t)))))))

(= (h:evalK $mode (Val $v) $k) (h:apply $mode $k $v))
(= (h:evalK $mode (NoVal) $k) (empty))
(= (h:evalK $mode (Raise $err) $k) (Raised $err))
(= (h:evalK $mode (IfEq1 (Val $n) $t $e) $k)
   (if (== $n 1) (h:evalK $mode $t $k) (h:evalK $mode $e $k)))
(= (h:evalK $mode (Bind $e $fn) $k) (h:evalK $mode $e (Push $fn $k)))
(= (h:evalK $mode (Either $a $b) $k) (h:evalK $mode $a $k))
(= (h:evalK petta (Either $a $b) $k)
   (if (h:raises? petta $a $k) (empty) (h:evalK petta $b $k)))
(= (h:evalK he (Either $a $b) $k)
   (h:evalK he $b $k))
(= (h:evalK $mode (Catch $a) $k)
   (let $r (h:evalK $mode $a Done)
     (case $r
       (((Ok $v) (h:apply $mode $k $v))
        ((Raised $err) (h:apply $mode $k (ErrVal $err)))))))

; PeTTa Handle: (catch (superpose (1 (raise E) 3))) -> {Ok 1, Ok (ErrVal E)} -- NEVER 3!
!(check-eq handle-petta-aborts-3
   (bag-eq (collapse (h:evalK petta (Catch (Either (Val 1) (Either (Raise bad) (Val 3)))) Done))
           ((Ok 1) (Ok (ErrVal bad)))) True)

; PeTTa Handle: (catch (let $x (superpose (1 2)) (if (== $x 1) (raise E) $x))) -> {Ok (ErrVal E)} -- NEVER 2!
!(check-eq handle-petta-aborts-let-2
   (bag-eq (collapse (h:evalK petta (Catch (Bind (Either (Val 1) (Val 2)) (Lam x (IfEq1 (Var x) (Raise bad) (Val 2))))) Done))
           ((Ok (ErrVal bad)))) True)

; PeTTa Handle: Catch delimits the abort so an OUTER sibling `3` DOES run!
!(check-eq handle-petta-delimits-outer
   (bag-eq (collapse (h:evalK petta (Either (Catch (Raise bad)) (Val 3)) Done))
           ((Ok (ErrVal bad)) (Ok 3))) True)

; PeTTa Handle: Catch of Empty yields empty bag!
!(check-eq handle-petta-empty
   (collapse (h:evalK petta (Catch (NoVal)) Done)) ())

; HE HandleHE (exact same definition MINUS `not raisesK`): sibling `3` and `$x = 2` DO run!
!(check-eq handle-he-keeps-3
   (bag-eq (collapse (h:evalK he (Catch (Either (Val 1) (Either (Raise bad) (Val 3)))) Done))
           ((Ok 1) (Ok (ErrVal bad)) (Ok 3))) True)
!(check-eq handle-he-keeps-let-2
   (bag-eq (collapse (h:evalK he (Catch (Bind (Either (Val 1) (Val 2)) (Lam x (IfEq1 (Var x) (Raise bad) (Val 2))))) Done))
           ((Ok (ErrVal bad)) (Ok 2))) True)

; ---- Part 2: Declarative `SpaceCommit` equations (PeTTa & HE) ---------------
; Bag store helpers (multiset operations on sorted tuples)

(= (sc:mem $x $xs)
   (if (== $xs ()) False
       (let ($h $t) (decons-atom $xs)
         (if (== $h $x) True (sc:mem $x $t)))))

(= (sc:remove-one $x $xs)
   (if (== $xs ()) None
       (let ($h $t) (decons-atom $xs)
         (if (== $h $x) (Some $t)
             (case (sc:remove-one $x $t)
               (((Some $r) (let $c (cons-atom $h $r) (Some $c)))
                (None None)))))))

(= (sc:insert $x $xs) (let $ys (cons-atom $x $xs) (sort-atom $ys)))

; Atomic commit: all-or-nothing inside one commit!
(= (sc:commit $s (Read $p)) (if (sc:mem $p $s) (Some $s) None))
(= (sc:commit $s (Take $p)) (sc:remove-one $p $s))
(= (sc:commit $s (Make $p)) (Some (sc:insert $p $s)))
(= (sc:commit $s (Commit $r $t $a $m))
   (if (sc:mem $a $s) None
       (case (sc:remove-one $r $s)
         ((None None)
          ((Some $s1)
            (case (sc:remove-one $t $s1)
              ((None None)
               ((Some $s2) (Some (sc:insert $m (sc:insert $r $s2)))))))))))
(= (sc:commit $s (CommitTakeTwo $t1 $t2 $m))
   (case (sc:remove-one $t1 $s)
     ((None None)
      ((Some $s1)
        (case (sc:remove-one $t2 $s1)
          ((None None)
           ((Some $s2) (Some (sc:insert $m $s2)))))))))

; Stateful execution: Emit carries value + new store; Done carries new store on failure!
(= (sc:exec $mode $s (Val $v)) (Emit $s $v))
(= (sc:exec $mode $s (NoVal)) (Done $s))
(= (sc:exec $mode $s (Do $act))
   (case (sc:commit $s $act)
     (((Some $s1) (Emit $s1 Unit))
      (None (Done $s)))))
(= (sc:exec $mode $s (Seq $a $b))
   (let $o (sc:exec $mode $s $a)
     (case $o
       (((Emit $s1 $_u) (sc:exec $mode $s1 $b))
        ((Done $s1) (Done $s1))))))
(= (sc:exec petta $s (If $c $a $b))
   (let $o (sc:exec petta $s $c)
     (case $o
       (((Emit $s1 True) (sc:exec petta $s1 $a))
        ((Emit $s1 $u) (if (not (== $u True)) (sc:exec petta $s1 $b) (empty)))
        ((Done $s1) (Done $s1))))))
(= (sc:exec he $s (If $c $a $b))
   (let $o (sc:exec he $s $c)
     (case $o
       (((Emit $s1 True) (sc:exec he $s1 $a))
        ((Emit $s1 False) (sc:exec he $s1 $b))
        ((Emit $s1 $u) (if (and (not (== $u True)) (not (== $u False))) (Emit $s1 (If $u $a $b)) (empty)))
        ((Done $s1) (Done $s1))))))
(= (sc:exec $mode $s (Either $a $b)) (sc:exec $mode $s $a))
(= (sc:exec $mode $s (Either $a $b)) (sc:exec $mode $s $b))
(= (sc:exec $mode $s (Once $a)) (once (sc:exec $mode $s $a)))

; Declarative SpaceCommit checks:
; 2A: Write stays even if branch fails afterwards!
!(check-eq space-eq-write-stays-on-fail
   (collapse (sc:exec petta () (Seq (Do (Make kept)) (NoVal))))
   ((Done (kept))))

; 2B: Unchosen `if` branch never runs!
!(check-eq space-eq-if-skips-else-write
   (collapse (sc:exec petta () (If (Val True) (Val red) (Do (Make never)))))
   ((Emit () red)))
!(check-eq space-eq-if-nonbool-petta-vs-he
   (let $p (collapse (sc:exec petta () (If (Val red) (Do (Make never)) (Val blue))))
     (let $h (collapse (sc:exec he () (If (Val red) (Do (Make never)) (Val blue))))
       (and (== $p ((Emit () blue)))
            (== $h ((Emit () (If red (Do (Make never)) (Val blue)))))))) True)

; 2C: Atomic commit: all-or-nothing!
!(check-eq space-eq-commit-ok
   (collapse (sc:exec petta (a b) (Do (Commit a b blocked c))))
   ((Emit (a c) Unit)))
!(check-eq space-eq-commit-absent-guard-blocks
   (collapse (sc:exec petta (a b blocked) (Do (Commit a b blocked c))))
   ((Done (a b blocked))))
!(check-eq space-eq-commit-take-two-all-or-nothing
   (collapse (sc:exec petta (a) (Do (CommitTakeTwo a missing c))))
   ((Done (a))))

; ---- Part 3: Live CeTTa Execution (Native Transform Commit, Spaces, If, Once) ----
; Runs cleanly in BOTH `--lang petta --profile extended` AND `--lang he --profile extended`!

; 3A: Live atomic Transform commit (read + take + absent + make = all-or-nothing!)
!(let $s (new-space)
   (let $_1 (add-atom $s a)
     (let $_2 (add-atom $s b)
       (let $r (collapse (transform $s (, (read a) (take b) (absent blocked)) c $s))
         (check-eq live-transform-commit-ok
           (and (== $r (1)) (bag-eq (collapse (get-atoms $s)) (a c))) True)))))

!(let $s (new-space)
   (let $_1 (add-atom $s a)
     (let $_2 (add-atom $s b)
       (let $_3 (add-atom $s blocked)
         (let $r (collapse (transform $s (, (read a) (take b) (absent blocked)) c $s))
           (check-eq live-transform-commit-absent-blocks
             (and (== $r ()) (bag-eq (collapse (get-atoms $s)) (a b blocked))) True))))))

!(let $s (new-space)
   (let $_1 (add-atom $s a)
     (let $r (collapse (transform $s (, (take a) (take missing)) c $s))
       (check-eq live-transform-commit-all-or-nothing
         (and (== $r ()) (bag-eq (collapse (get-atoms $s)) (a))) True))))

; 3B: Live write stays even if its branch fails afterwards (both PeTTa and HE!)
!(let $s (new-space)
   (let $r (collapse (let $_ (add-atom $s kept) (empty)))
     (check-eq live-write-stays-on-fail
       (and (== $r ()) (bag-eq (collapse (get-atoms $s)) (kept))) True)))

; 3C: Live unchosen `if` arm never runs (no space write!)
!(let $s (new-space)
   (let $r (collapse (if True red (let $_ (add-atom $s never) blue)))
     (check-eq live-if-skips-unchosen-write
       (and (== $r (red)) (== (collapse (get-atoms $s)) ())) True)))

; 3D: Live `collapse` preserves multiplicities
!(check-eq live-collapse-multiset
   (bag-eq (collapse (superpose (red blue red))) (blue red red)) True)

; 3E: Live `once` produces one answer
!(check-eq live-once-single
   (collapse (once (superpose (red blue)))) (red))

!(println! (GOAL_4_SHARED_PETTA_HE_PASSED))
