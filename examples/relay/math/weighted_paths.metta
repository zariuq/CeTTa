; Reusable bounded weighted-path fold over GSLT Algebra.module StdRig in Relay.
; Run: ./cetta --quiet --lang relay --relay-text laws langdef/relay/math/Algebra.module examples/relay/math/weighted_paths.metta
;
; One algebraic transition kernel (walk-step) drives both bounded walks of
; length <= k and ordered multi-stage walk composition over any finite lawful
; StdRig (Zero, One, Plus, Mult) certified via algebra:check-finite-model.
; Edges are kept as occurrences (Edge id src dst weight), so parallel equal
; edges change counts while leaving reachability and min-plus distance unchanged.
!(import! &self algebra)
!(import! &self relay (reverse))

!(bind! &alg (algebra:parse-module "Algebra" (document:text &laws)))
!(bind! &rig (algebra:instance-theory &alg "StdRig"))

; --- Helpers & closed-data guards ---

(= (expr-of-head? $x $len $head)
   (if (== (get-metatype $x) Expression)
     (if (== (size-atom $x) $len) (== (car-atom $x) $head) False)
     False))

(= (pairs-list? $xs)
   (if (== (get-metatype $xs) Expression)
     (foldl-atom $xs True $ok $p
       (if $ok (if (== (get-metatype $p) Expression) (== (size-atom $p) 2) False) False))
     False))

(= (carrier-shape? $c)
   (if (expr-of-head? $c 4 Carrier)
     (let (Carrier $_cn $sp $op-fns) $c
       (and (== (get-metatype $sp) Grounded) (pairs-list? $op-fns)))
     False))

(= (table-shape? $t)
   (if (expr-of-head? $t 4 Table)
     (let (Table $_cn $dom $rows) $t
       (and (== (get-metatype $dom) Expression) (pairs-list? $rows)))
     False))

(= (nonneg-int? $n)
   (if (== (get-metatype $n) Grounded)
     (let $bits (integer:bit-length $n)
       (if (== (get-metatype $bits) Grounded) (>= $n 0) False))
     False))

(= (mem-node? $nodes $v)
   (foldl-atom $nodes False $hit $x (or $hit (== $x $v))))

(= (state-get $state $v)
   (foldl-atom $state (WalkError (UnknownVertex $v)) $found (At $u $w)
     (if (== $u $v) (WalkOk $w) $found)))

(= (state-init $zero $one $nodes $src)
   (map-atom $nodes $v (At $v (if (== $v $src) $one $zero))))

(= (state-add $table $s1 $s2)
   (if (not (== (size-atom $s1) (size-atom $s2))) (WalkError StateMismatch)
     (case (foldl-atom (range-atom 0 (size-atom $s1)) (WalkOk ()) $st $i
             (case $st
               (((WalkOk $rev)
                 (let* (((At $u $w1) (index-atom $s1 $i))
                        ((At $v $w2) (index-atom $s2 $i)))
                   (if (not (== $u $v)) (WalkError StateMismatch)
                     (let $sum (algebra:apply $table "Plus" (algebra:mk2 $w1 $w2))
                       (if (algebra:eval-error? $sum) (WalkError $sum)
                         (WalkOk (cons-atom (At $u $sum) $rev)))))))
                ($err $err))))
       (((WalkOk $rev) (WalkOk (reverse $rev)))
        ($err $err)))))

(= (validate-edges $table $one $nodes $edges)
   (if (not (== (get-metatype $edges) Expression)) (WalkError ExpectedEdgeList)
     (foldl-atom $edges Ok $st $e
       (if (not (== $st Ok)) $st
         (if (not (expr-of-head? $e 5 Edge)) (WalkError ExpectedEdge)
           (let (Edge $id $u $v $w) $e
             (if (not (mem-node? $nodes $u)) (WalkError (UnknownVertex $u))
               (if (not (mem-node? $nodes $v)) (WalkError (UnknownVertex $v))
                 (let $chk (algebra:apply $table "Mult" (algebra:mk2 $one $w))
                   (if (algebra:eval-error? $chk) (WalkError $chk) Ok))))))))))

; --- ONE reusable weighted path step: step_E(state)(dst) = Plus_{(u,dst,w) in E} Mult(state(u), w) ---

(= (step-for-node $table $zero $edges $state $dst)
   (foldl-atom $edges (WalkOk $zero) $st (Edge $id $u $v $w)
     (case $st
       (((WalkOk $acc)
         (if (not (== $v $dst)) (WalkOk $acc)
           (case (state-get $state $u)
             (((WalkOk $wu)
               (let $prod (algebra:apply $table "Mult" (algebra:mk2 $wu $w))
                 (if (algebra:eval-error? $prod) (WalkError $prod)
                   (let $next (algebra:apply $table "Plus" (algebra:mk2 $acc $prod))
                     (if (algebra:eval-error? $next) (WalkError $next)
                       (WalkOk $next))))))
              ($err $err)))))
        ($err $err)))))

(= (walk-step $table $zero $nodes $edges $state)
   (case (foldl-atom $nodes (WalkOk ()) $st $dst
           (case $st
             (((WalkOk $rev)
               (case (step-for-node $table $zero $edges $state $dst)
                 (((WalkOk $val) (WalkOk (cons-atom (At $dst $val) $rev)))
                  ($err $err))))
              ($err $err))))
     (((WalkOk $rev) (WalkOk (reverse $rev)))
      ($err $err))))

; Bounded walks of length 0..bound in one graph (edge occurrences kept).
(= (walk-bounded-table $table $nodes $edges $bound $src $dst)
   (if (not (table-shape? $table)) (WalkError ExpectedTable)
     (case (scope:generalize (quote ($table $nodes $edges $bound $src $dst)))
       (((Contextual 0 $closed)
         (if (not (and (== (get-metatype $nodes) Expression) (not (== $nodes ()))))
             (WalkError ExpectedNodes)
           (if (not (== (size-atom (unique-atom $nodes)) (size-atom $nodes)))
               (WalkError DuplicateVertex)
             (if (not (nonneg-int? $bound)) (WalkError ExpectedBound)
               (if (not (mem-node? $nodes $src)) (WalkError (UnknownVertex $src))
                 (if (not (mem-node? $nodes $dst)) (WalkError (UnknownVertex $dst))
                   (let* (($zero (algebra:apply $table "Zero" ()))
                          ($one  (algebra:apply $table "One"  ())))
                     (if (algebra:eval-error? $zero) (WalkError $zero)
                       (if (algebra:eval-error? $one) (WalkError $one)
                         (case (validate-edges $table $one $nodes $edges)
                           ((Ok
                             (let $init (state-init $zero $one $nodes $src)
                               (case (foldl-atom (range-atom 0 $bound) (WalkPair $init $init) $st $_k
                                       (case $st
                                         (((WalkPair $cur $acc)
                                           (case (walk-step $table $zero $nodes $edges $cur)
                                             (((WalkOk $nxt)
                                               (case (state-add $table $acc $nxt)
                                                 (((WalkOk $sum) (WalkPair $nxt $sum))
                                                  ($err $err))))
                                              ($err $err))))
                                          ($err $err))))
                                 (((WalkPair $_cur $acc)
                                   (case (state-get $acc $dst)
                                     (((WalkOk $ans) (Walked $ans))
                                      ($err $err))))
                                  ($err $err)))))
                            ($err $err))))))))))))
        ($other (WalkError ExpectedClosedData))))))

; Ordered multi-stage composition: one step per layer in sequence (L1 ; L2 ; ...).
(= (walk-stages-table $table $nodes $layers $src $dst)
   (if (not (table-shape? $table)) (WalkError ExpectedTable)
     (case (scope:generalize (quote ($table $nodes $layers $src $dst)))
       (((Contextual 0 $closed)
         (if (not (and (== (get-metatype $nodes) Expression) (not (== $nodes ()))))
             (WalkError ExpectedNodes)
           (if (not (== (size-atom (unique-atom $nodes)) (size-atom $nodes)))
               (WalkError DuplicateVertex)
             (if (not (== (get-metatype $layers) Expression)) (WalkError ExpectedLayers)
               (if (not (mem-node? $nodes $src)) (WalkError (UnknownVertex $src))
                 (if (not (mem-node? $nodes $dst)) (WalkError (UnknownVertex $dst))
                   (let* (($zero (algebra:apply $table "Zero" ()))
                          ($one  (algebra:apply $table "One"  ())))
                     (if (algebra:eval-error? $zero) (WalkError $zero)
                       (if (algebra:eval-error? $one) (WalkError $one)
                         (case (foldl-atom $layers (WalkOk (state-init $zero $one $nodes $src)) $st $edges
                                 (case $st
                                   (((WalkOk $cur)
                                     (case (validate-edges $table $one $nodes $edges)
                                       ((Ok (walk-step $table $zero $nodes $edges $cur))
                                        ($err $err))))
                                    ($err $err))))
                           (((WalkOk $final)
                             (case (state-get $final $dst)
                               (((WalkOk $ans) (Walked $ans))
                                ($err $err))))
                            ($err $err))))))))))))
        ($other (WalkError ExpectedClosedData))))))

(= (run-query $table $q)
   (case $q
     (((Bounded $nodes $edges $bound $src $dst) (walk-bounded-table $table $nodes $edges $bound $src $dst))
      ((Stages  $nodes $layers $src $dst)       (walk-stages-table  $table $nodes $layers $src $dst))
      ($other (WalkError ExpectedQuery)))))

; Public receiver-selected-law batch fold: validates closed batch & Carrier shape,
; checks StdRig once via algebra:check-finite-model, and folds every query on the
; freshly built frozen Table. Caller-supplied CheckedFiniteModel/Table tags are refused.
(= (walk-fold $carrier $domain $queries)
   (case (scope:generalize (quote $queries))
     (((Contextual 0 $closed)
       (if (not (== (get-metatype $queries) Expression)) (WalkRefused ExpectedQueryBatch)
         (if (not (carrier-shape? $carrier)) (WalkRefused ExpectedCarrier)
           (case (algebra:check-finite-model &rig $carrier $domain)
             (((CheckedFiniteModel $T $table $stats)
               (WalkBatch $stats (map-atom $queries $q (run-query $table $q))))
              ($err (WalkRefused $err)))))))
      ($other (WalkRefused ExpectedClosedData)))))

; --- Edge-occurrence operations ---

(= (withdraw-edge $id $edges)
   (if (not (== (get-metatype $edges) Expression)) $edges
     (filter-atom $edges $e
       (if (expr-of-head? $e 5 Edge) (not (== (index-atom $e 1) $id)) True))))

(= (reverse-edges $edges)
   (if (not (== (get-metatype $edges) Expression)) $edges
     (map-atom $edges $e
       (if (expr-of-head? $e 5 Edge)
         (let (Edge $id $u $v $w) $e (Edge $id $v $u $w))
         $e))))

; --- Independent tiny Relay walk enumerator (explicit path sequences, no vertex-state sharing) ---

(= (enum-extend $edges $walks)
   (foldl-atom $walks () $acc (Path $at $ws)
     (foldl-atom $edges $acc $inner (Edge $id $u $v $w)
       (if (== $u $at) (cons-atom (Path $v (union-atom $ws (cons-atom $w ()))) $inner) $inner))))

(= (enum-all-walks $edges $bound $src)
   (let (EnumState $_cur $all)
     (foldl-atom (range-atom 0 $bound) (EnumState ((Path $src ())) ((Path $src ()))) $st $_k
       (let* (((EnumState $cur $all) $st)
              ($nxt (enum-extend $edges $cur)))
         (EnumState $nxt (union-atom $all $nxt))))
     $all))

(= (enum-weight-of $carrier $ws)
   (let $one (algebra:apply $carrier "One" ())
     (foldl-atom $ws $one $acc $w (algebra:apply $carrier "Mult" (algebra:mk2 $acc $w)))))

(= (enum-bounded $carrier $edges $bound $src $dst)
   (case (scope:generalize (quote ($edges $bound $src $dst)))
     (((Contextual 0 $_closed)
       (if (not (nonneg-int? $bound)) (WalkError ExpectedBound)
         (if (not (== (get-metatype $edges) Expression)) (WalkError ExpectedEdgeList)
           (if (not (foldl-atom $edges True $ok $e (and $ok (expr-of-head? $e 5 Edge))))
               (WalkError ExpectedEdge)
             (let* (($zero (algebra:apply $carrier "Zero" ()))
                    ($hits (filter-atom (enum-all-walks $edges $bound $src) (Path $at $ws) (== $at $dst))))
               (foldl-atom $hits $zero $acc (Path $at $ws)
                 (algebra:apply $carrier "Plus" (algebra:mk2 $acc (enum-weight-of $carrier $ws)))))))))
      ($other (WalkError ExpectedClosedData)))))

; --- Three finite lawful StdRig carriers + one false-law (non-distributive) control ---

; 1. Boolean reachability: ({0, 1}, 0, 1, or, and)
(= (b-or 0 0) 0) (= (b-or 0 1) 1) (= (b-or 1 0) 1) (= (b-or 1 1) 1)
(= (b-and 0 0) 0) (= (b-and 0 1) 0) (= (b-and 1 0) 0) (= (b-and 1 1) 1)
!(bind! &dom-bool (quote (0 1)))
!(bind! &c-bool (Carrier "BoolReach" &self (quote (("Zero" 0) ("One" 1) ("Plus" b-or) ("Mult" b-and)))))

; 2. Capped min-plus distance with infinity: ({0, 1, 2, 3, 4, Inf}, Inf, 0, min, add_cap4)
;    Faithful for all walks of total weight <= 3; saturates at 4.
(= (mp-min $x $y) (if (== $x Inf) $y (if (== $y Inf) $x (if (<= $x $y) $x $y))))
(= (mp-add $x $y) (if (or (== $x Inf) (== $y Inf)) Inf (let $s (+ $x $y) (if (> $s 4) 4 $s))))
!(bind! &dom-dist (quote (0 1 2 3 4 Inf)))
!(bind! &c-dist (Carrier "MinPlusCap4" &self (quote (("Zero" Inf) ("One" 0) ("Plus" mp-min) ("Mult" mp-add)))))

; 3. Saturated walk counts: ({0, 1, 2, 3, 4, 5}, 0, 1, add_cap5, mul_cap5)
;    Faithful for all counts <= 4; saturates at 5.
(= (sc-add $x $y) (let $s (+ $x $y) (if (> $s 5) 5 $s)))
(= (sc-mul $x $y) (let $p (* $x $y) (if (> $p 5) 5 $p)))
!(bind! &dom-cnt (quote (0 1 2 3 4 5)))
!(bind! &c-cnt (Carrier "CountCap5" &self (quote (("Zero" 0) ("One" 1) ("Plus" sc-add) ("Mult" sc-mul)))))

; 4. False-law control (BadDistrib): satisfies all 9 monoid + annihilator laws on {0,1,2,3},
;    but fails DistribL/DistribR: Mult(2, Plus(1, 1)) = 2 != 3 = Plus(Mult(2, 1), Mult(2, 1)).
(= (bd-add $x $y) (let $s (+ $x $y) (if (> $s 3) 3 $s)))
(= (bd-mul $x $y) (if (or (== $x 0) (== $y 0)) 0 (if (== $x 1) $y (if (== $y 1) $x 2))))
!(bind! &dom-bad (quote (0 1 2 3)))
!(bind! &c-bad (Carrier "BadDistrib" &self (quote (("Zero" 0) ("One" 1) ("Plus" bd-add) ("Mult" bd-mul)))))

; --- Shared 4-vertex directed multigraph specification ---
;   s --(e1:1, e2:1)--> a --(e3:1)--> t    (two parallel equal fast routes, dist 2)
;   s -----(e4:2)-----> b --(e5:1)--> t    (slower surviving alternative, dist 3)

!(bind! &nodes (quote (s a b t)))
!(bind! &spec-base (quote ((Spec e1 s a 1) (Spec e3 a t 1) (Spec e4 s b 2) (Spec e5 b t 1))))
!(bind! &spec-par  (quote ((Spec e1 s a 1) (Spec e2 s a 1) (Spec e3 a t 1) (Spec e4 s b 2) (Spec e5 b t 1))))
!(bind! &spec-l1   (quote ((Spec e1 s a 1) (Spec e2 s a 1) (Spec e4 s b 2))))
!(bind! &spec-l2   (quote ((Spec e3 a t 1) (Spec e5 b t 1))))

(= (as-bool $specs) (map-atom $specs (Spec $id $u $v $d) (Edge $id $u $v 1)))
(= (as-dist $specs) (map-atom $specs (Spec $id $u $v $d) (Edge $id $u $v $d)))
(= (as-cnt  $specs) (map-atom $specs (Spec $id $u $v $d) (Edge $id $u $v 1)))

(= (make-suite $ebase $epar $el1 $el2)
   (let* (($nodes &nodes)
          ($w1    (withdraw-edge e1 $epar))
          ($w3    (withdraw-edge e3 $epar))
          ($rev   (reverse-edges $epar)))
     (quote (
       (Bounded $nodes $ebase 2 s t)
       (Bounded $nodes $epar  2 s t)
       (Bounded $nodes $w1    2 s t)
       (Bounded $nodes $w3    2 s t)
       (Bounded $nodes $epar  1 s t)
       (Bounded $nodes $rev   2 s t)
       (Bounded $nodes $rev   2 t s)
       (Stages  $nodes ($el1 $el2) s t)
       (Stages  $nodes ($el2 $el1) s t)))))

; === DEMO ===
!(let* (($qb (make-suite (as-bool &spec-base) (as-bool &spec-par) (as-bool &spec-l1) (as-bool &spec-l2)))
        ($qd (make-suite (as-dist &spec-base) (as-dist &spec-par) (as-dist &spec-l1) (as-dist &spec-l2)))
        ($qc (make-suite (as-cnt  &spec-base) (as-cnt  &spec-par) (as-cnt  &spec-l1) (as-cnt  &spec-l2)))
        ((WalkBatch $sb $rb) (walk-fold &c-bool &dom-bool $qb))
        ((WalkBatch $sd $rd) (walk-fold &c-dist &dom-dist $qd))
        ((WalkBatch $sc $rc) (walk-fold &c-cnt  &dom-cnt  $qc))
        ; Independent tiny enumerator cross-check on parallel + withdraw-e3.
        ($ep-b (as-bool &spec-par)) ($ep-d (as-dist &spec-par)) ($ep-c (as-cnt &spec-par))
        ($eb-p (enum-bounded &c-bool $ep-b 2 s t))
        ($ed-p (enum-bounded &c-dist $ep-d 2 s t))
        ($ec-p (enum-bounded &c-cnt  $ep-c 2 s t))
        ($eb-w (enum-bounded &c-bool (withdraw-edge e3 $ep-b) 2 s t))
        ($ed-w (enum-bounded &c-dist (withdraw-edge e3 $ep-d) 2 s t))
        ($ec-w (enum-bounded &c-cnt  (withdraw-edge e3 $ep-c) 2 s t))
        ($eb-r (enum-bounded &c-bool (reverse-edges $ep-b) 2 s t))
        ($ed-r (enum-bounded &c-dist (reverse-edges $ep-d) 2 s t))
        ($ec-r (enum-bounded &c-cnt  (reverse-edges $ep-c) 2 s t))
        ; False-law refusal + concrete factored-vs-enumerated disagreement on BadDistrib.
        ($bad-edges (quote ((Edge e1 s a 1) (Edge e2 s a 1) (Edge e3 a t 2))))
        ((WalkRefused (ModelRefuted $_bt $_bc $blaw $benv $bl $br))
           (walk-fold &c-bad &dom-bad (quote ((Bounded (s a t) $bad-edges 2 s t)))))
        ($bad-enum (enum-bounded &c-bad $bad-edges 2 s t))
        ($bad-s1   (bd-add (bd-mul 1 1) (bd-mul 1 1)))
        ($bad-fold (bd-mul $bad-s1 2)))
   (WeightedPaths
     (BoolReach   $sb $rb)
     (MinPlusCap4 $sd $rd)
     (CountCap5   $sc $rc)
     (EnumCheck (Par $eb-p $ed-p $ec-p) (WithdrawE3 $eb-w $ed-w $ec-w) (RevST $eb-r $ed-r $ec-r))
     (FalseLaw $blaw $bl $br (FactorVsEnum $bad-fold $bad-enum))))
