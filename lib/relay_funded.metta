!(import! &self pattern)

; A higher-order finite behavioural observer with independently replayable
; trace and closed-region certificates.
;
; A transition system STEP is a higher-order function from a closed state S to
; a tuple of labelled outgoing transitions ((Step ACT NEXT) ...).
; A target TARGET is a higher-order predicate from a closed state S to True
; or False. Environments are composed directly as transition functions via
; funded:combine, funded:guard, funded:grow, and funded:withdraw.
;
; Reports are self-contained certificates checked solely against the actual
; supplied transitions by funded:check and funded:check-within:
;   (Trace S0 (Step A1 S1) ...)          existential witness for May
;   (Closed S1 S2 ...)                   inductive closed region for MustNot
;   (Within D (Layer ...) ...)           depth-bounded closure for (MustNotWithin D)
;   (Paused (Visited ...) (Frontier ...)) budget exhaustion -> Undecided
;   (Malformed WHY)                      invalid input or malformed transitions
;
; Positive traces survive monotonic growth and are refuted when a used step is
; withdrawn. Closed and depth-bounded absence certificates survive withdrawal
; and are flagged (Stale (Escapes FROM ACT TO)) when growth enables an escape.
; A budget pause is never mistaken for an absence proof.

(= (funded:member $x $xs)
   (foldl-atom $xs False $yes $y (if $yes True (== $x $y))))

(= (funded:expr $x)
   (== (get-metatype $x) Expression))

(= (funded:kind $x)
   (if (funded:expr $x)
     (if (== $x ()) None
       (let $head (car-atom $x)
         (if (== (get-metatype $head) Symbol) $head None)))
     None))

(= (funded:shaped $x $head $size)
   (if (funded:expr $x)
     (if (== (size-atom $x) $size) (== (car-atom $x) $head) False)
     False))

(= (funded:nat $x)
   (if (== (get-metatype $x) Grounded)
     (if (== (get-type $x) (Typed Number))
       (if (== (% $x 1) 0) (>= $x 0) False)
       False)
     False))

(= (funded:bool $x)
   (if (== (get-metatype $x) Grounded)
     (if (== (get-type $x) (Typed Bool)) True False)
     False))

(= (funded:is-step $x)
   (if (funded:shaped $x Step 3) (pattern:closed $x) False))

(= (funded:valid-steps $xs)
   (if (funded:expr $xs)
     (foldl-atom $xs True $ok $item
       (if $ok (funded:is-step $item) False))
     False))

(= (funded:dedup $xs)
   (foldl-atom $xs () $acc $x
     (if (funded:member $x $acc) $acc (union-atom $acc (cons-atom $x ())))))

(= (funded:eval-target $target $s)
   (let $v ($target $s)
     (if (funded:bool $v) (Ok $v) (BadTarget $s $v))))

; ── Higher-order transition combinators ─────────────────────────────────────

(= (funded:env-solo) (fn s ()))

(= (funded:combine $s1 $s2)
   (fn s
     (let* (($a ($s1 s)) ($b ($s2 s)))
       (if (if (funded:valid-steps $a) (funded:valid-steps $b) False)
         (funded:dedup (union-atom $a $b))
         (BadSteps s)))))

(= (funded:compose-all $fns)
   (foldl-atom $fns (funded:env-solo) $acc $f (funded:combine $acc $f)))

(= (funded:guard $allow $step)
   (fn s
     (let $outs ($step s)
       (if (funded:valid-steps $outs)
         (filter-atom $outs $tr
           (let (Step $act $next) $tr (== ((($allow s) $act) $next) True)))
         $outs))))

(= (funded:grow $step $extra) (funded:combine $step $extra))

(= (funded:withdraw $step $forbid)
   (funded:guard (fn s (fn a (fn n (== ((($forbid s) a) n) False)))) $step))

(= (funded:without-act $step $act)
   (funded:withdraw $step (fn s (fn a (fn n (== a $act))))))

; Lift a finite tuple of (Edge FROM ACT TO) rules into a transition function.
(= (funded:valid-edge $e)
   (if (funded:shaped $e Edge 4) (pattern:closed $e) False))

(= (funded:from-rules $rules)
   (fn s
     (if (if (funded:expr $rules)
           (foldl-atom $rules True $ok $e (if $ok (funded:valid-edge $e) False))
           False)
       (funded:dedup
         (foldl-atom $rules () $acc $e
           (let (Edge $from $act $to) $e
             (if (== $from s) (union-atom $acc ((Step $act $to))) $acc))))
       (BadRules $rules))))

; Higher-order spy wrapper notifying $note on every state queried.
(= (funded:logged $step $note)
   (fn s (let $_ ($note s) ($step s))))

; ── Node and state helpers ──────────────────────────────────────────────────

(= (funded:has-node $nodes $state)
   (foldl-atom $nodes False $yes $node
     (if $yes True (== (index-atom $node 1) $state))))

(= (funded:node-states $nodes)
   (map-atom $nodes $node (index-atom $node 1)))

(= (funded:trace-extend $trace $step)
   (union-atom $trace (cons-atom $step ())))

(= (funded:make-paused $visited $frontier)
   (let* (($v (cons-atom Visited $visited)) ($f (cons-atom Frontier $frontier)))
     (Paused $v $f)))

; ── Unbounded finite BFS observer ───────────────────────────────────────────

(= (funded:expand-node $step $target $node $visited $rest-queue)
   (let (Node $s $trace) $node
     (let $outs ($step $s)
       (if (not (funded:valid-steps $outs))
         (Err (Malformed (BadTransitions $s $outs)))
         (foldl-atom $outs (Expanded $visited $rest-queue) $acc $tr
           (case $acc
             (((Expanded $v $q)
                (let (Step $act $next) $tr
                  (if (funded:has-node $v $next)
                    (Expanded $v $q)
                    (let $next-trace (funded:trace-extend $trace $tr)
                      (case (funded:eval-target $target $next)
                        (((Ok True) (Hit $next-trace))
                         ((Ok False)
                            (let $item (Node $next $next-trace)
                              (Expanded (union-atom $v (cons-atom $item ()))
                                        (union-atom $q (cons-atom $item ())))))
                         ($bad (Err (Malformed $bad)))))))))
              ($done $done))))))))

(= (funded:bfs $step $target $visited $frontier $budget)
   (if (== $frontier ())
     (cons-atom Closed (funded:node-states $visited))
     (if (== $budget 0)
       (funded:make-paused $visited $frontier)
       (let* (($node (car-atom $frontier)) ($rest (cdr-atom $frontier)))
         (case (funded:expand-node $step $target $node $visited $rest)
           (((Hit $trace) $trace)
            ((Err $err) $err)
            ((Expanded $v2 $q2) (funded:bfs $step $target $v2 $q2 (- $budget 1)))))))))

(= (funded:observe $step $start $target $budget)
   (if (not (pattern:closed $start))
     (Malformed (UnboundStart $start))
     (if (not (funded:nat $budget))
       (Malformed (Budget $budget))
       (case (funded:eval-target $target $start)
         (((Ok True) (Trace $start))
          ((Ok False)
             (let $root ((Node $start (Trace $start)))
               (funded:bfs $step $target $root $root $budget)))
          ($bad (Malformed $bad)))))))

; ── Depth-bounded BFS observer (distinguishes depth horizon vs budget pause) ─

(= (funded:bfs-level $step $target $depth $d $layers $visited $current $next-level $budget)
   (if (== $current ())
     (if (== $next-level ())
       (cons-atom Closed (funded:node-states $visited))
       (let* (($new-layer (cons-atom Layer (funded:node-states $next-level)))
              ($layers2 (union-atom $layers (cons-atom $new-layer ())))
              ($d2 (+ $d 1)))
         (if (== $d2 $depth)
           (cons-atom Within (cons-atom $depth $layers2))
           (funded:bfs-level $step $target $depth $d2 $layers2 $visited $next-level () $budget))))
     (if (== $budget 0)
       (funded:make-paused $visited (union-atom $current $next-level))
       (let* (($node (car-atom $current)) ($rest (cdr-atom $current)))
         (case (funded:expand-node $step $target $node $visited $next-level)
           (((Hit $trace) $trace)
            ((Err $err) $err)
            ((Expanded $v2 $n2)
               (funded:bfs-level $step $target $depth $d $layers $v2 $rest $n2 (- $budget 1)))))))))

(= (funded:observe-within $step $start $target $depth $budget)
   (if (not (pattern:closed $start))
     (Malformed (UnboundStart $start))
     (if (not (funded:nat $depth))
       (Malformed (Depth $depth))
       (if (not (funded:nat $budget))
         (Malformed (Budget $budget))
         (case (funded:eval-target $target $start)
           (((Ok True) (Trace $start))
            ((Ok False)
               (if (== $depth 0)
                 (Within 0 (Layer $start))
                 (let* (($root ((Node $start (Trace $start))))
                        ($layers ((Layer $start))))
                   (funded:bfs-level $step $target $depth 0 $layers $root $root () $budget))))
            ($bad (Malformed $bad))))))))

; ── Independent replay & certificate verification ───────────────────────────

; Replay a trace against $step only, returning (Reached LAST) or (Rejected WHY).
(= (funded:replay-trace $step $start $items)
   (if (not (funded:expr $items))
     (Rejected (Malformed $items))
     (if (== $items ())
       (Rejected EmptyTrace)
       (if (not (== (car-atom $items) $start))
         (Rejected (MissesStart $start))
         (foldl-atom (cdr-atom $items) (Reached $start) $acc $item
           (case $acc
             (((Reached $cur)
                (if (not (funded:is-step $item))
                  (Rejected (Malformed $item))
                  (let* (((Step $act $next) $item) ($outs ($step $cur)))
                    (if (not (funded:valid-steps $outs))
                      (Rejected (BadTransitions $cur))
                      (if (funded:member $item $outs)
                        (Reached $next)
                        (Rejected (NoStep $cur $act $next)))))))
              ($err $err))))))))

(= (funded:check-trace $step $start $target $items)
   (case (funded:replay-trace $step $start $items)
     (((Reached $last)
        (case (funded:eval-target $target $last)
          (((Ok True) May)
           ((Ok False) (Rejected (TargetNotMet $last)))
           ($bad (Rejected $bad)))))
      ($err $err))))

(= (funded:first-duplicate $xs)
   (foldl-atom $xs (Seen ()) $acc $x
     (case $acc
       (((Seen $seen)
          (if (funded:member $x $seen) (Dup $x)
            (Seen (union-atom $seen (cons-atom $x ())))))
        ($dup $dup)))))

(= (funded:check-all-safe $target $states)
   (foldl-atom $states Ok $acc $s
     (if (== $acc Ok)
       (case (funded:eval-target $target $s)
         (((Ok True) (Rejected (ContainsTarget $s)))
          ((Ok False) Ok)
          ($bad (Rejected $bad))))
       $acc)))

(= (funded:check-closed $step $start $target $region)
   (if (not (funded:expr $region))
     (Rejected (Malformed $region))
     (if (== $region ())
       (Rejected EmptyRegion)
       (case (funded:first-duplicate $region)
         (((Dup $x) (Rejected (Duplicate $x)))
          ((Seen $all)
             (if (not (funded:member $start $region))
               (Rejected (MissesStart $start))
               (let $safe (funded:check-all-safe $target $region)
                 (if (not (== $safe Ok))
                   $safe
                   (let $verdict
                        (foldl-atom $region Ok $acc $s
                          (if (== $acc Ok)
                            (let $outs ($step $s)
                              (if (not (funded:valid-steps $outs))
                                (Rejected (BadTransitions $s))
                                (foldl-atom $outs Ok $ok $tr
                                  (if (== $ok Ok)
                                    (let (Step $act $next) $tr
                                      (if (funded:member $next $region)
                                        Ok
                                        (Stale (Escapes $s $act $next))))
                                    $ok))))
                            $acc))
                     (if (== $verdict Ok) MustNot $verdict)))))))))))

(= (funded:valid-layer $l)
   (if (funded:expr $l)
     (if (== $l ()) False (== (car-atom $l) Layer))
     False))

(= (funded:check-layer-at $step $bound $layers $d $so-far)
   (let* (($layer (cdr-atom (index-atom $layers $d)))
          ($allowed (union-atom $so-far (cdr-atom (index-atom $layers (+ $d 1))))))
     (foldl-atom $layer Ok $acc $s
       (if (== $acc Ok)
         (let $outs ($step $s)
           (if (not (funded:valid-steps $outs))
             (Rejected (BadTransitions $s))
             (foldl-atom $outs Ok $ok $tr
               (if (== $ok Ok)
                 (let (Step $act $next) $tr
                   (if (funded:member $next $allowed)
                     Ok
                     (Stale (Escapes $s $act $next))))
                 $ok))))
         $acc))))

(= (funded:check-layers $step $start $target $body)
   (if (not (funded:expr $body))
     (Rejected (Malformed $body))
     (if (< (size-atom $body) 2)
       (Rejected (Malformed $body))
       (let* (($bound (car-atom $body)) ($layers (cdr-atom $body)))
         (if (not (funded:nat $bound))
           (Rejected (Malformed (Bound $bound)))
           (if (not (== (size-atom $layers) (+ $bound 1)))
             (Rejected (Malformed (LayerCount (size-atom $layers) (+ $bound 1))))
             (if (not (foldl-atom $layers True $ok $l (if $ok (funded:valid-layer $l) False)))
               (Rejected (Malformed Layers))
               (let $l0 (cdr-atom (index-atom $layers 0))
                 (if (not (funded:member $start $l0))
                   (Rejected (MissesStart $start))
                   (let $safe
                        (foldl-atom $layers Ok $acc $l
                          (if (== $acc Ok) (funded:check-all-safe $target (cdr-atom $l)) $acc))
                     (if (not (== $safe Ok))
                       $safe
                       (let $res
                            (foldl-atom (range-atom 0 $bound) (Acc Ok ()) $state $d
                              (case $state
                                (((Acc Ok $prev)
                                   (let* (($so-far (union-atom $prev (cdr-atom (index-atom $layers $d))))
                                          ($v (funded:check-layer-at $step $bound $layers $d $so-far)))
                                     (Acc $v $so-far)))
                                 ($failed $failed))))
                         (case $res
                           (((Acc Ok $all) (MustNotWithin $bound))
                            ((Acc $err $all) $err)))))))))))))))

(= (funded:valid-node $n)
   (if (funded:shaped $n Node 3)
     (let (Node $s $tr) $n (== (funded:kind $tr) Trace))
     False))

(= (funded:valid-paused $start $report)
   (if (funded:shaped $report Paused 3)
     (let* (($v (index-atom $report 1)) ($f (index-atom $report 2)))
       (if (if (== (funded:kind $v) Visited) (== (funded:kind $f) Frontier) False)
         (let* (($vis (cdr-atom $v)) ($frt (cdr-atom $f)))
           (if (if (not (== $vis ())) (not (== $frt ())) False)
             (if (if (foldl-atom $vis True $ok $n (if $ok (funded:valid-node $n) False))
                   (foldl-atom $frt True $ok $n (if $ok (funded:valid-node $n) False))
                   False)
               (== (car-atom $vis) (Node $start (Trace $start)))
               False)
             False))
         False))
     False))

(= (funded:check $step $start $target $report)
   (if (not (pattern:closed $start))
     (Rejected (UnboundStart $start))
     (if (not (pattern:closed $report))
       (Rejected (UnboundReport $report))
       (case (funded:kind $report)
         ((Trace (funded:check-trace $step $start $target (cdr-atom $report)))
          (Closed (funded:check-closed $step $start $target (cdr-atom $report)))
          (Within (funded:check-layers $step $start $target (cdr-atom $report)))
          (Paused (if (funded:valid-paused $start $report) Undecided (Rejected (Malformed $report))))
          ($other (Rejected NoReport)))))))

(= (funded:check-within $step $start $target $bound $report)
   (if (not (funded:nat $bound))
     (Rejected (Malformed (Bound $bound)))
     (let $v (funded:check $step $start $target $report)
       (case $v
         ((MustNot (MustNotWithin $bound))
          ((MustNotWithin $d)
             (if (>= $d $bound) (MustNotWithin $bound) (Rejected (ShortBound $d $bound))))
          (May
             (let $len (- (size-atom (cdr-atom $report)) 1)
               (if (<= $len $bound) May (Rejected (BeyondBound $len $bound)))))
          ($other $other))))))

; ── Resuming across budget pauses, growth, and withdrawal ───────────────────

(= (funded:node-valid-under $step $start $node)
   (let (Node $s $tr) $node
     (case (funded:replay-trace $step $start (cdr-atom $tr))
       (((Reached $last) (== $last $s))
        ($err False)))))

(= (funded:needs-reopen $step $visited $node)
   (let* (((Node $s $tr) $node) ($outs ($step $s)))
     (if (not (funded:valid-steps $outs))
       True
       (foldl-atom $outs False $yes $e
         (if $yes True (let (Step $a $n) $e (not (funded:has-node $visited $n))))))))

(= (funded:resume-paused $step $target $report $budget)
   (let* (($vis (cdr-atom (index-atom $report 1)))
          ($frt (cdr-atom (index-atom $report 2))))
     (if (== $vis ())
       (Malformed $report)
       (let* (($start (index-atom (car-atom $vis) 1))
              ($kept (filter-atom $vis $n (funded:node-valid-under $step $start $n))))
         (if (== $kept ())
           (funded:observe $step $start $target $budget)
           (let $hit (foldl-atom $kept None $acc $n
                       (if (== $acc None)
                         (let (Node $s $tr) $n
                           (case (funded:eval-target $target $s)
                             (((Ok True) (Hit $tr))
                              ((Ok False) None)
                              ($bad (Err (Malformed $bad))))))
                         $acc))
             (case $hit
               (((Hit $tr) $tr)
                ((Err $err) $err)
                (None
                  (let $open
                       (foldl-atom $kept () $q $n
                         (if (if (funded:has-node $frt (index-atom $n 1))
                               True
                               (funded:needs-reopen $step $kept $n))
                           (union-atom $q (cons-atom $n ()))
                           $q))
                    (funded:bfs $step $target $kept $open $budget)))))))))))

(= (funded:resume $step $start $target $report $budget)
   (if (not (funded:nat $budget))
     (Malformed (Budget $budget))
     (if (not (pattern:closed $start))
       (Malformed (UnboundStart $start))
       (if (not (pattern:closed $report))
         (Malformed (UnboundReport $report))
         (case (funded:kind $report)
           ((Paused
              (if (funded:valid-paused $start $report)
                (funded:resume-paused $step $target $report $budget)
                (Malformed $report)))
            (Trace
              (if (== (funded:check $step $start $target $report) May)
                $report (funded:observe $step $start $target $budget)))
            (Closed
              (if (== (funded:check $step $start $target $report) MustNot)
                $report (funded:observe $step $start $target $budget)))
            (Within (funded:observe $step $start $target $budget))
            ($other (Malformed $report))))))))

; ── Opt-in funded-race domain constructors (parameterized, not hardcoded) ───

(= (funded:race-start $purse)
   (Race (Purse $purse) (Unlocked False) (Burned False) (Loans 0)))

(= (funded:is-burned)
   (fn s (if (funded:shaped s Race 5) (== (index-atom s 3) (Burned True)) False)))

(= (funded:is-unlocked)
   (fn s (if (funded:shaped s Race 5) (== (index-atom s 2) (Unlocked True)) False)))

(= (funded:purse-of $s)
   (if (funded:shaped $s Race 5) (index-atom (index-atom $s 1) 1) None))

(= (funded:valid-race-state $s)
   (if (if (funded:shaped $s Race 5) (pattern:closed $s) False)
     (case $s
       (((Race (Purse $p) (Unlocked $u) (Burned $b) (Loans $l))
          (if (funded:nat $p)
            (if (funded:bool $u)
              (if (funded:bool $b) (funded:nat $l) False)
              False)
            False))
        ($other False)))
     False))

(= (funded:actor $unlock-cost $burn-cost)
   (fn s
     (if (funded:valid-race-state s)
       (case s
         (((Race (Purse $p) (Unlocked $u) (Burned $b) (Loans $l))
            (if $b ()
              (let* (($u-step (if (if (not $u) (>= $p $unlock-cost) False)
                                ((Step unlock (Race (Purse (- $p $unlock-cost)) (Unlocked True) (Burned False) (Loans $l))))
                                ()))
                     ($b-step (if (>= $p $burn-cost)
                                ((Step burn (Race (Purse (- $p $burn-cost)) (Unlocked $u) (Burned True) (Loans $l))))
                                ())))
                (union-atom $u-step $b-step))))
          ($other ())))
       ())))

(= (funded:env-lender $amount $max-loans)
   (fn s
     (if (funded:valid-race-state s)
       (case s
         (((Race (Purse $p) (Unlocked $u) (Burned $b) (Loans $l))
            (if $b ()
              (let $allowed (if (== $max-loans Unlimited) True (< $l $max-loans))
                (if $allowed
                  ((Step lend (Race (Purse (+ $p $amount)) (Unlocked $u) (Burned False) (Loans (+ $l 1)))))
                  ()))))
          ($other ())))
       ())))

(= (funded:race-solo $unlock-cost $burn-cost)
   (funded:combine (funded:actor $unlock-cost $burn-cost) (funded:env-solo)))

(= (funded:race-with-lender $unlock-cost $burn-cost $amount $max-loans)
   (funded:combine (funded:actor $unlock-cost $burn-cost) (funded:env-lender $amount $max-loans)))

(= (funded:race-guarded-lender $unlock-cost $burn-cost $amount $max-loans $allow)
   (funded:combine (funded:actor $unlock-cost $burn-cost)
                   (funded:guard $allow (funded:env-lender $amount $max-loans))))
