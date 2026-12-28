; Retained conditional higher-order match over an indexed protocol step table:
;   - index 1: two duplicate (Leaf t) -> (Send 10) occurrences + (Node t t) -> (Split 3)
;   - index 2: (Leaf t) -> (Split 7) + Empty -> (Abort)
; Revealing the diagonal HO context $F (and index $idx) enables different
; constructor continuations (Deliver, Fork, Halted), preserves duplicate
; occurrences, distinguishes off-diagonal projections (Leaf left vs Leaf right),
; and triggers Fallback on nonmatch.
; Real distinctions exercised against pure up-front evaluation:
;   1. Aliasing: ($k, $F, $k) completes immediately when $F is revealed (since
;      matching $k against index 1/2 simultaneously binds $arg), whereas
;      distinct ($idx, $F, $arg) stays waiting on $arg.
;   2. Partial inputs: Abort and Fallback complete without ever supplying $arg;
;      Send and Split wait until $arg arrives.
;   3. Fallback vs strict: identical on matches, separated on nonmatches.

(step 1 (fn t (Leaf t))   (Send 10))
(step 1 (fn u (Leaf u))   (Send 10))
(step 1 (fn t (Node t t)) (Split 3))
(step 2 (fn t (Leaf t))   (Split 7))
(step 2 (fn t Empty)      (Abort))

(= (mk-leaf-l) (unify (fn x (fn y (ctx $k x y))) (fn i (fn j (Leaf i))) $k bad))
(= (mk-leaf-r) (unify (fn x (fn y (ctx $k x y))) (fn i (fn j (Leaf j))) $k bad))
(= (mk-node)   (unify (fn x (fn y (ctx $k x y))) (fn i (fn j (Node i j))) $k bad))
(= (mk-empty)  (unify (fn x (fn y (ctx $k x y))) (fn i (fn j Empty)) $k bad))
(= (mk-other)  (unify (fn x (fn y (ctx $k x y))) (fn i (fn j (Other i j))) $k bad))

; Pure fragment with Empty fallback.
(= (route-step $idx $F $arg)
   (case (match &self (step $idx (fn t (ctx $F t t)) $cmd) (Row $idx (ctx $F left right) $cmd))
     (((Row $i $obs (Send $v))  (Deliver $i $obs (+ $v $arg)))
      ((Row $i $obs (Split $v)) (Fork $i $obs (* $v $arg)))
      ((Row $i $obs (Abort))    (Halted $i $obs))
      (Empty                    (Fallback $idx (ctx $F left right))))))

; Same pure fragment without fallback (separates nonmatch behavior).
(= (route-strict $idx $F $arg)
   (let (Row $i $obs $cmd) (match &self (step $idx (fn t (ctx $F t t)) $cmd) (Row $idx (ctx $F left right) $cmd))
     (case $cmd
       (((Send $v)  (Deliver $i $obs (+ $v $arg)))
        ((Split $v) (Fork $i $obs (* $v $arg)))
        ((Abort)    (Halted $i $obs))))))

(= (reveal-staged $idx-v $f-v $arg-v)
   (let* (($h (search (route-step $idx $F $arg)))
          ($w0 (take $h 10))
          ($r1 (work:refine $h (quote (($F $f-v)))))
          ($w1 (take $h 10))
          ($r2 (work:refine $h (quote (($idx $idx-v)))))
          ($w2 (take $h 10))
          ($r3 (work:refine $h (quote (($arg $arg-v)))))
          ($w3 (take $h 10)))
     (Staged $w0 $r1 $w1 $r2 $w2 $r3 $w3)))

(= (reveal-partial $idx-v $f-v)
   (let* (($h (search (route-step $idx $F $arg)))
          ($w0 (take $h 10))
          ($r1 (work:refine $h (quote (($idx $idx-v) ($F $f-v)))))
          ($w1 (take $h 10)))
     (Partial $w0 $r1 $w1)))

; Testing for the absence of an answer instead of the absence of a match.
; In this protocol every matching command returns once its inputs arrive.
(= (route-finish $idx $F $arg)
   (case (route-strict $idx $F $arg)
      ((Empty (Fallback $idx (ctx $F left right))) ($r $r))))
(= (late-filter $route)
   (let* (($p (mk-node)) ($h (search ($route $idx $F $arg)))
          ($_ (take $h 10)) ($_ (work:refine $h (quote (($F $p)))))
          ($mid (take $h 10)) ($remove (work:refine $h (quote (($idx 2))))))
       (After $mid $remove (take $h 10))))

; The two indices are the possible worlds. At a supplied constructor
; each physical match contributes its own singleton support, even
; when another row of the table has an identical continuation.
!(import! &self census)
(= (indices-for $p)
    (match &self (step $idx (fn t (ctx $p t t)) $cmd) ($idx)))
(= (decisions $worlds $p)
    (census:survey $worlds (answers:values (collapse (indices-for $p)))
      (quote (Empty (AtLeast 2) Count))))

; --- SUMMARY ---
; 1. Constructor continuations, duplicate occurrence, off-diagonal projection,
;    index-switched continuation, partial-input Abort, and matching vs nonmatch Strict/Fallback.
!(Continuations
   (DupLeafLeft  (reveal-staged 1 (mk-leaf-l) 5))
   (DupLeafRight (reveal-staged 1 (mk-leaf-r) 5))
   (NodeSplit    (reveal-staged 1 (mk-node) 5))
   (Idx2Split    (reveal-staged 2 (mk-leaf-l) 5))
   (Idx2Abort    (reveal-partial 2 (mk-empty)))
   (NonmatchFB   (reveal-partial 1 (mk-empty)))
   (MatchStrict
     (let* (($p (mk-leaf-l))
            ($h (search (route-strict $idx $F $arg)))
            ($w0 (take $h 10))
            ($r1 (work:refine $h (quote (($idx 1) ($F $p) ($arg 5)))))
            ($w1 (take $h 10)))
       (StrictMatch $w0 $r1 $w1)))
   (NonmatchStrict
     (let* (($p (mk-empty))
            ($h (search (route-strict $idx $F $arg)))
            ($w0 (take $h 10))
            ($r1 (work:refine $h (quote (($idx 1) ($F $p)))))
            ($w1 (take $h 10)))
       (Strict $w0 $r1 $w1))))

; 2. Aliasing distinction on revealing only $F = leaf-left:
;    distinct ($idx, $arg) stays waiting on $arg (3 explicit Residual obligations);
;    aliased ($k, $k) completes immediately across both indices 1 and 2.
!(Aliasing
   (DistinctFOnly
     (let* (($p (mk-leaf-l))
            ($h (search (route-step $idx $F $arg)))
            ($_ (take $h 10))
            ($r1 (work:refine $h (quote (($F $p)))))
            ($w1 (take $h 10))
            ($obs (map-atom (work:obligations $h)
                    (Residual (Needs ($op $c $_slot)) (Then (Apply $ctor $head $_tail)) (Given))
                    (Obl $op $c $ctor $head)))
            ($r2 (work:refine $h (quote (($arg 5)))))
            ($w2 (take $h 10)))
       (Distinct $r1 $w1 $obs $r2 $w2)))
   (AliasedFOnly
     (let* (($p (mk-leaf-l))
            ($h (search (route-step $k $F $k)))
            ($_ (take $h 10))
            ($r1 (work:refine $h (quote (($F $p)))))
            ($w1 (take $h 10)))
       (Aliased $r1 $w1))))

; 3. Pure up-front comparison on the exact same inputs.
!(Upfront
   (DupLeafLeft    (let $p (mk-leaf-l) (answers:values (collapse (route-step 1 $p 5)))))
   (DupLeafRight   (let $p (mk-leaf-r) (answers:values (collapse (route-step 1 $p 5)))))
   (NodeSplit      (let $p (mk-node)   (answers:values (collapse (route-step 1 $p 5)))))
   (Idx2Split      (let $p (mk-leaf-l) (answers:values (collapse (route-step 2 $p 5)))))
   (Idx2Abort      (let $p (mk-empty)  (answers:values (collapse (route-step 2 $p 5)))))
   (NonmatchFB     (let $p (mk-empty)  (answers:values (collapse (route-step 1 $p 5)))))
   (MatchStrict    (let $p (mk-leaf-l) (answers:values (collapse (route-strict 1 $p 5)))))
   (NonmatchStrict (let $p (mk-empty)  (answers:values (collapse (route-strict 1 $p 5)))))
   ; AliasedFOnly keeps $k open, so take/search is used instead of closed answers:values.
   (AliasedFOnly   (let $p (mk-leaf-l) (take (search (route-step $k $p $k)) 10))))

; The node matched at index one, but before its argument arrived the
; caller told us the index is two. The two Empty tests now disagree.
!(Observation (AtMatch (late-filter route-step))
              (AtResult (late-filter route-finish))
              (Known (route-step 2 (mk-node) 5)))

!(Early (decisions (1 2) (mk-leaf-l))
        (decisions (1 2) (mk-node))
        (decisions (1) (mk-leaf-l))
        (decisions () (mk-leaf-l)))
