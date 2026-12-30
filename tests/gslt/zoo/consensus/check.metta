; Run from the repository root with --lang petta or he and --profile extended.
; A reachable claim carries the actual path. Recheck the conflict at
; every corner. An incomplete search is a failure even on a safe corner.
!(import! &self "../../../../lib/tcalc_gslt_modal.metta")
!(import! &self (library system))

(= (delivery:base) "examples/Voting.module")
(= (delivery:room) "tests/gslt/zoo/consensus/Delivery.module")
(= (delivery:start)
   ("Pool" ("Ballot" ("Alice")) ("Ballot" ("Bob")) ("Ballot" ("Carol"))
           ("Pending" ("Alice")) ("Pending" ("Bob"))))

(= (delivery:fail $why)
   (let $_ (println! (FAIL $why)) (system:exit 1)))
(= (delivery:one $where $results)
   (case $results
     ((($result) $result)
      ($other (delivery:fail (expected-one $where (size-atom $other)))))))

(= (delivery:compile $file $name)
   (case (delivery:one $name (collapse (gslt:compile-inferences $file $name LNil)))
     (((Compiled $rules $equations $p) $p)
      ($bad (delivery:fail (compile $name $bad))))))

(= (delivery:count LNil $n $clash) (frontier $n $clash))
(= (delivery:count (LCons (reached (prove "Net" $start ~>* $target $route)) $tail) $n $clash)
   (case $target
     ((("Pool" ("Conflict"))
        (case $clash
          ((absent (delivery:count $tail (+ $n 1) (found $route)))
           ($_ (delivery:fail duplicate-terminal)))))
      ($_ (delivery:count $tail (+ $n 1) $clash)))))

(= (delivery:states $p $name $start)
   (let* (($all (delivery:one $name
                  (collapse (gslt:run-stage-goal $p (reachable "Net" $start) "budget=1500000"))))
          ($rows (gslt:reverse (gslt:tuple-list $all))))
     (case $rows
       (((LCons (reachable complete $_) $states) $states)
        ($_ (delivery:fail ($name incomplete)))))))

(= (delivery:search $p $name $expected)
   (let* (($states (delivery:states $p $name (delivery:start)))
          ((frontier $n $clash) (delivery:one $name (collapse (delivery:count $states 0 absent)))))
     (if (== $n $expected) $clash (delivery:fail ($name states $n expected $expected)))))

(= (delivery:replay $p $name $route $expected)
   (delivery:recheck $p $name (prove "Net" (delivery:start) ~>* ("Pool" ("Conflict")) $route) $expected))

(= (delivery:recheck $p $name $claim $expected)
   (let $reply
       (delivery:one $name (collapse (gslt:run-stage-goal $p (check-proof $claim) "budget=1500000")))
     (case $reply
       ((((proof $status $_))
          (if (== $expected $status) $status (delivery:fail ($name replay $status expected $expected))))
        ($_ (delivery:fail ($name malformed-replay)))))))

(= (delivery:corner $file $name $n $route)
   (let* (($p (delivery:compile $file $name))
          ($clash (delivery:search $p $name $n))
          ($replay (delivery:replay $p $name $route invalid-witness)))
     (case $clash
       ((absent ($name $n safe $replay))
        ($_ (delivery:fail ($name conflicting-decisions)))))))

(= (delivery:run)
   (let* (($p (delivery:compile (delivery:room) "RetryCopies"))
          ((found $path) (delivery:search $p "RetryCopies" 112))
          ($ok (delivery:replay $p "RetryCopies" $path checked))
          ($base (delivery:corner (delivery:base) "HonestVoting" 69 $path))
          ($a (delivery:corner (delivery:room) "SingleSigners" 69 $path))
          ($b (delivery:corner (delivery:room) "SingleCopies" 69 $path))
          ($c (delivery:corner (delivery:room) "RetrySigners" 69 $path)))
     (decisions $base $a $b $c ("RetryCopies" 112 split $ok))))

!(delivery:one four-corners (collapse (delivery:run)))

; The same workers may finish in either order. The extra atom lets one
; correction race either worker, between reading and publishing.
(= (reply:jobs)
   ("Pool" ("Head" ("Initial") ("Free")) ("Edit")
           ("Vote" ("Alice") ("Red")) ("Vote" ("Bob") ("Blue"))))

; Keep enough evidence to distinguish two mistakes in a single state
; from two witnesses in different possible futures.
(= (reply:inspect LNil $stale $n) (published $stale (> $n 1)))
(= (reply:inspect (LCons $item $xs) $stale $n)
   (case $item
     ((("Sent" $who $answer $seen $now)
        (reply:inspect $xs (or $stale (unify $seen $now False True)) (+ $n 1)))
      ($_ (reply:inspect $xs $stale $n)))))

(= (reply:scan LNil $n $late $twice $both) (runs $n $late $twice $both))
(= (reply:scan (LCons (reached (prove "Net" $s ~>* $t $path)) $rest) $n $late $twice $both)
   (let (published $stale $repeat) (reply:inspect (gslt:tuple-list $t) False 0)
     (reply:scan $rest (+ $n 1) (or $late $stale) (or $twice $repeat)
                 (or $both (and $stale $repeat)))))

(= (reply:corner $name $expected)
   (let* (($p (delivery:compile "tests/gslt/zoo/consensus/Reply.module" $name))
          ($states (delivery:states $p $name (reply:jobs)))
          ($got (delivery:one $name (collapse (reply:scan $states 0 False False False)))))
     (if (== $got $expected) ($name $got)
         (delivery:fail ($name $got expected $expected)))))

(= (reply:run)
   (let* (($a (reply:corner "CurrentOnce"  (runs 29 False False False)))
          ($b (reply:corner "LateOnce"     (runs 35 True False False)))
          ($c (reply:corner "CurrentAgain" (runs 31 False True False)))
          ($d (reply:corner "LateAgain"    (runs 39 True True True))))
      (replies $a $b $c $d)))

!(delivery:one reply-slots (collapse (reply:run)))

; A draft read before two corrections can look current again. Find its
; actual proof and ask the other three protocols to check the same claim.
(= (revision:start)
   ("Pool" ("Head" ("Initial") ("Free")) ("Now" ("Initial") ("Red"))
           ("Edit") ("Edit") ("Vote" ("Alice") ("Red")) ("Vote" ("Bob") ("Blue"))))

(= (revision:first LNil) (delivery:fail no-stale-witness))
(= (revision:first (LCons (reached (prove "Net" $s ~>* $t $path)) $more))
   (let (published $stale $_) (reply:inspect (gslt:tuple-list $t) False 0)
     (if $stale (prove "Net" $s ~>* $t $path) (revision:first $more))))

(= (revision:program $name)
   (delivery:compile "tests/gslt/zoo/consensus/Revision.module" $name))
(= (revision:run $p $name $count $stale)
   (let* (($states (delivery:states $p $name (revision:start)))
          ($got (delivery:one $name (collapse (reply:scan $states 0 False False False)))))
     (if (== $got (runs $count $stale False False)) $states
         (delivery:fail ($name $got expected $count $stale)))))

(= (revision:reject $name $n $proof)
   (let* (($p (revision:program $name))
          ($_ (revision:run $p $name $n False))
          ($status (delivery:recheck $p $name $proof invalid-witness)))
     ($name $n $status)))

(= (revision:square)
   (let* (($p (revision:program "TextUndo"))
          ($states (revision:run $p "TextUndo" 77 True))
          ($proof (delivery:one stale-proof (collapse (revision:first $states))))
          ($ok (delivery:recheck $p "TextUndo" $proof checked))
          ($a (revision:reject "StrictChange" 29 $proof))
          ($b (revision:reject "StrictUndo" 69 $proof))
          ($c (revision:reject "TextChange" 29 $proof)))
      (revisions $a $b $c ("TextUndo" 77 stale $ok))))

!(delivery:one revisions (collapse (revision:square)))
