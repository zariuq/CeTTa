; Comprehensive verification of `langdef/basis/Cursor.module` and
; `langdef/basis/Zipper.module` mirroring the proved Lean specifications:
;   1. `PollingOf`: exact poll counts, `First` cut + residual without touching
;      diverging/faulting tail, `All` exhaustion, `no_false_absence` on fault,
;      and `ExchangedPolling` flip + `basis:same-theory` rejection.
;   2. `PollingOccurrencesOf`: counted key expansion `(key, ordinal)`, zero-count
;      bucket emits nothing, `First` takes 2 polls + retains bucket tail, and
;      invalidation stays invalidation.
;   3. `PollingProductOf`: lazy Cartesian pairs (`n + |xs|*m` polls), `First`
;      without draining either factor, `right_fault` stops immediately, and
;      `empty_right_iff` preserves left fault even when right is empty.
;   4. `SpacePlanOf`: `BagLaws` vs `LogLaws`, `OrderedMapPlan(MapReplace)` in-place
;      order preservation vs `UnorderedMapPlan` erase-then-append, `MapRefuse`,
;      swap-erase vs log-erase, and `BagLaws` rejecting `OrderedMapPlan`.
;   5. `TrieZipperOf` & `TriePollingOf`: `ascend_descend_roundtrip`, `rebuild`,
;      `focus_lookup`, `focusAt` vs `continueAt` openings, `2*nodes` polls, and
;      unsorted duplicate-edge negative control (`uniqueness_matters`).
;   6. `TrieGapOf`: `seekChild`, negative gap `[lo, hi)`, `phantom` insertion
;      rejected even while positive child read still holds, outside insertion valid.
;   7. `ProductPolicyOf` (`Tuples` vs `Prefixes`) & `ProductMeasureOf`: affine
;      associativity, parallel law, and zero-ends discarding suffix overflow.
;   8. `AtomZipperOf`: descend/ascend round-trip, rebuild, lens get-put/put-get/
;      put-put, and out-of-bounds empty.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "Cur"     petta "tests/langdef/basis/CursorZipperPrograms.module" "CursorLang" LNil))
!(gslt:define &self (gslt:to-metta "ExPoll"  petta "tests/langdef/basis/CursorZipperPrograms.module" "ExchangedPolling" LNil))
!(gslt:define &self (gslt:to-metta "Zip"     petta "tests/langdef/basis/CursorZipperPrograms.module" "ZipperTuplesLang" LNil))
!(gslt:define &self (gslt:to-metta "ZipPref" petta "tests/langdef/basis/CursorZipperPrograms.module" "ZipperPrefixesLang" LNil))

!(bind! &czpass (new-state 0))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &czpass (+ (get-state &czpass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (is-diff? $res)
   (case $res
     (((Difference $_r $_d) True)
      ($_ False))))

; ---- Helpers for unary Nats, lists, tries, and atoms ------------------------
(= (pnat $n) (if (== $n 0) ("PZero") ("PSucc" (pnat (- $n 1)))))
(= (znat $n) (if (== $n 0) ("ZZ") ("ZS" (znat (- $n 1)))))
(= (mnat $n) (if (== $n 0) ("MZ") ("MS" (mnat (- $n 1)))))
(= (aidx $n) (if (== $n 0) ("IZero") ("ISucc" (aidx (- $n 1)))))
(= (ppos $n) (if (== $n 0) ("PosZero") ("PosNext" (ppos (- $n 1)))))

(= (ilist ()) ("INil"))
(= (ilist $xs) (let ($h $t) (decons-atom $xs) ("ICons" $h (ilist $t))))
(= (olist ()) ("ONil"))
(= (olist $xs) (let ($h $t) (decons-atom $xs) ("OCons" $h (olist $t))))
(= (plist ()) ("PNil"))
(= (plist $xs) (let ($h $t) (decons-atom $xs) ("PCons" $h (plist $t))))
(= (rlist ()) ("RNil"))
(= (rlist $xs) (let ($h $t) (decons-atom $xs) ("RCons" $h (rlist $t))))
(= (tpath ()) ("PathNil"))
(= (tpath $xs) (let ($h $t) (decons-atom $xs) ("PathCons" $h (tpath $t))))
(= (apath ()) ("APNil"))
(= (apath $xs) (let ($h $t) (decons-atom $xs) ("APCons" (aidx $h) (apath $t))))
(= (alist ()) ("ANil"))
(= (alist $xs) (let ($h $t) (decons-atom $xs) ("ACons" $h (alist $t))))

; ---- Wire open judgments for `CursorLang` and `ExchangedPolling` ------------
; Stream states are encoded as lists of step tags, WITH an instrumented counter
; `&left-polls` / `&right-polls` proving every `reads`/`occReads`/`prodReads`
; invokes the provider AT MOST ONCE per reported poll (zero double-poll replay!),
; plus one-shot stateful sources (`fade`, `fault-item`, `end-item`).
!(bind! &left-polls  (new-state 0))
!(bind! &right-polls (new-state 0))
(= (reset-polls) (let* (($_1 (change-state! &left-polls 0)) ($_2 (change-state! &right-polls 0))) True))
(= (bump-left)  (let $n (+ 1 (get-state &left-polls))  (let $_ (change-state! &left-polls $n)  $n)))
(= (bump-right) (let $n (+ 1 (get-state &right-polls)) (let $_ (change-state! &right-polls $n) $n)))

(= (step-left-raw () $n) ("pull" ("Exhausted") ()))
(= (step-left-raw fade $n)
   (if (== $n 1) ("pull" ("ItemReply" first) after) ("pull" ("Failed" ("Invalidated")) stale)))
(= (step-left-raw fault-item $n)
   (if (== $n 1) ("pull" ("Failed" ("Capacity")) stopped) ("pull" ("ItemReply" invented) ())))
(= (step-left-raw end-item $n)
   (if (== $n 1) ("pull" ("Exhausted") ()) ("pull" ("ItemReply" invented) ())))
(= (step-left-raw $xs $n)
   (let ($h $t) (decons-atom $xs)
     (case $h
       ((prog      ("pull" ("Progress") $t))
        ((item $x) ("pull" ("ItemReply" $x) $t))
        ((fail $e) ("pull" ("Failed" ($e)) $t))
        (boom      (let $_ (println! (FAIL_POLLED_UNREACHABLE_TAIL)) (system:exit 1)))))))

(= (step-left $s) (step-left-raw $s (bump-left)))

(= (step-right-raw () $n) ("pullRight" ("RExhausted") ()))
(= (step-right-raw $xs $n)
   (let ($h $t) (decons-atom $xs)
     (case $h
       ((prog      ("pullRight" ("RProgress") $t))
        ((item $y) ("pullRight" ("RItemReply" $y) $t))
        ((fail $e) ("pullRight" ("RFailed" ($e)) $t))
        (boom      (let $_ (println! (FAIL_POLLED_UNREACHABLE_RIGHT_TAIL)) (system:exit 1)))))))

(= (step-right $s) (step-right-raw $s (bump-right)))

(= (snap-count k0) (pnat 0))
(= (snap-count k1) (pnat 2))
(= (snap-count k2) (pnat 1))

(= (kv-key (kv $k $_v)) $k)

!(gslt:define &self
   (Beside 5
     (LCons "(= (Cur:pull $s) (step-left $s))"
     (LCons "(= (ExPoll:pull $s) (step-left $s))"
     (LCons "(= (Cur:keyCount $k) (snap-count $k))"
     (LCons "(= (Cur:pullRight $s) (step-right $s))"
     (LCons "(= (Cur:rowKey $r) (kv-key $r))"
            LNil)))))))

; Wire `Zip:byteLt` on integer byte labels.
!(gslt:define &self
   (Beside 1
     (LCons "(= (Zip:byteLt $a $b) (if (< $a $b) True (empty)))"
            LNil)))

; ---- Part 1: `Cursor.PollingOf` & `CursorObservations` ----------------------
!(let* (($s-two    (prog (item a) prog (item b)))
        ($s-cut    (prog (item a) boom))
        ($s-empty  (prog))
        ($s-fault  (prog (fail "Invalidated")))
        ($s-part   ((item a) (fail "Capacity")))
        ($_01 (check-eq poll-all-two
                (collapse (Cur:reads ("All") $s-two))
                (("reads" (pnat 5) (ilist (a b)) ("ExhaustedStop") ()))))
        ($_02 (check-eq poll-complete-bag
                (collapse (Cur:completeBag $s-two))
                ((ilist (a b)))))
        ($_03 (check-eq poll-first-cuts-without-tail
                (collapse (Cur:reads ("First") $s-cut))
                (("reads" (pnat 2) (ilist (a)) ("CutStop") (boom)))))
        ($_04 (check-eq poll-first-answer-residual
                (collapse (Cur:firstAnswer $s-cut))
                (("firstAnswer" a (boom)))))
        ($_05 (check-eq poll-certified-empty-ok
                (collapse (Cur:certifiedEmpty $s-empty))
                (True)))
        ; Negative: fault NEVER certifies absence or a completed bag!
        ($_06 (check-eq poll-fault-retained
                (collapse (Cur:reads ("All") $s-fault))
                (("reads" (pnat 2) ("INil") ("FailedStop" ("Invalidated")) ()))))
        ($_07 (check-eq poll-no-false-absence-on-fault
                (collapse (Cur:certifiedEmpty $s-fault))
                ()))
        ($_08 (check-eq poll-no-complete-bag-on-fault
                (collapse (Cur:completeBag $s-fault))
                ()))
        ($_09 (check-eq poll-partial-prefix-retains-fault
                (collapse (Cur:reads ("All") $s-part))
                (("reads" (pnat 2) (ilist (a)) ("FailedStop" ("Capacity")) ()))))
        ($_10 (check-eq poll-partial-fault-not-complete
                (collapse (Cur:completeBag $s-part))
                ()))
        ; Exchanged control masks `Failed` as `ExhaustedStop` -> flips live absence!
        ($_11 (check-eq exchanged-polling-false-absence
                (collapse (ExPoll:certifiedEmpty $s-fault))
                (True)))
        ; Single-poll guarantees: physical provider call counts MUST equal reported
        ; poll counts, and one-shot stateful sources must never be replayed!
        ($_r1 (reset-polls))
        ($c1  (collapse (Cur:reads ("All") $s-two)))
        ($_12 (check-eq poll-all-exact-5-calls (get-state &left-polls) 5))
        ($_r2 (reset-polls))
        ($c2  (collapse (Cur:firstAnswer $s-cut)))
        ($_13 (check-eq poll-first-exact-2-calls (get-state &left-polls) 2))
        ($_r3 (reset-polls))
        ($c3  (collapse (Cur:firstAnswer fade)))
        ($_14 (check-eq poll-fade-single-shot-val $c3 (("firstAnswer" first after))))
        ($_15 (check-eq poll-fade-single-shot-calls (get-state &left-polls) 1))
        ($_r4 (reset-polls))
        ($c4  (collapse (Cur:completeBag fault-item)))
        ($_16 (check-eq poll-fault-item-no-invented-bag $c4 ()))
        ($_17 (check-eq poll-fault-item-single-call (get-state &left-polls) 1))
        ($_r5 (reset-polls))
        ($c5  (collapse (Cur:completeBag end-item)))
        ($_18 (check-eq poll-end-item-empty-only $c5 (("INil"))))
        ($_19 (check-eq poll-end-item-single-call (get-state &left-polls) 1)))
   (println! (PART_1_POLLING_OK)))

; ---- Part 2: `Cursor.PollingOccurrencesOf` ----------------------------------
!(let* (($s-keys   ((item k1) (item k0) (item k2)))
        ($s-first  ((item k1) boom))
        ($s-inv    ((item k2) (fail "Invalidated")))
        ; Base polls = 4 (k1, k0, k2, end); occurrences = 2 + 0 + 1 = 3 -> 7 polls!
        ($_01 (check-eq occ-expand-all-and-zero-skip
                (collapse (Cur:occReads ("All") ("Seek" $s-keys)))
                (("occReads" (pnat 7)
                  (olist (("OccPair" k1 (pnat 1)) ("OccPair" k1 (pnat 0)) ("OccPair" k2 (pnat 0))))
                  ("ExhaustedStop")
                  ("Seek" ())))))
        ; `First` on count=2 takes 2 polls and retains `Send(tail, k1, 0)` without hitting `boom`!
        ($_02 (check-eq occ-first-2-polls-and-residual
                (collapse (Cur:occReads ("First") ("Seek" $s-first)))
                (("occReads" (pnat 2)
                  (olist (("OccPair" k1 (pnat 1))))
                  ("CutStop")
                  ("Send" (boom) k1 (pnat 0))))))
        ; Invalidation after emitting an occurrence remains `FailedStop Invalidated`!
        ($_03 (check-eq occ-invalidation-preserved
                (collapse (Cur:occReads ("All") ("Seek" $s-inv)))
                (("occReads" (pnat 3)
                  (olist (("OccPair" k2 (pnat 0))))
                  ("FailedStop" ("Invalidated"))
                  ("Seek" ()))))))
   (println! (PART_2_OCCURRENCES_OK)))

; ---- Part 3: `Cursor.PollingProductOf` --------------------------------------
!(let* (($l-ab     ((item a) (item b)))
        ($r-12     ((item 1) (item 2)))
        ($l-boom   ((item a) boom))
        ($r-boom   ((item 1) boom))
        ($r-fault  ((item 1) (fail "Capacity")))
        ($l-fault  ((item a) (fail "Invalidated")))
        ($r-empty  ())
        ; Drain: n=3 (a, b, end), m=3 (1, 2, end), |xs|=2 -> 3 + 2*3 = 9 polls!
        ($_01 (check-eq prod-drain-cartesian-9-polls
                (collapse (Cur:prodReads $r-12 ("All") ("Outer" $l-ab)))
                (("prodReads" (pnat 9)
                  (plist (("PairOf" a 1) ("PairOf" a 2) ("PairOf" b 1) ("PairOf" b 2)))
                  ("ExhaustedStop")
                  ("Outer" ())))))
        ; `First` takes 1+1 = 2 polls (1 left call + 1 right call!) and leaves exact `Inner(leftTail, a, rightTail)` without hitting either `boom`!
        ($_rp (reset-polls))
        ($pf  (collapse (Cur:prodReads $r-boom ("First") ("Outer" $l-boom))))
        ($_02 (check-eq prod-first-lazy-2-polls
                $pf
                (("prodReads" (pnat 2)
                  (plist (("PairOf" a 1)))
                  ("CutStop")
                  ("Inner" (boom) a (boom))))))
        ($_02b (check-eq prod-first-single-left-call  (get-state &left-polls) 1))
        ($_02c (check-eq prod-first-single-right-call (get-state &right-polls) 1))
        ; Right fault stops immediately without pulling `boom` from left (1 left + 2 right)!
        ($_rf (reset-polls))
        ($prf (collapse (Cur:prodReads $r-fault ("All") ("Outer" $l-boom))))
        ($_03 (check-eq prod-right-fault-stops-immediately
                $prf
                (("prodReads" (pnat 3)
                  (plist (("PairOf" a 1)))
                  ("FailedStop" ("Capacity"))
                  ("Inner" (boom) a ())))))
        ($_03b (check-eq prod-right-fault-1-left  (get-state &left-polls) 1))
        ($_03c (check-eq prod-right-fault-2-right (get-state &right-polls) 2))
        ; `empty_right_iff`: empty right factor NEVER masks a left fault as exhaustion!
        ($_04 (check-eq prod-empty-right-preserves-left-fault
                (collapse (Cur:prodReads $r-empty ("All") ("Outer" $l-fault)))
                (("prodReads" (pnat 3)
                  ("PNil")
                  ("FailedStop" ("Invalidated"))
                  ("Outer" ()))))))
   (println! (PART_3_POLLING_PRODUCT_OK)))

; ---- Part 4: `Cursor.SpacePlanOf` (`BagLaws` vs `LogLaws` + `MapPlan`) ------
!(let* (($rows-kv  (rlist ((kv k1 1) (kv k2 2))))
        ($rows-abc (rlist (a b c)))
        ; Law admission: `LogLaws` carries all; `BagLaws` rejects `OrderedMapPlan`!
        ($_01 (check-eq laws-log-carries-omap (collapse (Cur:engineCarries ("LogLaws") ("OrderedMapPlan" ("MapReplace")))) (True)))
        ($_02 (check-eq laws-log-carries-bag  (collapse (Cur:engineCarries ("LogLaws") ("BagPlan"))) (True)))
        ($_03 (check-eq laws-bag-carries-umap (collapse (Cur:engineCarries ("BagLaws") ("UnorderedMapPlan" ("MapReplace")))) (True)))
        ($_04 (check-eq laws-bag-rejects-omap-replace (collapse (Cur:engineCarries ("BagLaws") ("OrderedMapPlan" ("MapReplace")))) ()))
        ($_05 (check-eq laws-bag-rejects-omap-refuse  (collapse (Cur:engineCarries ("BagLaws") ("OrderedMapPlan" ("MapRefuse")))) ()))
        ; In-place `OrderedMapPlan(MapReplace)` keeps `k1` BEFORE `k2`; `UnorderedMapPlan` moves `k1` AFTER `k2`!
        ($_06 (check-eq omap-replace-in-place
                (collapse (Cur:stepLog ("OrderedMapPlan" ("MapReplace")) $rows-kv ("CmdAdd" (kv k1 99))))
                ((rlist ((kv k1 99) (kv k2 2))))))
        ($_07 (check-eq umap-replace-moves-to-end
                (collapse (Cur:stepLog ("UnorderedMapPlan" ("MapReplace")) $rows-kv ("CmdAdd" (kv k1 99))))
                ((rlist ((kv k2 2) (kv k1 99))))))
        ($_08 (check-eq omap-refuse-keeps-old
                (collapse (Cur:stepLog ("OrderedMapPlan" ("MapRefuse")) $rows-kv ("CmdAdd" (kv k1 99))))
                ($rows-kv)))
        ($_09 (check-eq swap-rejects-ordered-map
                (collapse (Cur:stepSwap ("OrderedMapPlan" ("MapReplace")) $rows-kv ("CmdAdd" (kv k1 99))))
                ()))
        ; Closing-up log erase (`[b, c]`) vs swap-erase (`[c, b]`)!
        ($_10 (check-eq log-erase-closes-up
                (collapse (Cur:stepLog ("BagPlan") $rows-abc ("CmdRemove" a)))
                ((rlist (b c)))))
        ($_11 (check-eq swap-erase-moves-last
                (collapse (Cur:stepSwap ("BagPlan") $rows-abc ("CmdRemove" a)))
                ((rlist (c b)))))
        ; Set deduplication on add
        ($_12 (check-eq set-dedup-add
                (collapse (Cur:stepLog ("SetPlan") $rows-abc ("CmdAdd" b)))
                ($rows-abc))))
   (println! (PART_4_SPACE_PLAN_OK)))

; ---- Part 5: `Zipper.TrieZipperOf` & `Zipper.TriePollingOf` -----------------
!(let* (($first  ("TNode" ("SomeVal" 6) ("CNil")))
        ($second ("TNode" ("SomeVal" 6) ("CNil")))
        ($tree   ("TNode" ("SomeVal" 3) ("CCons" 1 $first ("CCons" 2 $second ("CNil")))))
        (($z0)   (collapse (Zip:fromRoot $tree)))
        (($z1)   (collapse (Zip:descendByte $z0 1)))
        (($zup)  (collapse (Zip:ascendStep $z1)))
        (($sall) (collapse (Zip:zStart $tree)))
        (($sfoc) (collapse (Zip:focusAt $z1)))
        (($scon) (collapse (Zip:continueAt $z1)))
        ; Unsorted duplicate edge control (`ZipperPollingHuet.Controls.uniqueness_matters`)
        ($dup    ("TNode" ("NoVal") ("CCons" 7 ("TNode" ("SomeVal" 3) ("CNil"))
                                    ("CCons" 7 ("TNode" ("SomeVal" 4) ("CNil")) ("CNil")))))
        (($sdup) (collapse (Zip:zStart $dup)))
        ($_01 (check-eq trie-ascend-descend-roundtrip $zup $z0))
        ($_02 (check-eq trie-rebuild-invariant (collapse (Zip:rebuild $z1)) ($tree)))
        ($_03 (check-eq trie-current-path (collapse (Zip:currentPath $z1)) ((tpath (1)))))
        ($_04 (check-eq trie-focus-lookup-agrees
                (collapse (Zip:trieLookup $first (tpath ())))
                (collapse (Zip:trieLookup $tree  (tpath (1))))))
        ; `ZipperPollingHuet.Controls.openings`: 3 nodes -> 6 polls!
        ($_05 (check-eq trie-drain-6-polls
                (collapse (Zip:zDrain $sall))
                (("zDrain" (znat 6)
                  ("ZECons" ("ZEnt" (tpath ()) 3)
                   ("ZECons" ("ZEnt" (tpath (1)) 6)
                    ("ZECons" ("ZEnt" (tpath (2)) 6) ("ZENil"))))
                  ("ZLeave" ("TrNil"))))))
        ($_06 (check-eq trie-opening-focusAt-relative
                (collapse (Zip:zDrain $sfoc))
                (("zDrain" (znat 2)
                  ("ZECons" ("ZEnt" (tpath ()) 6) ("ZENil"))
                  ("ZLeave" ("TrNil"))))))
        ($_07 (check-eq trie-opening-continueAt-suffix
                (collapse (Zip:zDrain $scon))
                (("zDrain" (znat 5)
                  ("ZECons" ("ZEnt" (tpath (1)) 6)
                   ("ZECons" ("ZEnt" (tpath (2)) 6) ("ZENil")))
                  ("ZLeave" ("TrNil"))))))
        ; Negative: duplicate edge enumerates BOTH rows, lookup finds only the first!
        ($_08 (check-eq trie-dup-lookup-only-3 (collapse (Zip:trieLookup $dup (tpath (7)))) (3)))
        ($_09 (check-eq trie-dup-drain-sees-both
                (collapse (Zip:zDrain $sdup))
                (("zDrain" (znat 6)
                  ("ZECons" ("ZEnt" (tpath (7)) 3)
                   ("ZECons" ("ZEnt" (tpath (7)) 4) ("ZENil")))
                  ("ZLeave" ("TrNil")))))))
   (println! (PART_5_TRIE_ZIPPER_AND_POLLING_OK)))

; ---- Part 6: `Zipper.TrieGapOf` (`GapObservation.Controls.phantom`) ---------
!(let* (($leaf   ("TNode" ("SomeVal" ok) ("CNil")))
        ($dead   ("TNode" ("NoVal") ("CNil")))
        ($before ("TNode" ("NoVal") ("CCons" 2 $leaf ("CNil"))))
        ($after  ("TNode" ("NoVal") ("CCons" 1 $leaf ("CCons" 2 $leaf ("CNil")))))
        ($out3   ("TNode" ("NoVal") ("CCons" 2 $leaf ("CCons" 3 $leaf ("CNil")))))
        ($dead2  ("TNode" ("NoVal") ("CCons" 2 $dead ("CNil"))))
        ($dup2   ("TNode" ("NoVal") ("CCons" 2 ("TEmpty") ("CCons" 2 $leaf ("CNil")))))
        ($fp     ("FpCons" ("Obs" (tpath ()) 1 ("AtByte" 2)) ("FpNil")))
        ($_01 (check-eq gap-seek-before (collapse (Zip:seekChild $before (tpath ()) 1)) (("AtByte" 2))))
        ($_02 (check-eq gap-seek-after  (collapse (Zip:seekChild $after  (tpath ()) 1)) (("AtByte" 1))))
        ($_03 (check-eq gap-valid-before (collapse (Zip:footprintValid $before $fp)) (True)))
        ; Positive child `2` STILL exists in `after`, yet gap `[1, 2)` and footprint FAIL (phantom caught!)
        ($_04 (check-eq gap-positive-read-still-holds (collapse (Zip:hasChildByte $after (tpath ()) 2)) (True)))
        ($_05 (check-eq gap-phantom-breaks-nodegap   (collapse (Zip:nodeGap $after (tpath ()) 1 ("AtByte" 2))) ()))
        ($_06 (check-eq gap-phantom-breaks-footprint (collapse (Zip:footprintValid $after $fp)) ()))
        ; Insertion of `3` outside `[1, 2)` preserves the footprint!
        ($_07 (check-eq gap-outside-insert-preserves-fp (collapse (Zip:footprintValid $out3 $fp)) (True)))
        ; Dead child `TNode NoVal CNil` has zero stored keys -> `seekChild` returns `TopBound`!
        ($_08 (check-eq gap-dead-child-seeks-top    (collapse (Zip:seekChild $dead2 (tpath ()) 1)) (("TopBound"))))
        ($_09 (check-eq gap-dead-child-obs-top-ok   (collapse (Zip:obsValid $dead2 ("Obs" (tpath ()) 1 ("TopBound")))) (True)))
        ($_10 (check-eq gap-dead-child-obs-byte-no  (collapse (Zip:obsValid $dead2 ("Obs" (tpath ()) 1 ("AtByte" 2)))) ()))
        ; Duplicate edge tries (`dup2`, deep hidden `2:TEmpty` + `2:(5:leaf)`,
        ; and deep nonminimal `2:(8:leaf)` + `2:(5:leaf)`) are ALL rejected at
        ; entry by `trieUnique` — zero false absence, zero nonminimal answers!
        ($hidden ("TNode" ("NoVal") ("CCons" 2 ("TEmpty") ("CCons" 2 ("TNode" ("NoVal") ("CCons" 5 $leaf ("CNil"))) ("CNil")))))
        ($nonmin ("TNode" ("NoVal") ("CCons" 2 ("TNode" ("NoVal") ("CCons" 8 $leaf ("CNil"))) ("CCons" 2 ("TNode" ("NoVal") ("CCons" 5 $leaf ("CNil"))) ("CNil")))))
        ($_11 (check-eq gap-dup-rejected-by-obs     (collapse (Zip:obsValid $dup2 ("Obs" (tpath ()) 1 ("AtByte" 2)))) ()))
        ($_12 (check-eq gap-unique-accepts-before   (collapse (Zip:trieUnique $before)) (True)))
        ($_13 (check-eq gap-unique-rejects-dup      (collapse (Zip:trieUnique $dup2)) ()))
        ($_14 (check-eq gap-hidden-rejects-seek     (collapse (Zip:seekChild $hidden (tpath (2)) 1)) ()))
        ($_15 (check-eq gap-hidden-rejects-fp-top   (collapse (Zip:footprintValid $hidden ("FpCons" ("Obs" (tpath (2)) 1 ("TopBound")) ("FpNil")))) ()))
        ($_16 (check-eq gap-nonmin-rejects-seek     (collapse (Zip:seekChild $nonmin (tpath (2)) 1)) ())))
   (println! (PART_6_TRIE_GAP_AND_PHANTOM_OK)))

; ---- Part 7: `Zipper.ProductPolicyOf` & `Zipper.ProductMeasureOf` -----------
!(let* (($sA ("SumRec" (mnat 2) (mnat 3) (mnat 4)))
        ($sB ("SumRec" (mnat 1) (mnat 2) (mnat 5)))
        ($sC ("SumRec" (mnat 3) (mnat 1) (mnat 2)))
        ($sZero ("SumRec" (mnat 3) (mnat 0) (mnat 5)))
        (($ab)  (collapse (Zip:sumThenDo $sA $sB)))
        (($bc)  (collapse (Zip:sumThenDo $sB $sC)))
        (($par) (collapse (Zip:sumBeside $sA $sB)))
        ; `Tuples` vs `Prefixes` policy contrast (`ProductRead.module`):
        ; strict `m < n` prevents later position `m = 2 > n = 1` from emitting!
        ($_01 (check-eq policy-tuples-emit-target   (collapse (Zip:observeProduct (ppos 1) ("PRValue" (ppos 1)))) (("DecEmit"))))
        ($_02 (check-eq policy-tuples-skip-earlier  (collapse (Zip:observeProduct (ppos 1) ("PRValue" (ppos 0)))) (("DecContinue"))))
        ($_02b (check-eq policy-tuples-reject-later (collapse (Zip:observeProduct (ppos 1) ("PRValue" (ppos 2)))) ()))
        ($_03 (check-eq policy-prefixes-skip-target (collapse (ZipPref:observeProduct (ppos 1) ("PRValue" (ppos 1)))) (("DecContinue"))))
        ($_04 (check-eq policy-prefixes-emit-early  (collapse (ZipPref:observeProduct (ppos 1) ("PRValue" (ppos 0)))) (("DecEmit"))))
        ($_04b (check-eq policy-prefixes-reject-later (collapse (ZipPref:observeProduct (ppos 1) ("PRValue" (ppos 2)))) ()))
        ($_05 (check-eq policy-fault-stops          (collapse (Zip:observeProduct (ppos 1) ("PRFailed" ("PFInvalidated")))) (("DecStop" ("PFInvalidated")))))
        ; Affine monoid laws (`BridgeProductMeasure.lean`)
        ($_06 (check-eq measure-associative (collapse (Zip:sumThenDo $ab $sC)) (collapse (Zip:sumThenDo $sA $bc))))
        ($_07 (check-eq measure-parallel    (collapse (Zip:sumApply $par (mnat 2))) ((mnat 13))))
        ; Zero continuation coefficient discards unreachable suffix overflow, AND
        ; `checkedApplyCap` detects genuine capacity overflow (`2 + 3*2 = 8 > 7`)!
        ($_08 (check-eq measure-zero-ends-discards-overflow
                (collapse (Zip:checkedApply $sZero ("CountOverflow")))
                (("CountOk" (mnat 3)))))
        ($_09 (check-eq measure-pos-ends-propagates-overflow
                (collapse (Zip:checkedApply $sA ("CountOverflow")))
                (("CountOverflow"))))
        ($_10 (check-eq measure-cap-ok-8
                (collapse (Zip:checkedApplyCap (mnat 8) $sA ("CountOk" (mnat 2))))
                (("CountOk" (mnat 8)))))
        ($_11 (check-eq measure-cap-overflow-7
                (collapse (Zip:checkedApplyCap (mnat 7) $sA ("CountOk" (mnat 2))))
                (("CountOverflow"))))
        ($_12 (check-eq measure-cap-zero-ends-discards-suffix-ovf
                (collapse (Zip:checkedApplyCap (mnat 5) $sZero ("CountOverflow")))
                (("CountOk" (mnat 3)))))
        ($_13 (check-eq measure-cap-zero-ends-checks-own-vals
                (collapse (Zip:checkedApplyCap (mnat 2) $sZero ("CountOk" (mnat 0))))
                (("CountOverflow")))))
   (println! (PART_7_PRODUCT_POLICY_AND_MEASURE_OK)))

; ---- Part 8: `Zipper.AtomZipperOf` (`AtomZipper.lean` lens laws) ------------
!(let* (($a0   ("AExpr" (alist (("ALeaf" f) ("ALeaf" a) ("AExpr" (alist (("ALeaf" g) ("ALeaf" b) ("ALeaf" c))))))))
        ($p21  (apath (2 1)))
        (($z)  (collapse (Zip:focusAtPath $a0 $p21)))
        (($a1) (collapse (Zip:replaceAtPath $a0 $p21 ("ALeaf" x))))
        (($a2) (collapse (Zip:replaceAtPath $a1 $p21 ("ALeaf" y))))
        (($ay) (collapse (Zip:replaceAtPath $a0 $p21 ("ALeaf" y))))
        (($z1) (collapse (Zip:focusAtPath $a1 $p21)))
        (($z0) (collapse (Zip:descendChild ("AZipper" $a0 ("CtxNil")) (aidx 2))))
        (($zu) (collapse (Zip:ascendAtom $z0)))
        ($_01 (check-eq azip-descend-ascend-roundtrip $zu ("AZipper" $a0 ("CtxNil"))))
        ($_02 (check-eq azip-get-put (collapse (Zip:rebuildAtom $z)) ($a0)))
        ($_03 (check-eq azip-put-get (case $z1 ((("AZipper" $f $_c) $f))) ("ALeaf" x)))
        ($_04 (check-eq azip-put-put $a2 $ay))
        ($_05 (check-eq azip-oob-empty (collapse (Zip:focusAtPath $a0 (apath (9)))) ())))
   (println! (PART_8_ATOM_ZIPPER_OK)))

; ---- Part 9: `basis:same-theory` structural checks + count guard ------------
!(let* (($pl-ref (gslt:read-theory-in "langdef/basis/Cursor.module" "PollingOf" LNil))
        ($pl-bad (gslt:read-theory-in "tests/langdef/basis/CursorZipperPrograms.module" "ExchangedPolling" LNil))
        ($sp-ref (gslt:read-theory-in "langdef/basis/Cursor.module" "SpacePlanOf" LNil))
        ($sp-bad (gslt:read-theory-in "tests/langdef/basis/CursorZipperPrograms.module" "ExchangedSpaceLaws" LNil))
        ($zt-ref (gslt:read-theory-in "tests/langdef/basis/CursorZipperPrograms.module" "ZipperTuplesLang" LNil))
        ($zp-ref (gslt:read-theory-in "tests/langdef/basis/CursorZipperPrograms.module" "ZipperPrefixesLang" LNil))
        ($_01 (check-eq same-polling-self (basis:same-theory $pl-ref $pl-ref ("reads" "certifiedEmpty")) True))
        ($_02 (check-eq same-polling-rejects-exchanged (is-diff? (basis:same-theory $pl-bad $pl-ref ("reads"))) True))
        ($_03 (check-eq same-space-self (basis:same-theory $sp-ref $sp-ref ("lawsCarry")) True))
        ($_04 (check-eq same-space-rejects-exchanged (is-diff? (basis:same-theory $sp-bad $sp-ref ("lawsCarry"))) True))
        ($_05 (check-eq same-zipper-tuples-vs-prefixes (is-diff? (basis:same-theory $zp-ref $zt-ref ("observeProduct"))) True))
        ; Guard: 19 + 3 + 8 + 12 + 9 + 16 + 15 + 5 + 5 = 92 checks!
        ($_06 (check-eq total-cz-pass-count (get-state &czpass) 92)))
   (println! (PART_9_SAME_THEORY_AND_COUNT_OK)))

!(println! (CURSOR_ZIPPER_PASSED))
