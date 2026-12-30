; Live Differential Parity: Basis `.module` Theories vs CeTTa Engine
;
; Asks BOTH the compiled basis `.module`s AND CeTTa's native C implementations
; the same questions and compares their answer bags directly:
;   1. `Cursor.module` (`PollingProductOf`, `PollingOccurrencesOf`) vs
;      `native/tcalc/tcalc_trie.c` (`trie_seek`, `trie_next`) +
;      `native/tcalc/tcalc_core.c` (`cand_visit`, `offer_atom`, `plan_step`)
;      via `lib/tcalc.metta` (`tcalc:step` `backend c`).
;   2. `Cursor.module` (`SpacePlanOf`, `PollingProductOf`) vs `src/space.c`
;      (`space_kind_plans`, `space_occurrences_erase`, `space_map_admit`,
;      `space_map_replace_atom`) + `src/space_match_backend.c` (`new-space pathmap`,
;      `new-space map replace`, `new-space map refuse`, `new-space set`, `new-space atom`).
;   3. `Zipper.module` (`TrieZipperOf`, `TriePollingOf`, `ProductTuplesOf`,
;      `ProductPrefixesOf`, `ProductMeasureOf`) vs `src/mork_space_bridge_runtime.c`
;      via `lib/mork.metta` (`mork:zipper-*`, `mork:product-zipper-*`).
;   4. `SpaceCommit.module` vs `src/transform_core.c` (`transform`) & `src/eval.c`
;      (`transaction`, `add-atom`, `remove-atom`, `once`).
;   5. `MatchBranches.module` vs `src/petta_search_machine.c` (`case`).
!(import! &self tcalc)
!(import! &self mork)
!(import! &self (library lib_transform))
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self (library collection))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "Cur"     petta "tests/langdef/basis/CursorZipperPrograms.module" "CursorLang" LNil))
!(gslt:define &self (gslt:to-metta "Zip"     petta "tests/langdef/basis/CursorZipperPrograms.module" "ZipperTuplesLang" LNil))
!(gslt:define &self (gslt:to-metta "ZipPref" petta "tests/langdef/basis/CursorZipperPrograms.module" "ZipperPrefixesLang" LNil))
!(gslt:define &self (gslt:to-metta "SC"      petta "langdef/basis/SpaceCommit.module" "SpaceCommit" LNil))
!(gslt:define &self (gslt:to-metta "MB"      petta "langdef/basis/SmallPeTTaExtended.module" "SmallPeTTaValue" LNil))

!(bind! &epass (new-state 0))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &epass (+ (get-state &epass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (check-bag $name $got $expected)
   (check-eq $name (sort-atom $got) (sort-atom $expected)))

; ---- Converters between basis ASTs and host lists ---------------------------
(= (pnat $n) (if (== $n 0) ("PZero") ("PSucc" (pnat (- $n 1)))))
(= (mnat $n) (if (== $n 0) ("MZ") ("MS" (mnat (- $n 1)))))
(= (ppos $n) (if (== $n 0) ("PosZero") ("PosNext" (ppos (- $n 1)))))

(= (mnat->int ("MZ")) 0)
(= (mnat->int ("MS" $k)) (+ 1 (mnat->int $k)))

(= (plist->host ("PNil")) ())
(= (plist->host ("PCons" ("PairOf" $a $b) $rest))
   (cons-atom (pair $a $b) (plist->host $rest)))

(= (rlist ()) ("RNil"))
(= (rlist $xs) (let ($h $t) (decons-atom $xs) ("RCons" $h (rlist $t))))
(= (rlist->host ("RNil")) ())
(= (rlist->host ("RCons" $h $t)) (cons-atom $h (rlist->host $t)))

(= (tpath->host ("PathNil")) ())
(= (tpath->host ("PathCons" $b $rest)) (cons-atom $b (tpath->host $rest)))

(= (zentries->paths ("ZENil")) ())
(= (zentries->paths ("ZECons" ("ZEnt" $p $_v) $rest))
   (cons-atom (tpath->host $p) (zentries->paths $rest)))

; Wire open `CursorLang` ports for Part 1 & Part 2.
(= (step-list ()) ("pull" ("Exhausted") ()))
(= (step-list $xs) (let ($h $t) (decons-atom $xs) ("pull" ("ItemReply" $h) $t)))
(= (step-rlist $xs)
   (if (== $xs ())
       ("pullRight" ("RExhausted") ())
       (let ($h $t) (decons-atom $xs)
         (if (== $h fault-tail)
             ("pullRight" ("RFailed" ("IncompleteFault")) (fault-tail))
             ("pullRight" ("RItemReply" $h) $t)))))
(= (row-head-key $r) (if (is-expr $r) (car-atom $r) $r))
(= (edge-count (edge a b)) (pnat 2))
(= (edge-count (edge b c)) (pnat 3))
(= (edge-count (edge d e)) (pnat 2))

(= (keep-matching-edge $p)
   (case $p
     ((("PairOf" (edge $_x $y1) (edge $y2 $_z))
       (if (== $y1 $y2) ("KeepTrue") ("KeepFalse")))
      ($_ ("KeepFalse")))))

(= (ocons->items ("ONil")) ())
(= (ocons->items ("OCons" ("OccPair" $k $_idx) $rest))
   (cons-atom $k (ocons->items $rest)))

(= (join-edge-pairs ()) ())
(= (join-edge-pairs $ps)
   (let ($h $t) (decons-atom $ps)
     (let $more (join-edge-pairs $t)
       (case $h
         (((pair (edge $x $y1) (edge $y2 $z))
           (if (== $y1 $y2) (cons-atom ($x $z) $more) $more))
          ($_ $more))))))

(= (bag-eq $xs $ys) (binding:same (sort-atom $xs) (sort-atom $ys)))

!(gslt:define &self
   (Beside 5
     (LCons "(= (Cur:pull $s) (step-list $s))"
     (LCons "(= (Cur:pullRight $s) (step-rlist $s))"
     (LCons "(= (Cur:rowKey $r) (row-head-key $r))"
     (LCons "(= (Cur:keyCount $k) (edge-count $k))"
     (LCons "(= (Cur:keepPair $p) (keep-matching-edge $p))"
            LNil)))))))

; =============================================================================
; Part 1: `Cursor.module` vs `native/tcalc/tcalc_trie.c` + `tcalc_core.c`
; =============================================================================
(= (extract-pairs-from-tcalc ()) ())
(= (extract-pairs-from-tcalc $xs)
   (let ($h $t) (decons-atom $xs)
     (let $more (extract-pairs-from-tcalc $t)
       (if (== (car-atom $h) successor)
           (let* (($atoms (cdr-atom $h))
                  ($ps (collapse (let $a (superpose $atoms)
                                   (case $a (((pair $x $y) (pair $x $y)) ($_ (empty))))))))
             (append $ps $more))
           $more))))

(= (tcalc-is-c-backend? ()) False)
(= (tcalc-is-c-backend? $xs)
   (let ($h $t) (decons-atom $xs)
     (if (== (car-atom $h) interpretation)
         (is-member (backend c) (cdr-atom $h))
         (tcalc-is-c-backend? $t))))

(= (extract-successors-from-tcalc ()) ())
(= (extract-successors-from-tcalc $xs)
   (let ($h $t) (decons-atom $xs)
     (let $more (extract-successors-from-tcalc $t)
       (if (== (car-atom $h) successor)
           (cons-atom (cdr-atom $h) $more)
           $more))))

!(let* (($c-step (tcalc:step
                   ((transform j (read (left $x) (right $y)) (make (pair $x $y))))
                   "step=one"
                   ((left a) (left b) (right 1) (right 2))))
        ($c-pairs (extract-pairs-from-tcalc $c-step))
        ; Exact same Cartesian join through `Cursor.PollingProductOf`!
        (("prodReads" $_n $m-ps ("ExhaustedStop") $_res)
         (Cur:prodReads (1 2) ("All") ("Outer" (a b))))
        ($m-pairs (plist->host $m-ps))
        ; Multiplicity step (`step=bag` on 2 copies of `(client a)` -> 2 successors:
        ; 1 client consumed OR both clients consumed) vs `tcalc:step` `step=one` (1 successor)!
        ($c-one (tcalc:step ((transform serve (read (server $x)) (take (client $x)) (make)))
                  "step=one" ((server a) (client a) (client a))))
        ($c-bag (tcalc:step ((transform serve (read (server $x)) (take (client $x)) (make)))
                  "step=bag" ((server a) (client a) (client a))))
        ($c-one-succs (extract-successors-from-tcalc $c-one))
        ($c-bag-succs (extract-successors-from-tcalc $c-bag))
        ($_01 (check-eq tcalc-uses-c-backend (tcalc-is-c-backend? $c-step) True))
        ($_02 (check-bag tcalc-join-matches-cursor-product $c-pairs $m-pairs))
        ($_03 (check-eq tcalc-join-4-pairs (length $c-pairs) 4))
        ($_04 (check-eq tcalc-step-one-1-successor (length $c-one-succs) 1))
        ($_05 (check-eq tcalc-step-bag-2-successors (length $c-bag-succs) 2)))
   (println! (PART_1_TCALC_C_VS_CURSOR_OK)))

; =============================================================================
; Part 2: `Cursor.SpacePlanOf` & `PollingOccurrencesOf` vs `src/space.c` + PathMap
; =============================================================================
(= (run-plan-seq $plan $rows ()) $rows)
(= (run-plan-seq $plan $rows $cmds)
   (let* ((($c $rest) (decons-atom $cmds))
          ($next (Cur:stepLog $plan $rows $c)))
     (run-plan-seq $plan $next $rest)))

!(let* (
        ; 2a. Ordered Map Replace: `src/space.c` `(new-space map replace)` vs `OrderedMapPlan(MapReplace)`
        ($mr (new-space map replace))
        ($_1 (add-atom $mr (x 1)))
        ($_2 (add-atom $mr (y 2)))
        ($_3 (add-atom $mr (z 3)))
        ($_4 (add-atom $mr (y 20)))
        ($c-mr (collapse (get-atoms $mr)))
        ($m-mr (rlist->host
                 (run-plan-seq ("OrderedMapPlan" ("MapReplace")) ("RNil")
                   (("CmdAdd" (x 1)) ("CmdAdd" (y 2)) ("CmdAdd" (z 3)) ("CmdAdd" (y 20))))))
        ; 2b. Ordered Map Refuse: `src/space.c` `(new-space map refuse)` raises `DuplicateKey`
        ;     and leaves the store equal to `OrderedMapPlan(MapRefuse)`!
        ($mf (new-space map refuse))
        ($_5 (add-atom $mf (x 1)))
        ($_6 (add-atom $mf (y 2)))
        ($c-ref-err (case (catch (add-atom $mf (x 99))) (((Error $_call $why) $why) ($ok added))))
        ($c-mf (collapse (get-atoms $mf)))
        ($m-mf (rlist->host
                 (run-plan-seq ("OrderedMapPlan" ("MapRefuse")) ("RNil")
                   (("CmdAdd" (x 1)) ("CmdAdd" (y 2)) ("CmdAdd" (x 99))))))
        ; 2c. Set space: `(new-space set)` vs `SetPlan`
        ($ms (new-space set))
        ($_7 (add-atom $ms a))
        ($_8 (add-atom $ms b))
        ($_9 (add-atom $ms a))
        ($_10 (remove-atom $ms a))
        ($c-ms (collapse (get-atoms $ms)))
        ($m-ms (rlist->host
                 (run-plan-seq ("SetPlan") ("RNil")
                   (("CmdAdd" a) ("CmdAdd" b) ("CmdAdd" a) ("CmdRemove" a)))))
        ; 2d. Native CeTTa counted multiset space (`new-space`, `src/space.c` +
        ;     `src/space_match_backend.c`) 2-hop join with filter-BEFORE-cut
        ;     (`Cursor.PollingProductSelectOf`, `PollingFusedSelection.lean`)
        ;     AND fused vs counted occurrence polling (`Cursor.PollingFusedOf`,
        ;     `PollingFused.lean`):
        ;     - Incompatible-first order: `(edge d e)` x2 BEFORE `(edge b c)` x3
        ;       on BOTH C and module -> `First` cuts on first MATCHED pair (`(a c)`),
        ;       converting rejected raw pairs to `PProg` at the exact residual!
        ;     - All-incompatible right: ONLY `(edge d e)` x2 -> `First` exhausts (`()`).
        ;     - Fault-after-miss: right yields `(edge d e)` then `IncompleteFault` ->
        ;       `First` surfaces `FailedStop(IncompleteFault)` (never `ExhaustedStop`).
        ;     - Fused (`PollingFusedOf`) vs Counted (`PollingOccurrencesOf`) on
        ;       `(edge b c)` x3: 4 polls (`0,1,2,END`) vs 5 polls (`Prog,2,1,0,END`),
        ;       and `First` cuts at 1 poll `(x, 0)` vs 2 polls `(x, 2)`.
        ($pm (new-space))
        ($_p1 (add-atom $pm (edge a b)))
        ($_p2 (add-atom $pm (edge a b)))
        ($_p3 (add-atom $pm (edge d e)))
        ($_p4 (add-atom $pm (edge d e)))
        ($_p5 (add-atom $pm (edge b c)))
        ($_p6 (add-atom $pm (edge b c)))
        ($_p7 (add-atom $pm (edge b c)))
        ($c-pm-join (collapse (match $pm (, (edge $x $y) (edge $y $z)) ($x $z))))
        ($c-pm-first (collapse (once (match $pm (, (edge $x $y) (edge $y $z)) ($x $z)))))
        ; All-incompatible native space control
        ($pm-none (new-space))
        ($_pn1 (add-atom $pm-none (edge a b)))
        ($_pn2 (add-atom $pm-none (edge d e)))
        ($_pn3 (add-atom $pm-none (edge d e)))
        ($c-pm-none-first (collapse (once (match $pm-none (, (edge $x $y) (edge $y $z)) ($x $z)))))
        ; Occurrence expansion in incompatible-first order: `(edge d e)` BEFORE `(edge b c)`!
        (("occReads" $n-ab $o-ab ("ExhaustedStop") $_s1) (Cur:occReads ("All") ("Seek" ((edge a b)))))
        (("occReads" $_nr  $o-r  ("ExhaustedStop") $_s2) (Cur:occReads ("All") ("Seek" ((edge d e) (edge b c)))))
        (("occReads" $_ni  $o-inc ("ExhaustedStop") $_s3) (Cur:occReads ("All") ("Seek" ((edge d e)))))
        ; Pipe actual `OCons` projections directly into `Cur:prodReads` and `Cur:prodSelectReads`!
        ($ab-items  (ocons->items $o-ab))
        ($r-items   (ocons->items $o-r))
        ($inc-items (ocons->items $o-inc))
        (("prodReads" $_np $pm-raw ("ExhaustedStop") $_sp)
         (Cur:prodReads $r-items ("All") ("Outer" $ab-items)))
        ($raw-pairs (plist->host $pm-raw))
        (("prodSelectReads" $_nsa $pm-sel-all ("ExhaustedStop") $_ssa)
         (Cur:prodSelectReads $r-items ("All") ("Outer" $ab-items)))
        ($m-pm-join (join-edge-pairs (plist->host $pm-sel-all)))
        ; Filter-BEFORE-cut (`First` on incompatible-first right): skips 2 rejected
        ; `(edge d e)` pairs as `PProg`, cuts on first matched `(edge b c)` -> `((a c))`!
        (("prodSelectReads" $_nsf $pm-sel-first ("CutStop") $_ssf)
         (Cur:prodSelectReads $r-items ("First") ("Outer" $ab-items)))
        ($m-pm-first (join-edge-pairs (plist->host $pm-sel-first)))
        ; All-incompatible right under `First`: exhausts with `PNil` and `ExhaustedStop`!
        (("prodSelectReads" $_nsn $pm-none-ps $pm-none-stop $_ssn)
         (Cur:prodSelectReads $inc-items ("First") ("Outer" $ab-items)))
        ($m-pm-none-first (join-edge-pairs (plist->host $pm-none-ps)))
        ; Fault-after-miss (`SelectionControls.miss_then_fault`): rejects `(edge d e)`,
        ; continues on residual, surfaces `FailedStop(IncompleteFault)` (NEVER ExhaustedStop)!
        (("prodSelectReads" $_nsfl $pm-fault-ps $pm-fault-stop $_ssfl)
         (Cur:prodSelectReads ((edge d e) fault-tail) ("First") ("Outer" ((edge a b)))))
        ; Fused vs Counted occurrence cursors on `(edge b c)` (count = 3):
        (("fusedReads" $nf-all $of-bc ("ExhaustedStop") $_sfa) (Cur:fusedReads ("All") ("FSeek" ((edge b c)))))
        (("occReads"   $no-all $oo-bc ("ExhaustedStop") $_soa) (Cur:occReads   ("All") ("Seek"  ((edge b c)))))
        (("fusedReads" $nf-1   $of-1  ("CutStop")       $_sf1) (Cur:fusedReads ("First") ("FSeek" ((edge b c)))))
        (("occReads"   $no-1   $oo-1  ("CutStop")       $_so1) (Cur:occReads   ("First") ("Seek"  ((edge b c)))))
        ($_a (check-eq  map-replace-exact-order-parity $c-mr $m-mr))
        ($_b (check-eq  map-refuse-raises-duplicate-key $c-ref-err DuplicateKey))
        ($_c (check-eq  map-refuse-store-state-parity $c-mf $m-mf))
        ($_d (check-bag set-plan-bag-parity $c-ms $m-ms))
        ($_e (check-eq  space-unfiltered-product-10-pairs (length $raw-pairs) 10))
        ($_f (check-bag space-counted-join-actual-endpoint-bag $c-pm-join $m-pm-join))
        ($_g (check-eq  space-counted-join-exact-6-ac $m-pm-join ((a c) (a c) (a c) (a c) (a c) (a c))))
        ($_h (check-eq  space-wrong-payload-same-len-rejected
               (bag-eq $c-pm-join ((a z) (a z) (a z) (a z) (a z) (a z))) False))
        ($_i (check-eq  space-first-incompatible-first-parity $c-pm-first $m-pm-first))
        ($_j (check-eq  space-first-incompatible-first-is-ac  $m-pm-first ((a c))))
        ($_k (check-eq  space-first-all-incompatible-parity   $c-pm-none-first $m-pm-none-first))
        ($_l (check-eq  space-first-all-incompatible-stop     $pm-none-stop ("ExhaustedStop")))
        ($_m (check-eq  space-first-fault-after-miss-stop     $pm-fault-stop ("FailedStop" ("IncompleteFault"))))
        ($_n (check-eq  space-first-fault-after-miss-empty    $pm-fault-ps ("PNil")))
        ($_o (check-eq  fused-vs-occ-all-4-vs-5-polls         ($nf-all $no-all) ((pnat 4) (pnat 5))))
        ($_p (check-eq  fused-vs-occ-first-1-vs-2-polls       ($nf-1 $no-1) ((pnat 1) (pnat 2))))
        ($_q (check-eq  fused-first-ordinal-0-vs-occ-2        ($of-1 $oo-1)
               (("OCons" ("OccPair" (edge b c) (pnat 0)) ("ONil"))
                ("OCons" ("OccPair" (edge b c) (pnat 2)) ("ONil")))))
        ($_r (check-eq  fused-all-keys-match-occ-keys         (ocons->items $of-bc) (ocons->items $oo-bc))))
   (println! (PART_2_SPACE_PLANS_AND_OCCURRENCES_OK)))

; =============================================================================
; Part 3: `Zipper.module` vs `src/mork_space_bridge_runtime.c` (`mork:zipper*`)
; =============================================================================
(= (drain-mork-zipper $z)
   (if (mork:zipper-next-val! $z)
       (cons-atom (mork:zipper-path-bytes $z) (drain-mork-zipper $z))
       ()))

(= (drain-mork-product-classified $pz $target-pos $mode)
   (if (mork:product-zipper-next-val! $pz)
       (let* (($fac (mork:product-zipper-focus-factor $pz))
              ($path (mork:product-zipper-path-bytes $pz))
              ($dec (if (== $mode tuples)
                        (Zip:observeProduct $target-pos ("PRValue" (ppos $fac)))
                        (ZipPref:observeProduct $target-pos ("PRValue" (ppos $fac)))))
              ($rest (drain-mork-product-classified $pz $target-pos $mode)))
         (if (== $dec ("DecEmit")) (cons-atom $path $rest) $rest))
       ()))

!(let* (
        ; 3a. MORK Huet trie navigation & polling vs `TrieZipperOf` + `TriePollingOf`
        ($ma (mork:new-space))
        ($mb (mork:new-space))
        ($_1 (mork:add-atom $ma a))
        ($_2 (mork:add-atom $ma d))
        ($_3 (mork:add-atom $mb b))
        ($mz (mork:zipper $ma))
        ($_d1 (mork:zipper-descend-byte! $mz 193))
        ($_d2 (mork:zipper-descend-byte! $mz 97))
        ($c-path-down (mork:zipper-path-bytes $mz))
        ($_u1 (mork:zipper-ascend! $mz 1))
        ($c-path-up (mork:zipper-path-bytes $mz))
        ($_rst (mork:zipper-reset! $mz))
        ($c-all-paths (drain-mork-zipper $mz))
        ($_cz (mork:zipper-close! $mz))
        ; Exact matching trie in `Zipper.module` (`193 -> {97 -> a, 100 -> d}`)
        ($t-a ("TNode" ("SomeVal" a) ("CNil")))
        ($t-d ("TNode" ("SomeVal" d) ("CNil")))
        ($t-ma ("TNode" ("NoVal") ("CCons" 193 ("TNode" ("NoVal") ("CCons" 97 $t-a ("CCons" 100 $t-d ("CNil")))) ("CNil"))))
        ($z0 (Zip:fromRoot $t-ma))
        ($z1 (Zip:descendByte $z0 193))
        ($z2 (Zip:descendByte $z1 97))
        ($m-path-down (tpath->host (Zip:currentPath $z2)))
        ($zu (Zip:ascendStep $z2))
        ($m-path-up (tpath->host (Zip:currentPath $zu)))
        (("zDrain" $_zn $m-ents $_zst) (Zip:zDrain (Zip:zStart $t-ma)))
        ($m-all-paths (zentries->paths $m-ents))
        ; 3b. MORK stitched product zipper (`&ma x &mb`) vs `ProductTuplesOf` / `ProductPrefixesOf` / `ProductMeasureOf`
        ($mp1 (mork:product-zipper $ma $mb))
        ($c-val-count (mork:product-zipper-val-count $mp1))
        ($c-tuples (drain-mork-product-classified $mp1 (ppos 1) tuples))
        ($_c1 (mork:product-zipper-close! $mp1))
        ($mp2 (mork:product-zipper $ma $mb))
        ($c-prefixes (drain-mork-product-classified $mp2 (ppos 1) prefixes))
        ($_c2 (mork:product-zipper-close! $mp2))
        ; Affine count monoid: factor A has (vals=2, ends=2), factor B has (vals=1, ends=1) -> vals = 2 + 2*1 = 4!
        (("SumRec" $m-vc $_me $_mw)
         (Zip:sumThenDo ("SumRec" (mnat 2) (mnat 2) (mnat 3)) ("SumRec" (mnat 1) (mnat 1) (mnat 2))))
        ($_01 (check-eq mork-zipper-descend-path-parity $c-path-down $m-path-down))
        ($_02 (check-eq mork-zipper-ascend-path-parity  $c-path-up   $m-path-up))
        ($_03 (check-bag mork-zipper-drain-bag-parity   $c-all-paths $m-all-paths))
        ($_04 (check-eq mork-product-val-count-matches-affine-measure $c-val-count (mnat->int $m-vc)))
        ($_05 (check-bag mork-product-tuples-2-complete $c-tuples ((193 97 193 98) (193 100 193 98))))
        ($_06 (check-bag mork-product-prefixes-2-early  $c-prefixes ((193 97) (193 100)))))
   (println! (PART_3_MORK_C_VS_ZIPPER_OK)))

; =============================================================================
; Part 4: `SpaceCommit.module` vs live `transform` + stateful `once`/backtrack
; =============================================================================
!(bind! &sc1 (new-space))
!(add-atom &sc1 r)
!(add-atom &sc1 t)
!(bind! &sc2 (new-space))
!(add-atom &sc2 r)
!(add-atom &sc2 t)
!(add-atom &sc2 a)

!(let* (
        ; 4a. Atomic read+take+absent+make succeeds when absent guard holds, rolls back when violated!
        ($c-ok (collapse (transform &sc1 (, (read r) (take t) (absent a)) m &sc1)))
        ($c-s1-after (collapse (get-atoms &sc1)))
        (("Res" $m-s1-bag $_v1)
         (SC:exec ("Store" r t) ("Do" ("Commit" r t a m))))
        ($m-s1-after (collection:items "Store" $m-s1-bag))
        ; Negative: absent guard fails (`a` present) -> store unchanged!
        ($c-fail (collapse (transform &sc2 (, (read r) (take t) (absent a)) m &sc2)))
        ($c-s2-after (collapse (get-atoms &sc2)))
        (("Res" $m-s2-bag $_v2)
         (SC:exec ("Store" r t a) ("Do" ("Commit" r t a m))))
        ($m-s2-after (collection:items "Store" $m-s2-bag))
        ; 4b. Write persists across failing branch into next alternative (`Either` + `Empty`),
        ;     while `Once` drops later alternatives (including writes) after first emission!
        ($s3 (new-space))
        ($c-persist (collapse (superpose ((progn (add-atom $s3 w) (empty)) (get-atoms $s3)))))
        (("Res" $m-s3-bag $_v3)
         (SC:exec ("Store")
           ("Either" ("Seq" ("Do" ("Make" w)) ("Empty")) ("Do" ("Read" w)))))
        ($m-s3-after (collection:items "Store" $m-s3-bag))
        ($s4 (new-space))
        ($c-once (collapse (once (superpose ((progn (add-atom $s4 a) hit) (progn (add-atom $s4 b) second))))))
        ($c-s4-after (collapse (get-atoms $s4)))
        (("Res" $m-s4-bag $m-v4)
         (SC:exec ("Store")
           ("Once" ("Either" ("Seq" ("Do" ("Make" a)) ("Val" hit)) ("Seq" ("Do" ("Make" b)) ("Val" second))))))
        ($m-s4-after (collection:items "Store" $m-s4-bag))
        ($_01 (check-bag commit-ok-store-parity      $c-s1-after $m-s1-after))
        ($_02 (check-eq  commit-fail-empty-c         $c-fail     ()))
        ($_03 (check-bag commit-fail-rollback-parity $c-s2-after $m-s2-after))
        ($_04 (check-bag write-persists-across-empty $c-persist  $m-s3-after))
        ($_05 (check-eq  once-drops-second-answer    $c-once     (hit)))
        ($_06 (check-bag once-drops-second-write     $c-s4-after $m-s4-after))
        ($_07 (check-eq  once-module-value-parity    $m-v4       ("VCons" hit ("VNil")))))
   (println! (PART_4_SPACE_COMMIT_C_PARITY_OK)))

; =============================================================================
; Part 5: `MatchBranches.module` vs live CeTTa `case` (`petta_search_machine.c`)
; =============================================================================
!(let* (($c-hit   (collapse (case ("Red")   ((("Red") yes) (("Blue") no) (Empty none)))))
        ($m-hit   (collapse (MB:value ("Case" ("Red")
                    ("MatchArm" ("Red") ("True") ("MatchArm" ("Blue") ("False") ("EmptyArm" ("Nil") ("NoArms"))))))))
        ($c-emp   (collapse (case (empty)   ((("Red") yes) (Empty none)))))
        ($m-emp   (collapse (MB:value ("Case" ("Empty")
                    ("MatchArm" ("Red") ("True") ("EmptyArm" ("False") ("NoArms")))))))
        ; Failing arm body must NOT trigger `EmptyArm` in either C or `.module`!
        ($c-fbody (collapse (case ("Red")   ((("Red") (empty)) (Empty none)))))
        ($m-fbody (collapse (MB:value ("Case" ("Red")
                    ("MatchArm" ("Red") ("Empty") ("EmptyArm" ("False") ("NoArms")))))))
        ; Duplicates preserved in both C and `.module`!
        ($c-dups  (collapse (case (superpose (("Red") ("Red") ("Blue")))
                    ((("Red") ("True")) (("Blue") ("False")) (Empty ("Nil"))))))
        ($m-dups  (collapse (MB:value ("Case" ("Superpose" ("Cons" ("Red") ("Cons" ("Red") ("Cons" ("Blue") ("Nil")))))
                    ("MatchArm" ("Red") ("True") ("MatchArm" ("Blue") ("False") ("EmptyArm" ("Nil") ("NoArms"))))))))
        ($_01 (check-eq  mb-hit-c-vs-mod      (== $c-hit (yes)) (== $m-hit (("True")))))
        ($_02 (check-eq  mb-empty-c-vs-mod    (== $c-emp (none)) (== $m-emp (("False")))))
        ($_03 (check-eq  mb-failbody-c        $c-fbody ()))
        ($_04 (check-eq  mb-failbody-mod      $m-fbody ()))
        ($_05 (check-bag mb-dups-bag-parity   $c-dups  $m-dups))
        ; Guard: 5 + 18 + 6 + 7 + 5 = 41 checks!
        ($_06 (check-eq  total-basis-engine-parity-pass-count (get-state &epass) 41)))
   (println! (PART_5_MATCH_BRANCHES_C_PARITY_OK)))

!(println! (BASIS_ENGINE_PARITY_PASSED))
