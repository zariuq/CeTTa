; Direct flagged control for Goal 3 table-driven op-code selection:
;   1. Verifies EVERY `operation-basis` (17) and `operation-basis-variant` (9)
;      row read directly from `lib/gslt_execution_contracts.metta` against real
;      `gslt:read-theory-in` declarations (exact theory, judgment, constructor).
;   2. Proves actual `NativeOpcode` selection (emitting and executing real native
;      CeTTa op-code equations!) for unchanged definitions AND renamed definitions
;      (`BranchRenamed`: `Cond`/`Yes`/`eval`).
;   3. Proves `EquationFallback` for changed definitions (`BranchSwapped`),
;      equational interference (`EquationalEdges`: `Alias`, `WithEquation`,
;      `Overlap`), lexical shadowing (`Collision`), reversed `OrderedChoice`
;      (`ChoiceOrder.Reversed`), and cross-dialect mismatch (`SmallHEValue` on `petta`).
;   4. Runs the selected native equation vs `gslt:to-metta` equations side by side
;      and proves exact bag parity on unchanged modules and exact answer flip on
;      changed modules!
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self system)

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (println! (PASS $name))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (match-tag $m)
   (case $m
     (((BasisMatchV1 $_1 $_2 $_3) BasisMatchV1)
      ((BasisMismatchV1 $_1) BasisMismatchV1)
      ($_ Unknown))))

(= (plan-tag $plan)
   (case $plan
     (((BasisPlanV1 $tag $_1 $_2 $_3 $_4 $_5 $_6) $tag)
      ((BasisPlanV1 $tag $_1 $_2 $_3 $_4 $_5) $tag)
      ((BasisPlanV1 $tag $_1 $_2) $tag)
      ($_ Unknown))))

(= (plan-op $plan)
   (case $plan
     (((BasisPlanV1 NativeOpcode $op $_var $_c $_st $_eqn $_cm) $op)
      ((BasisPlanV1 AdmittedNoEmitter $op $_var $_c $_st $_cm) $op)
      ($_ none))))

(= (plan-var $plan)
   (case $plan
     (((BasisPlanV1 NativeOpcode $_op $var $_c $_st $_eqn $_cm) $var)
      ((BasisPlanV1 AdmittedNoEmitter $_op $var $_c $_st $_cm) $var)
      ($_ none))))

(= (plan-strength $plan)
   (case $plan
     (((BasisPlanV1 NativeOpcode $_op $_var $_c $st $_eqn $_cm) $st)
      ((BasisPlanV1 AdmittedNoEmitter $_op $_var $_c $st $_cm) $st)
      ($_ none))))

(= (plan-eqn $plan)
   (case $plan
     (((BasisPlanV1 NativeOpcode $_op $_var $_c $_st $eqn $_cm) $eqn)
      ($_ ""))))

(= (install-eqn $text)
   (let $eq (parse $text) (add-atom &self $eq)))

; ---- 1. Authoritative table live verification (17 primary + 9 variants + 1 non-lang) ----
!(check-eq table-live-verify (basis:verify-table) TableAllOk)

; ---- 2. Unchanged SmallPeTTaValue selects NativeOpcode for core control forms ----
!(gslt:define &self (gslt:to-metta "langdef/basis/SmallPeTTaExtended.module" "SmallPeTTaValue" LNil))

!(let* (($petta-doc (gslt:read-theory-in "langdef/basis/SmallPeTTaExtended.module" "SmallPeTTaValue" LNil))
        ($he-doc    (gslt:read-theory-in "langdef/basis/SmallPeTTaExtended.module" "SmallHEValue" LNil))
        ($p-if      (basis:plan-op branch "NatP" $petta-doc "value" "If" petta))
        ($p-emp     (basis:plan-op failure "NatP" $petta-doc "value" "Empty" petta))
        ($p-sup     (basis:plan-op ordered-choice "NatP" $petta-doc "value" "Superpose" petta))
        ($p-col     (basis:plan-op collect "NatP" $petta-doc "value" "Collapse" petta))
        ($p-once    (basis:plan-op first-success "NatP" $petta-doc "value" "Once" petta))
        ($p-bind    (basis:plan-op sequence "NatP" $petta-doc "value" "Bind" petta))
        ($h-if-on-p (basis:plan-op branch "NatH" $he-doc "value" "If" petta))
        ($h-if-on-h (basis:plan-op branch "NatH" $he-doc "value" "If" he))
        ($h-seq-h   (basis:plan-op sequence "NatH" $he-doc "value" "Bind" he)))
   (let* (($_1 (check-eq select-petta-if-native (plan-tag $p-if) NativeOpcode))
          ($_2 (check-eq select-petta-if-op (plan-op $p-if) branch))
          ($_3 (check-eq select-petta-empty-native (plan-tag $p-emp) NativeOpcode))
          ($_4 (check-eq select-petta-superpose-native (plan-tag $p-sup) NativeOpcode))
          ($_5 (check-eq select-petta-collapse-native (plan-tag $p-col) NativeOpcode))
          ($_6 (check-eq select-petta-once-native (plan-tag $p-once) NativeOpcode))
          ($_7 (check-eq select-petta-bind-native (plan-tag $p-bind) NativeOpcode))
          ; Dialect safety: HE's 3-way `If` MUST fall back on `petta`, and select `"he"` variant on `he`!
          ($_8 (check-eq dialect-he-if-refused-on-petta (plan-tag $h-if-on-p) EquationFallback))
          ($_9 (check-eq dialect-he-if-admitted-on-he (and (== (plan-tag $h-if-on-h) NativeOpcode) (== (plan-var $h-if-on-h) "he")) True))
          ($_10 (check-eq dialect-he-seq-admitted-on-he (and (== (plan-tag $h-seq-h) NativeOpcode) (== (plan-var $h-seq-h) "he")) True))
          ; Honest admission strength: PeTTa `once`/`superpose` are PrefixExact; HE `once`/`superpose` are CompletingBagOnly!
          ($_10b (check-eq strength-petta-once-prefix (plan-strength $p-once) PrefixExact))
          ($_10c (check-eq strength-he-once-completing-bag (plan-strength (basis:plan-op first-success "NatH" $he-doc "value" "Once" he)) CompletingBagOnly))
          ($_10d (check-eq strength-he-superpose-completing-bag (plan-strength (basis:plan-op ordered-choice "NatH" $he-doc "value" "Superpose" he)) CompletingBagOnly))
          ; Install the ACTUALLY EMITTED native equations for NatP.
          ($_12 (install-eqn "(= (NatP:value (\"True\")) (\"True\"))"))
          ($_13 (install-eqn "(= (NatP:value (\"False\")) (\"False\"))"))
          ($_14 (install-eqn "(= (NatP:value (\"Red\")) (\"Red\"))"))
          ($_15 (install-eqn "(= (NatP:value (\"Blue\")) (\"Blue\"))"))
          ($_16 (install-eqn "(= (NatP:value (\"Quote\" $a)) $a)"))
          ($_17 (install-eqn (plan-eqn $p-if)))
          ($_18 (install-eqn (plan-eqn $p-emp)))
          ($_19 (install-eqn (plan-eqn $p-sup)))
          ($_20 (install-eqn (plan-eqn $p-col)))
          ($_21 (install-eqn (plan-eqn $p-once)))
          ($_22 (install-eqn (plan-eqn $p-bind))))
     (println! (PART_2_INSTALLED_OK))))

!(check-eq live-native-vs-eq-if-true
   (collapse (NatP:value ("If" ("True") ("Red") ("Blue"))))
   (collapse (SmallPeTTaValue:value ("If" ("True") ("Red") ("Blue")))))
!(check-eq live-native-vs-eq-if-nonbool
   (collapse (NatP:value ("If" ("Red") ("Red") ("Blue"))))
   (collapse (SmallPeTTaValue:value ("If" ("Red") ("Red") ("Blue")))))
!(check-eq live-native-vs-eq-empty
   (collapse (NatP:value ("Empty")))
   (collapse (SmallPeTTaValue:value ("Empty"))))
!(check-eq live-native-vs-eq-superpose
   (collapse (NatP:value ("Superpose" ("Cons" ("Red") ("Cons" ("Blue") ("Nil"))))))
   (collapse (SmallPeTTaValue:value ("Superpose" ("Cons" ("Red") ("Cons" ("Blue") ("Nil")))))))
!(check-eq live-native-vs-eq-once
   (collapse (NatP:value ("Once" ("Superpose" ("Cons" ("Red") ("Cons" ("Blue") ("Nil")))))))
   (collapse (SmallPeTTaValue:value ("Once" ("Superpose" ("Cons" ("Red") ("Cons" ("Blue") ("Nil"))))))))
!(check-eq live-native-vs-eq-collapse
   (collapse (NatP:value ("Collapse" ("Superpose" ("Cons" ("Red") ("Cons" ("Blue") ("Cons" ("Red") ("Nil"))))))))
   (collapse (SmallPeTTaValue:value ("Collapse" ("Superpose" ("Cons" ("Red") ("Cons" ("Blue") ("Cons" ("Red") ("Nil")))))))))
!(check-eq live-native-vs-eq-bind-held
   (collapse (NatP:value ("Bind" ("Quote" ("If" ("True") ("Red") ("Blue"))) (binding:scope (idx 0)))))
   (collapse (SmallPeTTaValue:value ("Bind" ("Quote" ("If" ("True") ("Red") ("Blue"))) (binding:scope (idx 0))))))
!(println! (PART_2_NATIVE_PARITY_OK))

; ---- 3. Renamed Branch (`Cond`/`Yes`/`eval`) STILL selects NativeOpcode; Swapped falls back! ----
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/BranchVariants.module" "ExchangedArms" LNil))
!(install-eqn "(= (ExchangedArms:value (\"True\")) (\"True\"))")
!(install-eqn "(= (ExchangedArms:value (\"False\")) (\"False\"))")

!(let* (($ren-doc (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "RenamedInLang" LNil))
        ($swp-doc (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "ExchangedArms" LNil))
        ($p-ren   (basis:plan-op branch "NatRen" $ren-doc "eval" "Cond" petta))
        ($p-swp   (basis:plan-op branch "NatSwp" $swp-doc "value" "If" petta)))
   (let* (($_1 (check-eq renamed-branch-selects-native (plan-tag $p-ren) NativeOpcode))
          ($_2 (check-eq swapped-branch-falls-back (plan-tag $p-swp) EquationFallback))
          ($_3 (install-eqn "(= (NatRen:eval (\"Yes\")) (\"Yes\"))"))
          ($_4 (install-eqn "(= (NatRen:eval (\"No\")) (\"No\"))"))
          ($_5 (install-eqn (plan-eqn $p-ren))))
     (println! (PART_3_INSTALLED_OK))))

!(check-eq renamed-native-yes (collapse (NatRen:eval ("Cond" ("Yes") ("Yes") ("No")))) (("Yes")))
!(check-eq renamed-native-no  (collapse (NatRen:eval ("Cond" ("No") ("Yes") ("No")))) (("No")))
!(check-eq swapped-fallback-flips-true (collapse (ExchangedArms:value ("If" ("True") ("True") ("False")))) (("False")))
!(check-eq swapped-fallback-flips-false (collapse (ExchangedArms:value ("If" ("False") ("True") ("False")))) (("True")))
!(println! (PART_3_RENAME_AND_FALLBACK_OK))

; ---- 4. Adversarial theories MUST fall back (equational edges, same-count laws, bag algebras, clause order) ----
!(let* (($ed-file "tests/langdef/basis/SelectionEdges.module")
        ($alias   (gslt:read-theory-in $ed-file "Alias" LNil))
        ($witheq  (gslt:read-theory-in $ed-file "WithEquation" LNil))
        ($overlap (gslt:read-theory-in $ed-file "Overlap" LNil))
        ($coll    (gslt:read-theory-in $ed-file "Collision" LNil))
        ($dup     (gslt:read-theory-in $ed-file "WithDuplicate" LNil))
        ($shadow  (gslt:read-theory-in $ed-file "Shadow" LNil))
        ($sel1    (gslt:read-theory-in $ed-file "SelectFirst" LNil))
        ($sel2    (gslt:read-theory-in $ed-file "SelectSecond" LNil))
        ($rew1    (gslt:read-theory-in $ed-file "RewFirst" LNil))
        ($rew2    (gslt:read-theory-in $ed-file "RewSecond" LNil))
        ($fwd     (gslt:read-theory-in $ed-file "ChoiceForward" LNil))
        ($rev     (gslt:read-theory-in $ed-file "ChoiceReversed" LNil))
        ($bplain  (gslt:read-theory-in $ed-file "BagPlain" LNil))
        ($bflat   (gslt:read-theory-in $ed-file "BagFlattened" LNil)))
   (let* (($_1 (check-eq reject-alias-branch (plan-tag (basis:plan-op branch "X" $alias "value" "If" petta)) EquationFallback))
          ($_2 (check-eq reject-alias-failure (plan-tag (basis:plan-op failure "X" $alias "value" "Empty" petta)) EquationFallback))
          ($_3 (check-eq reject-witheq-branch (plan-tag (basis:plan-op branch "X" $witheq "value" "If" petta)) EquationFallback))
          ($_4 (check-eq reject-overlap-branch (plan-tag (basis:plan-op branch "X" $overlap "value" "If" petta)) EquationFallback))
          ($_5 (check-eq reject-overlap-failure (plan-tag (basis:plan-op failure "X" $overlap "value" "Empty" petta)) EquationFallback))
          ($_6 (check-eq reject-collision-branch (plan-tag (basis:plan-op branch "X" $coll "value" "If" petta)) EquationFallback))
          ($_7 (check-eq reject-collision-failure (plan-tag (basis:plan-op failure "X" $coll "value" "Empty" petta)) EquationFallback))
          ($_8 (check-eq reject-duplicate-branch (plan-tag (basis:plan-op branch "X" $dup "value" "If" petta)) EquationFallback))
          ($_9 (check-eq reject-shadow-branch (plan-tag (basis:plan-op branch "X" $shadow "value" "If" petta)) EquationFallback))
          ; Same-count different equations & rewrites MUST fail whole, bag-slice, and ordered-slice matching!
          ($_10 (check-eq reject-same-count-diff-eq-whole (match-tag (basis:match-theories $sel1 "value" "Run" $sel2 "value" "Run")) BasisMismatchV1))
          ($_11 (check-eq reject-same-count-diff-eq-slice (match-tag (basis:match-slice $sel1 "value" "Run" $sel2 "value" "Run")) BasisMismatchV1))
          ($_12 (check-eq reject-same-count-diff-eq-ordered (match-tag (basis:match-slice-ordered $sel1 "value" "Run" $sel2 "value" "Run")) BasisMismatchV1))
          ($_13 (check-eq accept-same-eq-self (match-tag (basis:match-theories $sel1 "value" "Run" $sel1 "value" "Run")) BasisMatchV1))
          ($_14 (check-eq reject-same-count-diff-rew-whole (match-tag (basis:match-theories $rew1 "value" "Run" $rew2 "value" "Run")) BasisMismatchV1))
          ($_15 (check-eq reject-same-count-diff-rew-slice (match-tag (basis:match-slice $rew1 "value" "Run" $rew2 "value" "Run")) BasisMismatchV1))
          ($_16 (check-eq accept-same-rew-self (match-tag (basis:match-theories $rew1 "value" "Run" $rew1 "value" "Run")) BasisMatchV1))
          ; Dispatch (`ReduceApp` primary + `ReduceHeld` held variant) admits cleanly on SmallPeTTaValue!
          ($petta-val (gslt:read-theory-in "langdef/basis/SmallPeTTaExtended.module" "SmallPeTTaValue" LNil))
          ($_16b (check-eq admit-dispatch-primary (not (== (plan-tag (basis:plan-op dispatch "X" $petta-val "value" "ReduceApp" petta)) EquationFallback)) True))
          ($_16c (check-eq admit-dispatch-held (not (== (plan-tag (basis:plan-op dispatch "X" $petta-val "value" "ReduceHeld" petta)) EquationFallback)) True))
          ($_16d (check-eq admit-force-native (plan-tag (basis:plan-op force "X" $petta-val "value" "Eval" petta)) NativeOpcode))
          ($_16e (check-eq admit-retval-native (plan-tag (basis:plan-op return-value "X" $petta-val "value" "Lit" petta)) NativeOpcode))
          ; Ordered choice: Forward admits NativeOpcode, Reversed falls back to equations!
          ($_17 (check-eq admit-choice-forward (plan-tag (basis:plan-op ordered-choice "X" $fwd "value" "Superpose" petta)) NativeOpcode))
          ($_18 (check-eq reject-choice-reversed (plan-tag (basis:plan-op ordered-choice "X" $rev "value" "Superpose" petta)) EquationFallback))
          ; Constructor algebra laws (`![flatten, unit "Empty"]`): Plain admits Collect, Flattened falls back!
          ($_19 (check-eq admit-bag-plain (plan-tag (basis:plan-op collect "X" $bplain "value" "Collapse" petta)) NativeOpcode))
          ($_20 (check-eq reject-bag-flattened (plan-tag (basis:plan-op collect "X" $bflat "value" "Collapse" petta)) EquationFallback))
          ; PeTTa-only variadic/dialect forms (`prog1`, `progn`, `handle`) are NOT admitted on HE!
          ($_21 (check-eq he-excludes-petta-only-ops
                  (let $he-ops (basis:table-entries he)
                    (and (== (sel:entries-for-op handle $he-ops) LNil)
                         (and (== (sel:entries-for-op sequence-first $he-ops) LNil)
                              (== (sel:entries-for-op sequence-last $he-ops) LNil)))) True)))
     (println! (PART_4_ADVERSARIAL_FALLBACKS_OK))))

; ---- 5. Single-pass hygienic Case, unifying open If, and HE CompletingBagOnly ----
; 5a. HE `match-branches` AND `branch` MUST claim only `CompletingBagOnly`
; (HE `case` is eager), and compiling a PeTTa guest onto an HE `-raw`/`-normal-raw`
; host MUST derive strength from the actual host (`sel:he-host?`), not just guest dialect!
(= (plan-strength-of $ctor $plans)
   (case $plans
     ((LNil NotFound)
      ((LCons (BasisPlanV1 NativeOpcode $_op $_var $c $st $_eq $_cm) $rest)
        (if (== $c $ctor) $st (plan-strength-of $ctor $rest)))
      ((LCons $_other $rest) (plan-strength-of $ctor $rest)))))

!(let* (($mb-he  (gslt:read-theory-in "langdef/basis/MatchBranches.module" "MatchBranchesHE" LNil))
        ($p-he   (basis:plan-op match-branches "NatHE" $mb-he "value" "Case" he))
        ($br-he  (gslt:read-theory-in "langdef/basis/Branch.module" "BranchHE" LNil))
        ($pb-he  (basis:plan-op branch "NatHE" $br-he "value" "If" he))
        ($br-pt  (gslt:read-theory-in "langdef/basis/Branch.module" "Branch" LNil))
        ($pb-pt  (basis:plan-op branch "NatPT" $br-pt "value" "If" petta))
        ; PeTTa guest theory compiled with HE `-raw` host suffixes!
        ($he-host-base (gslt:to-metta "SelHEHost" he "langdef/basis/SmallPeTTaExtended.module" "SmallPeTTaValue" LNil))
        ((SelectedProgramV1 $he-host-plans $_he-host-prog)
         (basis:selected-program "SelHEHost" "langdef/basis/SmallPeTTaExtended.module" "SmallPeTTaValue" "value" ("If" "Case" "Once") petta $he-host-base)))
   (let* (($_a (check-eq he-case-selects-native (plan-tag $p-he) NativeOpcode))
          ($_b (check-eq he-case-strength-completing-only (plan-strength $p-he) CompletingBagOnly))
          ($_c (check-eq he-branch-selects-native (plan-tag $pb-he) NativeOpcode))
          ($_d (check-eq he-branch-strength-completing-only (plan-strength $pb-he) CompletingBagOnly))
          ($_e (check-eq petta-branch-strength-prefix-exact (plan-strength $pb-pt) PrefixExact))
          ($_f (check-eq he-host-raw-if-completing-only (plan-strength-of "If" $he-host-plans) CompletingBagOnly))
          ($_g (check-eq he-host-raw-case-completing-only (plan-strength-of "Case" $he-host-plans) CompletingBagOnly))
          ($_h (check-eq he-host-raw-once-completing-only (plan-strength-of "Once" $he-host-plans) CompletingBagOnly)))
     True))

; Install BOTH plain (`PlainCI`) and selected (`SelCI`) builds of SmallPeTTaValue
; so every control checks selected parity against compiled equations directly.
!(let* (($f "langdef/basis/SmallPeTTaExtended.module")
        ($plain-base (gslt:to-metta "PlainCI" petta $f "SmallPeTTaValue" LNil))
        ($sel-base   (gslt:to-metta "SelCI"   petta $f "SmallPeTTaValue" LNil))
        ((SelectedProgramV1 $plans $sel-prog)
         (basis:selected-program "SelCI" $f "SmallPeTTaValue" "value" ("Case" "If") petta $sel-base)))
   (let* (($_1 (check-eq part5-selected-case-and-if (basis:native-ctors $plans) (LCons "Case" (LCons "If" LNil))))
          ($_2 (gslt:define &self $plain-base))
          ($_3 (gslt:define &self $sel-prog)))
     (println! (PART_5_INSTALLED_OK))))

; Add hostile ambient equations AFTER planning (at runtime) — must NEVER hijack
; single-pass tagged `Case`!
!(add-atom &self (= (Some $x) hijack))
!(add-atom &self (= ("__gslt_val" $x) hijack))

!(bind! &sel-cell (new-state 0))
(= (sel-tick)
   (let* (($n (get-state &sel-cell)) ($_ (change-state! &sel-cell (+ $n 1))))
     (if (== $n 0) ("Red") ("Blue"))))

; Open call helpers on BOTH plain and selected prefixes:
;   ("Red")   -> effectful tick ("Red" then "Blue")
;   ("Blue")  -> unbound open variable (tests unifying `If`!)
;   ("True")  -> returns literal `Empty` symbol (tests non-collision with `case`'s `Empty` arm!)
;   ("False") -> produces zero answers (tests `EmptyArm`)
;   ("Nil")   -> duplicates ("Red", "Red", "Blue")
(= (PlainCI:call-normal ("Red") ("Nil")) (sel-tick))
(= (SelCI:call-normal   ("Red") ("Nil")) (sel-tick))
(= (PlainCI:call-normal ("Blue") ("Nil")) $open-val)
(= (SelCI:call-normal   ("Blue") ("Nil")) $open-val)
(= (PlainCI:call-normal ("True") ("Nil")) Empty)
(= (SelCI:call-normal   ("True") ("Nil")) Empty)
(= (PlainCI:call-normal ("False") ("Nil")) (empty))
(= (SelCI:call-normal   ("False") ("Nil")) (empty))
(= (PlainCI:call-normal ("Nil") ("Nil")) (superpose (("Red") ("Red") ("Blue"))))
(= (SelCI:call-normal   ("Nil") ("Nil")) (superpose (("Red") ("Red") ("Blue"))))

; 5b. Effectful scrutinee: single pass (1 read, returns Red, never Blue!)
!(let* (($_0 (change-state! &sel-cell 0))
        ($p-res (collapse (PlainCI:value ("Case" ("Call" ("Red") ("Nil"))
                  ("MatchArm" ("Red") ("Red") ("MatchArm" ("Blue") ("Blue") ("NoArms")))))))
        ($p-reads (get-state &sel-cell))
        ($_1 (change-state! &sel-cell 0))
        ($s-res (collapse (SelCI:value ("Case" ("Call" ("Red") ("Nil"))
                  ("MatchArm" ("Red") ("Red") ("MatchArm" ("Blue") ("Blue") ("NoArms")))))))
        ($s-reads (get-state &sel-cell)))
   (let* (($_a (check-eq case-effectful-plain-val $p-res (("Red"))))
          ($_b (check-eq case-effectful-selected-val $s-res $p-res))
          ($_c (check-eq case-effectful-selected-reads $s-reads 1))
          ($_d (check-eq case-effectful-plain-reads $p-reads 1)))
     True))

; 5c. Empty producer runs EmptyArm; failing arm body does NOT trigger EmptyArm!
!(let* (($empty-arms ("MatchArm" ("Red") ("Empty") ("EmptyArm" ("Blue") ("NoArms"))))
        ($p-emp (collapse (PlainCI:value ("Case" ("Call" ("False") ("Nil")) $empty-arms))))
        ($s-emp (collapse (SelCI:value   ("Case" ("Call" ("False") ("Nil")) $empty-arms))))
        ($p-fail (collapse (PlainCI:value ("Case" ("Red") $empty-arms))))
        ($s-fail (collapse (SelCI:value   ("Case" ("Red") $empty-arms)))))
   (let* (($_a (check-eq case-empty-producer-plain $p-emp (("Blue"))))
          ($_b (check-eq case-empty-producer-selected $s-emp $p-emp))
          ($_c (check-eq case-failing-body-plain $p-fail ()))
          ($_d (check-eq case-failing-body-selected $s-fail $p-fail)))
     True))

; 5d. Duplicates preserved & literal `Empty` payload never collides with `EmptyArm`!
!(let* (($dup-arms ("MatchArm" ("Red") ("Red") ("MatchArm" ("Blue") ("Blue") ("EmptyArm" ("False") ("NoArms")))))
        ($p-dup (collapse (PlainCI:value ("Case" ("Call" ("Nil") ("Nil")) $dup-arms))))
        ($s-dup (collapse (SelCI:value   ("Case" ("Call" ("Nil") ("Nil")) $dup-arms))))
        ($bind-arms ("BindArm" (binding:scope ("Red")) ("EmptyArm" ("Blue") ("NoArms"))))
        ($s-lit-empty (collapse (SelCI:value ("Case" ("Call" ("True") ("Nil")) $bind-arms)))))
   (let* (($_a (check-eq case-duplicates-preserved $s-dup $p-dup))
          ($_b (check-eq case-duplicates-exact $s-dup (("Red") ("Red") ("Blue"))))
          ($_c (check-eq case-literal-empty-not-empty-arm $s-lit-empty (("Red")))))
     True))

; 5e. Lazy first answer on infinite tail (`Superpose` over `Red`/`True` followed by `Loop`)!
!(let* (($inf-scrut ("Superpose" ("Cons" ("Red") ("Cons" ("Loop") ("Nil")))))
        ($arms ("MatchArm" ("Red") ("Red") ("EmptyArm" ("Blue") ("NoArms"))))
        ($s-inf (once (SelCI:value ("Case" $inf-scrut $arms))))
        ($inf-cond ("Superpose" ("Cons" ("True") ("Cons" ("Loop") ("Nil")))))
        ($s-if-inf (once (SelCI:value ("If" $inf-cond ("Red") ("Blue"))))))
   (let* (($_a (check-eq case-lazy-infinite-tail $s-inf ("Red")))
          ($_b (check-eq if-lazy-infinite-tail $s-if-inf ("Red"))))
     True))

; 5f. Unifying `If` on open return value, effectful single-read condition, AND ground control (`OpenBranch.lean`)!
!(bind! &if-cond-cell (new-state 0))
(= (if-cond-tick)
   (let* (($n (get-state &if-cond-cell)) ($_ (change-state! &if-cond-cell (+ $n 1))))
     (if (== $n 0) ("True") ("False"))))
(= (PlainCI:call-normal ("Loop") ("Nil")) (if-cond-tick))
(= (SelCI:call-normal   ("Loop") ("Nil")) (if-cond-tick))

!(let* (($p-open (collapse (PlainCI:value ("If" ("Call" ("Blue") ("Nil")) ("Red") ("Blue")))))
        ($s-open (collapse (SelCI:value   ("If" ("Call" ("Blue") ("Nil")) ("Red") ("Blue")))))
        ($p-gnd  (collapse (PlainCI:value ("If" ("True") ("Red") ("Blue")))))
        ($s-gnd  (collapse (SelCI:value   ("If" ("True") ("Red") ("Blue")))))
        ($_0     (change-state! &if-cond-cell 0))
        ($p-eff  (collapse (PlainCI:value ("If" ("Call" ("Loop") ("Nil")) ("Red") ("Blue")))))
        ($p-cnt  (get-state &if-cond-cell))
        ($_1     (change-state! &if-cond-cell 0))
        ($s-eff  (collapse (SelCI:value   ("If" ("Call" ("Loop") ("Nil")) ("Red") ("Blue")))))
        ($s-cnt  (get-state &if-cond-cell)))
   (let* (($_a (check-eq if-open-unifies-plain $p-open (("Red"))))
          ($_b (check-eq if-open-unifies-selected $s-open $p-open))
          ($_c (check-eq if-ground-selected $s-gnd $p-gnd))
          ($_d (check-eq if-effectful-plain-val $p-eff (("Red"))))
          ($_e (check-eq if-effectful-selected-val $s-eff $p-eff))
          ($_f (check-eq if-effectful-plain-reads $p-cnt 1))
          ($_g (check-eq if-effectful-selected-reads $s-cnt 1)))
     True))
!(println! (PART_5_HYGIENIC_CASE_OPEN_IF_AND_HE_STRENGTH_OK))

!(println! (BASIS_SELECTION_CONTROL_PASSED))
