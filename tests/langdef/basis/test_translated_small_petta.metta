; End-to-end execution of `langdef/basis/SmallPeTTaExtended.module` compiled
; directly through `lib/gslt_petta.metta` (`gslt:to-metta` + `gslt:define`)!
; Verifies EVERY PeTTa vs HE difference on the actual generated equations:
;   1. Bound variables hold `(Quote u)` in PeTTa vs raw `u` in HE across
;      `Sequence` (`Bind`), `SequenceMany` (`LetStar`), `MatchBranches` (`Case`),
;      `Invoke` (`evalArgs`), and `Handle` (`Bind` with `(Val u)` vs `u`).
;   2. `Eval` forces a held `(Quote ...)` term once in PeTTa.
;   3. `Branch` (non-True takes else) vs `BranchHE` (undecided `If` stays held);
;      unchosen branch never runs (`Loop`).
;   4. `Collapse` (bag with multiplicities) & `Once` (skips `Loop`).
;   5. `Prog1`, `Progn`, `Function`/`Return`/`NoReturn`, `Case` (`MatchArm`, `BindArm`,
;      `EmptyArm`, first-match commit with no fallthrough on failing body).
;   6. `SmallPeTTaErrors` (error ends search, `Three` never runs, `(Val (Raise ...))`
;      held) vs `SmallHEErrors` (siblings keep running, raw `u` re-evaluates).
;   7. `SmallPeTTaSpaces` vs `SmallHESpaces` (atomic `Commit`, `CommitTakeTwo`
;      all-or-nothing, write stays on `Empty` failure, unchosen `If` skips write).
!(import! &self (library gslt_petta))
!(import! &self system)

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (println! (PASS $name))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (mset-remove $x $xs)
   (if (== $xs ()) None
       (let ($h $t) (decons-atom $xs)
         (if (binding:same $h $x) (Some $t)
             (case (mset-remove $x $t)
               (((Some $r) (let $c (cons-atom $h $r) (Some $c)))
                (None None)))))))

(= (mset-eq $xs $ys)
   (if (== $xs ()) (== $ys ())
       (let ($h $t) (decons-atom $xs)
         (case (mset-remove $h $ys)
           (((Some $ys2) (mset-eq $t $ys2))
            (None False))))))

(= (bag-eq $xs $ys) (mset-eq $xs $ys))

(= (bag-term-eq $head $got-list $expected-elems)
   (if (== $got-list ()) False
       (let ($item $rest) (decons-atom $got-list)
         (if (not (== $rest ())) False
             (let ($h $elems) (decons-atom $item)
               (and (== $h $head) (mset-eq $elems $expected-elems)))))))

(= (res-store-vals-eq $got-list $expected-facts $expected-vals)
   (if (== $got-list ()) False
       (let ($item $rest) (decons-atom $got-list)
         (if (not (== $rest ())) False
             (case $item
               ((("Res" $store $vals)
                 (let ($sh $facts) (decons-atom $store)
                   (and (== $sh "Store")
                        (and (mset-eq $facts $expected-facts)
                             (binding:same $vals $expected-vals)))))
                ($_ False)))))))

; Compile and define all 6 composed theories directly from SmallPeTTaExtended.module!
!(gslt:define &self (gslt:to-metta "langdef/basis/SmallPeTTaExtended.module" "SmallPeTTaValue" LNil))
!(gslt:define &self (gslt:to-metta "langdef/basis/SmallPeTTaExtended.module" "SmallHEValue" LNil))
!(gslt:define &self (gslt:to-metta "langdef/basis/SmallPeTTaExtended.module" "SmallPeTTaErrors" LNil))
!(gslt:define &self (gslt:to-metta "langdef/basis/SmallPeTTaExtended.module" "SmallHEErrors" LNil))
!(gslt:define &self (gslt:to-metta "langdef/basis/SmallPeTTaExtended.module" "SmallPeTTaSpaces" LNil))
!(gslt:define &self (gslt:to-metta "langdef/basis/SmallPeTTaExtended.module" "SmallHESpaces" LNil))

; ---- 1. PeTTa `(Quote u)` vs HE raw `u` across Bind, LetStar, Case, evalArgs ----

; `(Bind (Quote (If True Red Blue)) ^x.x)`: PeTTa keeps held term, HE evaluates to Red!
!(check-eq tr-bind-petta-holds-value
   (collapse (SmallPeTTaValue:value ("Bind" ("Quote" ("If" ("True") ("Red") ("Blue"))) (binding:scope (idx 0)))))
   (("If" ("True") ("Red") ("Blue"))))

!(check-eq tr-bind-he-reevaluates
   (collapse (SmallHEValue:value ("Bind" ("Quote" ("If" ("True") ("Red") ("Blue"))) (binding:scope (idx 0)))))
   (("Red")))

; `(Bind (Quote (If True Red Blue)) ^x.(Eval x))`: PeTTa forces the held code with Eval!
!(check-eq tr-bind-petta-eval-forces-held
   (collapse (SmallPeTTaValue:value ("Bind" ("Quote" ("If" ("True") ("Red") ("Blue"))) (binding:scope ("Eval" (idx 0))))))
   (("Red")))

; `(LetStar (BindNext (Quote (If True Red Blue)) ^x.(BindDone x)))`: PeTTa holds, HE evaluates!
!(check-eq tr-letstar-petta-holds-value
   (collapse (SmallPeTTaValue:value ("LetStar" ("BindNext" ("Quote" ("If" ("True") ("Red") ("Blue"))) (binding:scope ("BindDone" (idx 0)))))))
   (("If" ("True") ("Red") ("Blue"))))

!(check-eq tr-letstar-he-reevaluates
   (collapse (SmallHEValue:value ("LetStar" ("BindNext" ("Quote" ("If" ("True") ("Red") ("Blue"))) (binding:scope ("BindDone" (idx 0)))))))
   (("Red")))

; `(Case (Quote (If True Red Blue)) (BindArm ^x.x NoArms))`: PeTTa holds, HE evaluates!
!(check-eq tr-case-bind-petta-holds-value
   (collapse (SmallPeTTaValue:value ("Case" ("Quote" ("If" ("True") ("Red") ("Blue"))) ("BindArm" (binding:scope (idx 0)) ("NoArms")))))
   (("If" ("True") ("Red") ("Blue"))))

!(check-eq tr-case-bind-he-reevaluates
   (collapse (SmallHEValue:value ("Case" ("Quote" ("If" ("True") ("Red") ("Blue"))) ("BindArm" (binding:scope (idx 0)) ("NoArms")))))
   (("Red")))

; `evalArgs`: PeTTa wraps evaluated arguments in `(Quote u)`, HE leaves raw `u`!
!(check-eq tr-evalargs-petta-quotes
   (collapse (SmallPeTTaValue:evalArgs ("Cons" ("Quote" ("If" ("True") ("Red") ("Blue"))) ("Nil"))))
   (("Cons" ("Quote" ("If" ("True") ("Red") ("Blue"))) ("Nil"))))

!(check-eq tr-evalargs-he-raw
   (collapse (SmallHEValue:evalArgs ("Cons" ("Quote" ("If" ("True") ("Red") ("Blue"))) ("Nil"))))
   (("Cons" ("If" ("True") ("Red") ("Blue")) ("Nil"))))

; ---- 2. Branch vs BranchHE + unchosen arm never runs ----

!(check-eq tr-if-nonbool-petta
   (collapse (SmallPeTTaValue:value ("If" ("Red") ("Red") ("Blue"))))
   (("Blue")))

!(check-eq tr-if-nonbool-he
   (collapse (SmallHEValue:value ("If" ("Red") ("Red") ("Blue"))))
   (("If" ("Red") ("Red") ("Blue"))))

!(check-eq tr-if-unchosen-loop-skipped
   (collapse (SmallPeTTaValue:value ("If" ("True") ("Red") ("Loop"))))
   (("Red")))

; HE single-step `Eval` (`ForceHEOf` + `step`): evaluates 1 `If` step only!
!(check-eq tr-he-eval-if-single-step
   (collapse (SmallHEValue:value ("Eval" ("If" ("True") ("Red") ("Blue")))))
   (("Red")))

!(check-eq tr-he-eval-nested-if-stops-after-one
   (collapse (SmallHEValue:value ("Eval" ("If" ("True") ("If" ("True") ("Red") ("Blue")) ("Blue")))))
   (("If" ("True") ("Red") ("Blue"))))

!(check-eq tr-he-eval-unreduced-cond-held
   (collapse (SmallHEValue:value ("Eval" ("If" ("If" ("True") ("True") ("False")) ("Red") ("Blue")))))
   (("If" ("If" ("True") ("True") ("False")) ("Red") ("Blue"))))

; ---- 3. Collapse (multiset bag) & Once (lazy prefix vs host HE eager superpose) ----

!(check-eq tr-collapse-bag-multiset
   (bag-term-eq "Bag"
     (collapse (SmallPeTTaValue:value ("Collapse" ("Superpose" ("Cons" ("Red") ("Cons" ("Blue") ("Cons" ("Red") ("Nil"))))))))
     (("Blue") ("Red") ("Red"))) True)

!(check-eq tr-collapse-empty
   (bag-term-eq "Bag" (collapse (SmallPeTTaValue:value ("Collapse" ("Empty")))) ()) True)

!(check-eq tr-once-finite
   (collapse (SmallPeTTaValue:value ("Once" ("Superpose" ("Cons" ("Red") ("Cons" ("Blue") ("Nil")))))))
   (("Red")))

; Host operational distinction: PeTTa's native `once` over `superpose` is a
; lazy prefix (never enters `Loop`), whereas HE's host `once`/`superpose`
; collects eagerly; we record an explicit SKIP on HE (never PASS!) and verify
; true lazy prefix termination on BOTH hosts below in `SmallPeTTaSpaces`/`SmallHESpaces`!
!(if (== (gslt:dialect) petta)
     (check-eq tr-once-skips-loop-host-petta
       (collapse (SmallPeTTaValue:value ("Once" ("Superpose" ("Cons" ("Red") ("Cons" ("Loop") ("Nil")))))))
       (("Red")))
     (println! (SKIP tr-once-skips-loop-host-he-eager-superpose)))

; ---- 4. Prog1, Progn, Function/Return, Case EmptyArm & no-fallthrough ----

!(check-eq tr-prog1-bag-product
   (bag-eq (collapse (SmallPeTTaValue:value ("Prog1" ("Cons" ("Superpose" ("Cons" ("Red") ("Cons" ("Blue") ("Nil"))))
                                                             ("Cons" ("Superpose" ("Cons" ("True") ("Cons" ("False") ("Nil")))) ("Nil"))))))
           (("Blue") ("Blue") ("Red") ("Red"))) True)

!(check-eq tr-progn-fail-kills
   (collapse (SmallPeTTaValue:value ("Progn" ("Cons" ("Empty") ("Cons" ("Red") ("Nil"))))))
   ())

!(check-eq tr-function-return-held
   (collapse (SmallPeTTaValue:value ("Function" ("Return" ("If" ("True") ("Red") ("Blue"))))))
   (("If" ("True") ("Red") ("Blue"))))

!(check-eq tr-function-no-return
   (collapse (SmallPeTTaValue:value ("Function" ("Red"))))
   (("NoReturn" ("Red") ("Red"))))

!(check-eq tr-case-no-fallthrough-on-empty-body
   (collapse (SmallPeTTaValue:value ("Case" ("Red") ("MatchArm" ("Red") ("Empty") ("BindArm" (binding:scope ("Blue")) ("NoArms"))))))
   ())

!(check-eq tr-case-empty-arm
   (collapse (SmallPeTTaValue:value ("Case" ("Empty") ("MatchArm" ("Red") ("Red") ("EmptyArm" ("Blue") ("NoArms"))))))
   (("Blue")))

; ---- 5. SmallPeTTaErrors vs SmallHEErrors (lazy delimited abort + nested catch!) ----

!(check-eq tr-handle-petta-aborts-3
   (collapse (SmallPeTTaErrors:eval ("Catch" ("Either" ("Val" ("One")) ("Either" ("Raise" ("BadAdd")) ("Val" ("Three")))))))
   (("ResDone" ("VCons" ("One") ("VCons" ("ErrVal" ("BadAdd")) ("VNil"))))))

!(check-eq tr-handle-he-keeps-3
   (collapse (SmallHEErrors:eval ("Catch" ("Either" ("Val" ("One")) ("Either" ("Raise" ("BadAdd")) ("Val" ("Three")))))))
   (("ResDone" ("VCons" ("One") ("VCons" ("ErrVal" ("BadAdd")) ("VCons" ("Three") ("VNil")))))))

!(check-eq tr-handle-petta-delimits-outer-3
   (collapse (SmallPeTTaErrors:eval ("Either" ("Catch" ("Raise" ("BadAdd"))) ("Val" ("Three")))))
   (("ResDone" ("VCons" ("ErrVal" ("BadAdd")) ("VCons" ("Three") ("VNil"))))))

; Nested catch: continuation error stops older siblings from an exited inner catch!
!(check-eq tr-handle-petta-nested-catch-stops-two
   (collapse (SmallPeTTaErrors:eval ("Catch" ("Bind" ("Catch" ("Either" ("Val" ("One")) ("Val" ("Two")))) (binding:scope ("Either" (idx 0) ("Raise" ("BadAdd"))))))))
   (("ResDone" ("VCons" ("One") ("VCons" ("ErrVal" ("BadAdd")) ("VNil"))))))

; Lazy nested catch: terminates immediately without ever touching `Loop` on BOTH hosts!
!(check-eq tr-handle-petta-nested-catch-skips-loop
   (collapse (SmallPeTTaErrors:eval ("Catch" ("Bind" ("Catch" ("Either" ("Val" ("One")) ("Loop"))) (binding:scope ("Raise" ("BadAdd")))))))
   (("ResDone" ("VCons" ("ErrVal" ("BadAdd")) ("VNil")))))

; Double error: PeTTa stops at first error, HE preserves BOTH errors without collapsing!
!(check-eq tr-handle-petta-double-error-first-only
   (collapse (SmallPeTTaErrors:eval ("Catch" ("Either" ("Raise" ("BadAdd")) ("Raise" ("Two"))))))
   (("ResDone" ("VCons" ("ErrVal" ("BadAdd")) ("VNil")))))

!(check-eq tr-handle-he-double-error-preserves-both
   (collapse (SmallHEErrors:eval ("Catch" ("Either" ("Raise" ("BadAdd")) ("Raise" ("Two"))))))
   (("ResDone" ("VCons" ("ErrVal" ("BadAdd")) ("VCons" ("ErrVal" ("Two")) ("VNil"))))))

; Bound value `(Val (Raise BadAdd))`: PeTTa holds `(Raise BadAdd)`, HE re-evaluates!
!(check-eq tr-handle-petta-bind-holds-raise
   (collapse (SmallPeTTaErrors:eval ("Bind" ("Val" ("Raise" ("BadAdd"))) (binding:scope (idx 0)))))
   (("ResDone" ("VCons" ("Raise" ("BadAdd")) ("VNil")))))

!(check-eq tr-handle-he-bind-reevals-raise
   (collapse (SmallHEErrors:eval ("Bind" ("Val" ("Raise" ("BadAdd"))) (binding:scope (idx 0)))))
   (("ResDone" ("VCons" ("ErrVal" ("BadAdd")) ("VNil")))))

; ---- 6. SmallPeTTaSpaces vs SmallHESpaces (threaded store + lazy Once + atomic commits!) ----

!(check-eq tr-space-write-stays-on-fail
   (res-store-vals-eq
     (collapse (SmallPeTTaSpaces:exec ("Store") ("Seq" ("Do" ("Make" ("Kept"))) ("Empty"))))
     (("Kept")) ("VNil")) True)

; Store write from a failing alternative threads into the next alternative (with & without Once)!
!(check-eq tr-space-write-fail-then-read
   (res-store-vals-eq
     (collapse (SmallPeTTaSpaces:exec ("Store") ("Either" ("Seq" ("Do" ("Make" ("Kept"))) ("Empty")) ("Do" ("Read" ("Kept"))))))
     (("Kept")) ("VCons" ("Unit") ("VNil"))) True)

!(check-eq tr-space-write-fail-then-once-read
   (res-store-vals-eq
     (collapse (SmallPeTTaSpaces:exec ("Store") ("Once" ("Either" ("Seq" ("Do" ("Make" ("Kept"))) ("Empty")) ("Do" ("Read" ("Kept")))))))
     (("Kept")) ("VCons" ("Unit") ("VNil"))) True)

!(check-eq tr-space-write-fail-then-return
   (res-store-vals-eq
     (collapse (SmallPeTTaSpaces:exec ("Store") ("Either" ("Seq" ("Do" ("Make" ("Kept"))) ("Empty")) ("Val" ("Red")))))
     (("Kept")) ("VCons" ("Red") ("VNil"))) True)

; True lazy prefix on BOTH PeTTa and HE: `Once` skips `Loop` AND skips later writes!
!(check-eq tr-space-once-skips-loop-petta
   (res-store-vals-eq
     (collapse (SmallPeTTaSpaces:exec ("Store") ("Once" ("Either" ("Val" ("Red")) ("Loop")))))
     () ("VCons" ("Red") ("VNil"))) True)

!(check-eq tr-space-once-skips-loop-he
   (res-store-vals-eq
     (collapse (SmallHESpaces:exec ("Store") ("Once" ("Either" ("Val" ("Red")) ("Loop")))))
     () ("VCons" ("Red") ("VNil"))) True)

!(check-eq tr-space-once-skips-later-write
   (res-store-vals-eq
     (collapse (SmallPeTTaSpaces:exec ("Store") ("Once" ("Either" ("Val" ("Red")) ("Do" ("Make" ("Never")))))))
     () ("VCons" ("Red") ("VNil"))) True)

!(check-eq tr-space-if-skips-unchosen-write
   (res-store-vals-eq
     (collapse (SmallPeTTaSpaces:exec ("Store") ("If" ("Val" ("True")) ("Val" ("Red")) ("Do" ("Make" ("Never"))))))
     () ("VCons" ("Red") ("VNil"))) True)

!(check-eq tr-space-commit-atomic-ok
   (res-store-vals-eq
     (collapse (SmallPeTTaSpaces:exec ("Store" ("FactA") ("FactB")) ("Do" ("Commit" ("FactA") ("FactB") ("Never") ("FactC")))))
     (("FactA") ("FactC")) ("VCons" ("Unit") ("VNil"))) True)

!(check-eq tr-space-commit-absent-blocks
   (res-store-vals-eq
     (collapse (SmallPeTTaSpaces:exec ("Store" ("FactA") ("FactB") ("Never")) ("Do" ("Commit" ("FactA") ("FactB") ("Never") ("FactC")))))
     (("FactA") ("FactB") ("Never")) ("VNil")) True)

!(check-eq tr-space-commit-take-two-all-or-nothing
   (res-store-vals-eq
     (collapse (SmallPeTTaSpaces:exec ("Store" ("FactA")) ("Do" ("CommitTakeTwo" ("FactA") ("Never") ("FactC")))))
     (("FactA")) ("VNil")) True)

; Single atomic commit on duplicate atoms: CommitTakeTwo fires ONCE, Match sees BOTH!
!(check-eq tr-space-commit-take-two-dup-fires-once
   (res-store-vals-eq
     (collapse (SmallPeTTaSpaces:exec ("Store" ("FactA") ("FactA")) ("Do" ("CommitTakeTwo" ("FactA") ("FactA") ("FactC")))))
     (("FactC")) ("VCons" ("Unit") ("VNil"))) True)

!(check-eq tr-space-match-preserves-dup-count
   (res-store-vals-eq
     (collapse (SmallPeTTaSpaces:exec ("Store" ("FactA") ("FactA")) ("Match" ("FactA"))))
     (("FactA") ("FactA")) ("VCons" ("Unit") ("VCons" ("Unit") ("VNil")))) True)

!(check-eq tr-space-if-nonbool-petta
   (res-store-vals-eq
     (collapse (SmallPeTTaSpaces:exec ("Store") ("If" ("Val" ("Red")) ("Do" ("Make" ("Never"))) ("Val" ("Blue")))))
     () ("VCons" ("Blue") ("VNil"))) True)

!(check-eq tr-space-if-nonbool-he
   (res-store-vals-eq
     (collapse (SmallHESpaces:exec ("Store") ("If" ("Val" ("Red")) ("Do" ("Make" ("Never"))) ("Val" ("Blue")))))
     () ("VCons" ("If" ("Red") ("Do" ("Make" ("Never"))) ("Val" ("Blue"))) ("VNil"))) True)

!(println! (TRANSLATED_SMALL_PETTA_AND_HE_PASSED))
