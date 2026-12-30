; Comprehensive Goal 3 verification across ALL 17 language-level op-code basis modules
; + 5 dialect variants (18th op-code `scoped-commit` has its non-language rationale):
;   1. Self-match + full pushout-language slice extraction inside SmallPeTTaValue and
;      SmallHEValue (proving all 16 value op-codes match up to names inside composed
;      languages, and PeTTa vs HE variants cleanly separate!).
;   2. Renamed positive variants (incl. alpha-renamed binders, swapped == and /= sides,
;      and reordered HashBag elements) vs adversarial negative rejections.
;   3. Equations vs native CeTTa op-codes bag equivalence + exchanged-inference flips.
!(import! &self "../../../langdef/basis/basis_match.metta")
!(import! &self system)

(= (check-eq $name $got $expected)
   (if (== $got $expected)
       (println! (PASS $name))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (is-match? $res)
   (case $res
     (((BasisMatchV1 $_s $_c $_j) True)
      ($_ False))))

(= (bag-eq $xs $ys) (== (sort-atom $xs) (sort-atom $ys)))

; ---- Part 1: All 17 op-codes + 5 variants, pushout slices, & adversarial checks ----

!(let* (($b-branch   (gslt:read-theory-in "langdef/basis/Branch.module" "Branch" LNil))
        ($b-branch2  (gslt:read-theory-in "langdef/basis/Branch.module" "BranchOnly" LNil))
        ($b-branchhe (gslt:read-theory-in "langdef/basis/Branch.module" "BranchHE" LNil))
        ($b-fail     (gslt:read-theory-in "langdef/basis/Failure.module" "Failure" LNil))
        ($b-choice   (gslt:read-theory-in "langdef/basis/OrderedChoice.module" "OrderedChoice" LNil))
        ($b-seq      (gslt:read-theory-in "langdef/basis/Sequence.module" "Sequence" LNil))
        ($b-seqhe    (gslt:read-theory-in "langdef/basis/Sequence.module" "SequenceHE" LNil))
        ($b-seqmany  (gslt:read-theory-in "langdef/basis/SequenceMany.module" "SequenceMany" LNil))
        ($b-seqmanyhe (gslt:read-theory-in "langdef/basis/SequenceMany.module" "SequenceManyHE" LNil))
        ($b-force    (gslt:read-theory-in "langdef/basis/Force.module" "Force" LNil))
        ($b-forcehe  (gslt:read-theory-in "langdef/basis/Force.module" "ForceHE" LNil))
        ($b-retscope (gslt:read-theory-in "langdef/basis/ReturnScope.module" "ReturnScope" LNil))
        ($b-prog1    (gslt:read-theory-in "langdef/basis/SequenceFirst.module" "SequenceFirst" LNil))
        ($b-progn    (gslt:read-theory-in "langdef/basis/SequenceLast.module" "SequenceLast" LNil))
        ($b-case     (gslt:read-theory-in "langdef/basis/MatchBranches.module" "MatchBranches" LNil))
        ($b-casehe   (gslt:read-theory-in "langdef/basis/MatchBranches.module" "MatchBranchesHE" LNil))
        ($b-invoke   (gslt:read-theory-in "langdef/basis/Invoke.module" "Invoke" LNil))
        ($b-invokehe (gslt:read-theory-in "langdef/basis/Invoke.module" "InvokeHE" LNil))
        ($b-invheld  (gslt:read-theory-in "langdef/basis/Invoke.module" "InvokeHeld" LNil))
        ($b-construct (gslt:read-theory-in "langdef/basis/Construct.module" "Construct" LNil))
        ($b-dispatch (gslt:read-theory-in "langdef/basis/Dispatch.module" "Dispatch" LNil))
        ($b-retval   (gslt:read-theory-in "langdef/basis/ReturnValue.module" "ReturnValue" LNil))
        ($b-collect  (gslt:read-theory-in "langdef/basis/Collect.module" "Collect" LNil))
        ($b-once     (gslt:read-theory-in "langdef/basis/FirstSuccess.module" "FirstSuccess" LNil))
        ($b-handle   (gslt:read-theory-in "langdef/basis/Handle.module" "Handle" LNil))
        ($b-handlehe (gslt:read-theory-in "langdef/basis/Handle.module" "HandleHE" LNil))

        ($petta-val  (gslt:read-theory-in "langdef/basis/SmallPeTTaExtended.module" "SmallPeTTaValue" LNil))
        ($he-val     (gslt:read-theory-in "langdef/basis/SmallPeTTaExtended.module" "SmallHEValue" LNil))
        ($petta-err  (gslt:read-theory-in "langdef/basis/SmallPeTTaExtended.module" "SmallPeTTaErrors" LNil))
        ($he-err     (gslt:read-theory-in "langdef/basis/SmallPeTTaExtended.module" "SmallHEErrors" LNil))

        ($empty-env  (Env LNil LNil LNil))

        ; 1A: All 16 value op-codes recognized directly from composed SmallPeTTaValue pushout!
        ($_01 (check-eq pushout-petta-branch
                (is-match? (basis:match-slice $b-branch "value" "If" $petta-val "value" "If")) True))
        ($_02 (check-eq pushout-petta-failure
                (is-match? (basis:match-slice $b-fail "value" "Empty" $petta-val "value" "Empty")) True))
        ($_03 (check-eq pushout-petta-ordered-choice
                (is-match? (basis:match-slice $b-choice "value" "Superpose" $petta-val "value" "Superpose")) True))
        ($_04 (check-eq pushout-petta-sequence
                (is-match? (basis:match-slice-closed $b-seq "value" "Bind" $petta-val "value" "Bind" (LCons "Quote" LNil) $empty-env)) True))
        ($_05 (check-eq pushout-petta-sequence-many
                (is-match? (basis:match-slice-closed $b-seqmany "value" "LetStar" $petta-val "value" "LetStar" (LCons "Quote" LNil) $empty-env)) True))
        ($_06 (check-eq pushout-petta-force
                (is-match? (basis:match-slice $b-force "value" "Eval" $petta-val "value" "Eval")) True))
        ($_07 (check-eq pushout-petta-return-scope
                (is-match? (basis:match-slice-closed $b-retscope "value" "Function" $petta-val "value" "Function" (LCons "Return" LNil) $empty-env)) True))
        ($_08 (check-eq pushout-petta-sequence-first
                (is-match? (basis:match-slice-closed $b-prog1 "value" "Prog1" $petta-val "value" "Prog1" LNil $empty-env)) True))
        ($_09 (check-eq pushout-petta-sequence-last
                (is-match? (basis:match-slice-closed $b-progn "value" "Progn" $petta-val "value" "Progn" LNil $empty-env)) True))
        ($_10 (check-eq pushout-petta-match-branches
                (is-match? (basis:match-slice-closed $b-case "value" "Case" $petta-val "value" "Case" (LCons "Quote" LNil) $empty-env)) True))
        ($_11 (check-eq pushout-petta-invoke
                (is-match? (basis:match-slice-closed $b-invoke "value" "Call" $petta-val "value" "Call" (LCons "Quote" LNil) $empty-env)) True))
        ($_12 (check-eq pushout-petta-construct
                (is-match? (basis:match-slice-closed $b-construct "value" "Data" $petta-val "value" "Data" LNil $empty-env)) True))
        ($_13 (check-eq pushout-petta-dispatch
                (is-match? (basis:match-slice-auto bag $b-dispatch "value" "ReduceApp" $petta-val "value" "ReduceApp")) True))
        ($_14 (check-eq pushout-petta-return-value
                (is-match? (basis:match-slice $b-retval "value" "Lit" $petta-val "value" "Lit")) True))
        ($_15 (check-eq pushout-petta-collect
                (is-match? (basis:match-slice $b-collect "value" "Collapse" $petta-val "value" "Collapse")) True))
        ($_16 (check-eq pushout-petta-first-success
                (is-match? (basis:match-slice $b-once "value" "Once" $petta-val "value" "Once")) True))

        ; 1B: Handle (PeTTa) vs HandleHE (HE) + BranchHE & ForceHE inside SmallHEValue!
        ($_17 (check-eq pushout-petta-handle
                (is-match? (basis:match-slice-auto bag $b-handle "eval" "Catch" $petta-err "eval" "Catch")) True))
        ($_17b (check-eq whole-handle-self
                (is-match? (basis:match-theories $b-handle "eval" "Catch" $b-handle "eval" "Catch")) True))
        ($_18 (check-eq pushout-he-handle
                (is-match? (basis:match-slice-auto bag $b-handlehe "eval" "Catch" $he-err "eval" "Catch")) True))
        ($_19 (check-eq reject-he-handle-as-petta
                (is-match? (basis:match-slice-auto bag $b-handle "eval" "Catch" $he-err "eval" "Catch")) False))
        ($_20 (check-eq pushout-he-branch
                (is-match? (basis:match-slice $b-branchhe "value" "If" $he-val "value" "If")) True))
        ($_21 (check-eq reject-he-branch-as-petta
                (is-match? (basis:match-slice $b-branch "value" "If" $he-val "value" "If")) False))
        ($_22 (check-eq pushout-he-force
                (is-match? (basis:match-slice $b-forcehe "value" "Eval" $he-val "value" "Eval")) True))
        ($_23 (check-eq reject-he-force-as-petta
                (is-match? (basis:match-slice $b-force "value" "Eval" $he-val "value" "Eval")) False))
        ($_23b (check-eq pushout-he-sequence
                 (is-match? (basis:match-slice $b-seqhe "value" "Bind" $he-val "value" "Bind")) True))
        ($_23c (check-eq reject-he-sequence-as-petta
                 (is-match? (basis:match-slice-closed $b-seq "value" "Bind" $he-val "value" "Bind" (LCons "Quote" LNil) $empty-env)) False))
        ($_23d (check-eq pushout-he-sequence-many
                 (is-match? (basis:match-slice-closed $b-seqmanyhe "value" "LetStar" $he-val "value" "LetStar" LNil $empty-env)) True))
        ($_23e (check-eq reject-he-sequence-many-as-petta
                 (is-match? (basis:match-slice-closed $b-seqmany "value" "LetStar" $he-val "value" "LetStar" (LCons "Quote" LNil) $empty-env)) False))
        ($_23f (check-eq pushout-he-match-branches
                 (is-match? (basis:match-slice-closed $b-casehe "value" "Case" $he-val "value" "Case" LNil $empty-env)) True))
        ($_23g (check-eq reject-he-match-branches-as-petta
                 (is-match? (basis:match-slice-closed $b-case "value" "Case" $he-val "value" "Case" (LCons "Quote" LNil) $empty-env)) False))
        ($_23h (check-eq pushout-he-invoke
                 (is-match? (basis:match-slice-closed $b-invokehe "value" "Call" $he-val "value" "Call" LNil $empty-env)) True))
        ($_23i (check-eq reject-he-invoke-as-petta
                 (is-match? (basis:match-slice-closed $b-invoke "value" "Call" $he-val "value" "Call" (LCons "Quote" LNil) $empty-env)) False))
        ($_24 (check-eq pushout-he-collect-shared
                (is-match? (basis:match-slice $b-collect "value" "Collapse" $he-val "value" "Collapse")) True))
        ($_25 (check-eq pushout-he-once-shared
                (is-match? (basis:match-slice $b-once "value" "Once" $he-val "value" "Once")) True))
        ($_26 (check-eq invoke-held-self
                (is-match? (basis:match-theories $b-invheld "value" "CallHeld" $b-invheld "value" "CallHeld")) True))
        ($_27 (check-eq reject-prog1-as-progn
                (is-match? (basis:match-slice-closed $b-prog1 "value" "Prog1" $petta-val "value" "Progn" LNil $empty-env)) False))

        ; 1C: Renamed positives & adversarial negatives from OpCodeVariants.module
        ($v-ret-ok   (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "RenamedReturnValue" LNil))
        ($v-ret-no   (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "BadReturnValue" LNil))
        ($v-con-ok   (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "RenamedConstruct" LNil))
        ($v-con-no   (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "BadConstructNoGuard" LNil))
        ($v-sm-ok    (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "RenamedSequenceMany" LNil))
        ($v-sm-no    (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "BadSequenceManyLazy" LNil))
        ($v-fr-ok    (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "RenamedForce" LNil))
        ($v-fr-no    (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "BadForceOnceOnly" LNil))
        ($v-rs-ok    (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "RenamedReturnScope" LNil))
        ($v-rs-no    (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "BadReturnScopeEvalsPayload" LNil))
        ($v-p1-no    (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "BadProg1SkipsRest" LNil))
        ($v-mb-ok    (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "RenamedMatchBranchesSym" LNil))
        ($v-mb-no    (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "BadMatchBranchesOverlap" LNil))
        ($v-col-ok   (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "RenamedCollect" LNil))
        ($v-col-no   (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "BadCollectUsesOnce" LNil))
        ($v-on-ok    (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "RenamedFirstSuccess" LNil))
        ($v-on-no    (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "BadFirstSuccessDropsOnce" LNil))
        ($v-tx-base  (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "BasisTxOnly" LNil))
        ($v-tx-ok    (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "SwappedBagCommit" LNil))
        ($v-tx-no    (gslt:read-theory-in "tests/langdef/basis/OpCodeVariants.module" "BadTxKeepsTaken" LNil))

        ($_28 (check-eq renamed-return-value (is-match? (basis:match-theories $b-retval "value" "Lit" $v-ret-ok "run" "QuoteVal")) True))
        ($_29 (check-eq reject-bad-return-value (is-match? (basis:match-theories $b-retval "value" "Lit" $v-ret-no "run" "QuoteVal")) False))
        ($_30 (check-eq renamed-construct (is-match? (basis:match-theories $b-construct "value" "Data" $v-con-ok "run" "Tuple")) True))
        ($_31 (check-eq reject-construct-no-guard (is-match? (basis:match-theories $b-construct "value" "Data" $v-con-no "run" "Tuple")) False))
        ($_32 (check-eq renamed-sequence-many (is-match? (basis:match-theories $b-seqmany "value" "LetStar" $v-sm-ok "run" "Chain")) True))
        ($_33 (check-eq reject-sequence-many-lazy (is-match? (basis:match-theories $b-seqmany "value" "LetStar" $v-sm-no "run" "Chain")) False))
        ($_34 (check-eq renamed-force (is-match? (basis:match-theories $b-force "value" "Eval" $v-fr-ok "ev" "Run")) True))
        ($_35 (check-eq reject-force-once-only (is-match? (basis:match-theories $b-force "value" "Eval" $v-fr-no "ev" "Run")) False))
        ($_36 (check-eq renamed-return-scope (is-match? (basis:match-theories $b-retscope "value" "Function" $v-rs-ok "ev" "Fn")) True))
        ($_37 (check-eq reject-return-scope-evals-payload (is-match? (basis:match-theories $b-retscope "value" "Function" $v-rs-no "ev" "Fn")) False))
        ($_38 (check-eq reject-prog1-skips-rest (is-match? (basis:match-theories $b-prog1 "value" "Prog1" $v-p1-no "value" "Prog1")) False))
        ($_39 (check-eq renamed-match-branches-sym (is-match? (basis:match-theories $b-case "value" "Case" $v-mb-ok "ev" "Switch")) True))
        ($_40 (check-eq reject-match-branches-overlap (is-match? (basis:match-theories $b-case "value" "Case" $v-mb-no "ev" "Switch")) False))
        ($_41 (check-eq renamed-collect (is-match? (basis:match-theories $b-collect "value" "Collapse" $v-col-ok "run" "Gather")) True))
        ($_42 (check-eq reject-collect-uses-once (is-match? (basis:match-theories $b-collect "value" "Collapse" $v-col-no "run" "Gather")) False))
        ($_43 (check-eq renamed-first-success (is-match? (basis:match-theories $b-once "value" "Once" $v-on-ok "run" "First")) True))
        ($_44 (check-eq reject-first-success-drops-once (is-match? (basis:match-theories $b-once "value" "Once" $v-on-no "run" "First")) False))
        ($_45 (check-eq bag-order-swapped-commit (is-match? (basis:match-theories $v-tx-base "commit" "Commit" $v-tx-ok "stepTx" "Tx")) True))
        ($_46 (check-eq reject-tx-keeps-taken (is-match? (basis:match-theories $v-tx-base "commit" "Commit" $v-tx-no "stepTx" "Tx")) False)))
   ok)

; ---- Part 2: Equations vs Native PeTTa Op-Codes Bag Parity ------------------

; Equations directly realizing the basis modules (1 inference -> 1 equation):
(= (m:val (Lit $x)) $x)
(= (m:val (Empty)) (empty))
(= (m:val (Quote $a)) $a)
(= (m:val (Return $v)) (Return $v))
(= (m:val (Superpose Nil)) (empty))
(= (m:val (Superpose (Cons $x $xs))) (m:val $x))
(= (m:val (Superpose (Cons $x $xs))) (m:val (Superpose $xs)))
; Sequence (let / chain) and SequenceMany (let*):
(= (m:val (Bind $e $k)) (let $u (m:val $e) (m:val (m:subst $k $u))))
(= (m:subst (Lam $v $body) $u) (m:subst-term $v $u $body))
(= (m:subst-term $v $u $t)
   (case $t
     (((Var $w) (if (== $w $v) (Lit $u) (Var $w)))
      ((Add1 $a) (Add1 (m:subst-term $v $u $a)))
      ((Pair2 $a $b) (Pair2 (m:subst-term $v $u $a) (m:subst-term $v $u $b)))
      ((Return $a) (Return (m:subst-term $v $u $a)))
      ((BindDone $b) (BindDone (m:subst-term $v $u $b)))
      ((BindNext $e (Lam $w $rest))
        (BindNext (m:subst-term $v $u $e)
          (if (== $w $v) (Lam $w $rest) (Lam $w (m:subst-term $v $u $rest)))))
      ($other $other))))
(= (m:eval-bindings (BindDone $b)) (m:val $b))
(= (m:eval-bindings (BindNext $e $k)) (let $u (m:val $e) (m:eval-bindings (m:subst $k $u))))
(= (m:val (LetStar $bs)) (m:eval-bindings $bs))
; Force (eval)
(= (m:val (Eval $a)) (let $t (m:val $a) (m:val $t)))
; ReturnScope (function / return)
(= (m:val (Function $body))
   (let $u (m:val $body)
     (case $u
       (((Return $v) $v)
        ($other (NoReturn $body $other))))))
; SequenceFirst (prog1) and SequenceLast (progn)
(= (m:discard Nil) ok)
(= (m:discard (Cons $x $xs)) (let $_ (m:val $x) (m:discard $xs)))
(= (m:val (Prog1 (Cons $first $rest))) (let $v (m:val $first) (let $_ (m:discard $rest) $v)))
(= (m:progn-items (Cons $a Nil)) (m:val $a))
(= (m:progn-items (Cons $a (Cons $b $rest))) (let $_ (m:val $a) (m:progn-items (Cons $b $rest))))
(= (m:val (Progn $xs)) (m:progn-items $xs))
; MatchBranches (case): first-matching arm commits; Empty arm via `not value`
(= (m:select-arm $u NoArms) (empty))
(= (m:select-arm $u (MatchArm $pat $body $rest))
   (if (== $u $pat) (m:val $body) (m:select-arm $u $rest)))
(= (m:select-arm $u (BindArm $k $rest)) (m:val (m:subst $k $u)))
(= (m:select-arm $u (EmptyArm $body $rest)) (m:select-arm $u $rest))
(= (m:select-empty NoArms) (empty))
(= (m:select-empty (EmptyArm $body $rest)) (m:val $body))
(= (m:select-empty (MatchArm $pat $body $rest)) (m:select-empty $rest))
(= (m:select-empty (BindArm $k $rest)) (m:select-empty $rest))
(= (m:val (Case $scrut $arms))
   (let $bag (collapse (m:val $scrut))
     (if (== $bag ())
         (m:select-empty $arms)
         (let $u (superpose $bag) (m:select-arm $u $arms)))))
; Construct (non-callable data head) vs Invoke (strict callable head) vs Dispatch (reduce)
(= (m:eval-args Nil) Nil)
(= (m:eval-args (Cons $x $xs)) (Cons (m:val $x) (m:eval-args $xs)))
(= (m:val (Data $h $args)) (Data $h (m:eval-args $args)))
(= (m:call add1 (Cons $n Nil)) (+ $n 1))
(= (m:val (Call $f $args)) (m:call $f (m:eval-args $args)))
(= (m:val (Add1 $a)) (+ (m:val $a) 1))
(= (m:val (Pair2 $a $b)) (Pair2 (m:val $a) (m:val $b)))
(= (m:val (ReduceApp $f $args)) (m:call $f (m:eval-args $args)))
(= (m:val (ReduceHeld $a)) (let (App $f $raw) (m:val $a) (m:call $f $raw)))
; Collect (collapse) and FirstSuccess (once)
(= (m:val (Collapse $a)) (sort-atom (collapse (m:val $a))))
(= (m:val (Once $a)) (once (m:val $a)))

; Bag-parity assertions against CeTTa native PeTTa op-codes:
!(check-eq op-return-value (collapse (m:val (Lit 42))) (collapse 42))
!(check-eq op-sequence
   (bag-eq (collapse (m:val (Bind (Superpose (Cons (Lit 1) (Cons (Lit 2) Nil))) (Lam x (Add1 (Var x))))))
           (collapse (let $x (superpose (1 2)) (+ $x 1)))) True)
!(check-eq op-sequence-many
   (bag-eq (collapse (m:val (LetStar (BindNext (Lit 10) (Lam x (BindNext (Add1 (Var x)) (Lam y (BindDone (Pair2 (Var x) (Var y))))))))))
           (collapse (let* (($x 10) ($y (+ $x 1))) (Pair2 $x $y)))) True)
!(check-eq op-force
   (collapse (m:val (Eval (Quote (Add1 (Lit 4))))))
   (collapse (let $q (quote (+ 4 1)) (eval $q))))
!(check-eq op-return-scope-ok
   (collapse (m:val (Function (Bind (Lit 7) (Lam x (Return (Add1 (Var x))))))))
   (collapse (function (let $x 7 (return (Add1 (Lit $x)))))))
!(check-eq op-return-scope-multi
   (bag-eq (collapse (m:val (Function (Superpose (Cons (Return (Lit 1)) (Cons (Return (Lit 2)) Nil))))))
           (collapse (function (superpose ((Lit 1) (Lit 2))) ))) False) ; sanity: non-return errors
!(check-eq op-return-scope-superpose
   (bag-eq (collapse (m:val (Function (Superpose (Cons (Return 1) (Cons (Return 2) Nil))))))
           (collapse (function (superpose ((return 1) (return 2)))))) True)
!(check-eq op-prog1-bag-product
   (bag-eq (collapse (m:val (Prog1 (Cons (Superpose (Cons (Lit a) (Cons (Lit b) Nil))) (Cons (Superpose (Cons (Lit 1) (Cons (Lit 2) Nil))) Nil)))))
           (collapse (prog1 (superpose (a b)) (superpose (1 2))))) True)
!(check-eq op-prog1-fail-later
   (collapse (m:val (Prog1 (Cons (Lit 10) (Cons (Empty) Nil)))))
   (collapse (prog1 10 (empty))))
!(check-eq op-prog1-empty
   (collapse (m:val (Prog1 Nil)))
   (collapse (prog1)))
!(check-eq op-progn-bag-product
   (bag-eq (collapse (m:val (Progn (Cons (Superpose (Cons (Lit 1) (Cons (Lit 2) Nil))) (Cons (Superpose (Cons (Lit a) (Cons (Lit b) Nil))) Nil)))))
           (collapse (progn (superpose (1 2)) (superpose (a b))))) True)
!(check-eq op-progn-fail-first
   (collapse (m:val (Progn (Cons (Empty) (Cons (Lit 10) Nil)))))
   (collapse (progn (empty) 10)))
!(check-eq op-progn-empty
   (collapse (m:val (Progn Nil)))
   (collapse (progn)))
!(check-eq op-case-first-match-no-fallthrough
   (collapse (m:val (Case (Lit 1) (MatchArm 1 (Empty) (BindArm (Lam x (Lit fallthrough)) NoArms)))))
   (collapse (case 1 ((1 (empty)) ($x fallthrough)))))
!(check-eq op-case-multi-arm
   (bag-eq (collapse (m:val (Case (Lit 1) (MatchArm 1 (Superpose (Cons (Lit a) (Cons (Lit b) Nil))) (MatchArm 1 (Lit c) NoArms)))))
           (collapse (case 1 ((1 (superpose (a b))) (1 c))))) True)
!(check-eq op-case-empty-arm
   (collapse (m:val (Case (Empty) (MatchArm 1 (Lit one) (EmptyArm (Lit fallback) NoArms)))))
   (collapse (case (empty) ((1 one) (Empty fallback)))))
!(check-eq op-case-empty-no-arm
   (collapse (m:val (Case (Empty) (MatchArm 1 (Lit one) NoArms))))
   (collapse (case (empty) ((1 one)))))
!(check-eq op-construct
   (bag-eq (collapse (m:val (Data box (Cons (Superpose (Cons (Lit 1) (Cons (Lit 2) Nil))) Nil))))
           (collapse (Data box (Cons (superpose (1 2)) Nil)))) True)
!(check-eq op-invoke
   (bag-eq (collapse (m:val (Call add1 (Cons (Superpose (Cons (Lit 5) (Cons (Lit 9) Nil))) Nil))))
           (collapse (+ (superpose (5 9)) 1))) True)
!(check-eq op-dispatch-written
   (collapse (m:val (ReduceApp add1 (Cons (Add1 (Lit 2)) Nil))))
   (collapse (reduce (+ (+ 2 1) 1))))
!(check-eq op-dispatch-held
   (collapse (m:val (ReduceHeld (Quote (App add1 (Cons 5 Nil))))))
   (collapse (let $q (quote (+ 5 1)) (reduce $q))))
!(check-eq op-collect-multiset
   (collapse (m:val (Collapse (Superpose (Cons (Lit b) (Cons (Lit a) (Cons (Lit a) Nil)))))))
   (collapse (sort-atom (collapse (superpose (b a a))))))
!(check-eq op-once
   (collapse (m:val (Once (Superpose (Cons (Lit first) (Cons (Lit second) Nil))))))
   (collapse (once (superpose (first second)))))

; Exchanged-inference demonstration (swapping SequenceFirst <-> SequenceLast flips answers!)
(= (m:val-exchanged-prog1 (Prog1 $xs)) (m:progn-items $xs))
!(check-eq exchanged-prog1-flips-answer
   (not (== (collapse (m:val (Prog1 (Cons (Lit first) (Cons (Lit last) Nil)))))
            (collapse (m:val-exchanged-prog1 (Prog1 (Cons (Lit first) (Cons (Lit last) Nil))))))) True)

!(println! (GOAL_3_ALL_18_OPCODES_PASSED))
