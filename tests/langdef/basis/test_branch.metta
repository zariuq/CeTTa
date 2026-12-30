; Pure-MeTTa Piece 1 verification for Goal 3:
;  1. Definition-up-to-names matching (including exact judgment input/output modes,
;     sort/constructor/variable bijections, native binders, and wildcard rejection)
;     on Branch, BranchOnly, BranchHE, Failure, OrderedChoice, Sequence, Invoke.
;  2. Live PeTTa bag equivalence between Branch equations and native PeTTa `if`
;     op-code (3-arg and 2-arg), including non-True `(Red)`, `(Empty)`,
;     nondeterministic conditions, and unchosen-branch non-evaluation (`(Loop)`).
;  3. Exchanged `IfThen`/`IfElse`: rejected by op-code matcher and flips every answer.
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

; ---- Part 1: Structural definition matching up to names ---------------------

!(let* (($b-branch (gslt:read-theory-in "langdef/basis/Branch.module" "Branch" LNil))
        ($b-only   (gslt:read-theory-in "langdef/basis/Branch.module" "BranchOnly" LNil))
        ($b-he     (gslt:read-theory-in "langdef/basis/Branch.module" "BranchHE" LNil))
        ($b-fail   (gslt:read-theory-in "langdef/basis/Failure.module" "Failure" LNil))
        ($b-choice (gslt:read-theory-in "langdef/basis/OrderedChoice.module" "OrderedChoice" LNil))
        ($b-seq    (gslt:read-theory-in "langdef/basis/Sequence.module" "Sequence" LNil))
        ($b-seq-he (gslt:read-theory-in "langdef/basis/Sequence.module" "SequenceHE" LNil))
        ($b-inv    (gslt:read-theory-in "langdef/basis/Invoke.module" "Invoke" LNil))
        ($v-ren    (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "RenamedInLang" LNil))
        ($v-swap   (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "ExchangedArms" LNil))
        ($v-bool   (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "BoolOnlyElse" LNil))
        ($v-mode   (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "WrongMode" LNil))
        ($v-wild   (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "OverlappingWildcard" LNil))
        ($v-col    (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "CollapsedArmsVar" LNil))
        ($v-flip   (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "FlippedTruth" LNil))
        ($v-seq-ok (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "RenamedSequence" LNil))
        ($v-seq-he (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "RenamedSequenceHE" LNil))
        ($v-seq-no (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "LazySequence" LNil))
        ($v-ch-ok  (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "RenamedChoice" LNil))
        ($v-ch-no  (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "FirstOnlyChoice" LNil))
        ($v-fl-ok  (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "RenamedFailure" LNil))
        ($v-fl-no  (gslt:read-theory-in "tests/langdef/basis/BranchVariants.module" "NonEmptyFailure" LNil))
        ($pin-true (Env LNil (LCons (Pair "True" "True") LNil) LNil))

        ; Branch positive matches
        ($_01 (check-eq branch-self
                (is-match? (basis:match-theories $b-branch "value" "If" $b-branch "value" "If")) True))
        ($_02 (check-eq branch-renamed-slice-reordered
                (is-match? (basis:match-slice $b-branch "value" "If" $v-ren "eval" "Cond")) True))
        ($_03 (check-eq branch-only-self
                (is-match? (basis:match-theories $b-only "value" "IfOnly" $b-only "value" "IfOnly")) True))
        ($_04 (check-eq branch-he-self
                (is-match? (basis:match-theories $b-he "value" "If" $b-he "value" "If")) True))

        ; Branch adversarial rejections
        ($_05 (check-eq reject-exchanged-arms
                (is-match? (basis:match-slice $b-branch "value" "If" $v-swap "value" "If")) False))
        ($_06 (check-eq reject-bool-only-else-for-petta-branch
                (is-match? (basis:match-slice $b-branch "value" "If" $v-bool "value" "If")) False))
        ($_07 (check-eq reject-wrong-judgment-mode
                (is-match? (basis:match-slice $b-branch "value" "If" $v-mode "value" "If")) False))
        ($_08 (check-eq reject-overlapping-wildcard
                (is-match? (basis:match-slice $b-branch "value" "If" $v-wild "value" "If")) False))
        ($_09 (check-eq reject-collapsed-arms-var
                (is-match? (basis:match-slice $b-branch "value" "If" $v-col "value" "If")) False))
        ($_10 (check-eq reject-branch-only-vs-branch
                (is-match? (basis:match-slice $b-branch "value" "If" $b-only "value" "IfOnly")) False))
        ($_11 (check-eq reject-branch-he-vs-petta-branch
                (is-match? (basis:match-slice $b-branch "value" "If" $b-he "value" "If")) False))
        ($_12 (check-eq reject-flipped-truth-when-true-pinned
                (is-match? (basis:match-slice-pinned $b-branch "value" "If" $v-flip "value" "If" $pin-true)) False))

        ; Sequence (PeTTa held-value `(Quote u)` vs HE raw `u`), OrderedChoice, Failure, Invoke
        ($_13 (check-eq sequence-renamed-binder-match
                (is-match? (basis:match-theories $b-seq "value" "Bind" $v-seq-ok "run" "Let")) True))
        ($_13b (check-eq sequence-he-renamed-match
                 (is-match? (basis:match-slice $b-seq-he "value" "Bind" $v-seq-he "run" "Let")) True))
        ($_13c (check-eq sequence-reject-he-as-petta
                 (is-match? (basis:match-theories $b-seq "value" "Bind" $v-seq-he "run" "Let")) False))
        ($_14 (check-eq sequence-reject-lazy
                (is-match? (basis:match-theories $b-seq "value" "Bind" $v-seq-no "run" "Let")) False))
        ($_15 (check-eq choice-renamed-reordered-match
                (is-match? (basis:match-slice $b-choice "value" "Superpose" $v-ch-ok "eval" "Pick")) True))
        ($_16 (check-eq choice-reject-first-only
                (is-match? (basis:match-slice $b-choice "value" "Superpose" $v-ch-no "eval" "Pick")) False))
        ($_17 (check-eq failure-renamed-match
                (is-match? (basis:match-slice $b-fail "value" "Empty" $v-fl-ok "eval" "Zero")) True))
        ($_18 (check-eq failure-reject-nonempty
                (is-match? (basis:match-slice $b-fail "value" "Empty" $v-fl-no "eval" "Zero")) False))
        ($_19 (check-eq invoke-self
                (is-match? (basis:match-theories $b-inv "value" "Call" $b-inv "value" "Call")) True)))
   ok)

; ---- Part 2: Equations vs Native PeTTa `if` Op-Code Bag Equivalence ---------

; Equations from Branch.module (`Branch` + `BranchOnly` + `Failure` + `OrderedChoice`),
; sharing the single condition evaluation `(eq:val $c)`:
(= (eq:val (True)) True)
(= (eq:val (False)) False)
(= (eq:val (Red)) Red)
(= (eq:val (Blue)) Blue)
(= (eq:val (Empty)) (empty))
(= (eq:val (Loop)) (eq:val (Loop)))
(= (eq:val (Superpose (Nil))) (empty))
(= (eq:val (Superpose (Cons $a $as))) (eq:val $a))
(= (eq:val (Superpose (Cons $a $as))) (eq:val (Superpose $as)))
(= (eq:val (If $c $a $b))
   (let $u (eq:val $c)
     (superpose ((let True $u (eq:val $a))
                 (if (not (== $u True)) (eq:val $b) (empty))))))
(= (eq:val (IfOnly $c $a))
   (let True (eq:val $c) (eq:val $a)))

; Op-code execution using PeTTa's native `if` (3-arg and 2-arg):
(= (op:val (True)) True)
(= (op:val (False)) False)
(= (op:val (Red)) Red)
(= (op:val (Blue)) Blue)
(= (op:val (Empty)) (empty))
(= (op:val (Loop)) (op:val (Loop)))
(= (op:val (Superpose (Nil))) (empty))
(= (op:val (Superpose (Cons $a $as))) (op:val $a))
(= (op:val (Superpose (Cons $a $as))) (op:val (Superpose $as)))
(= (op:val (If $c $a $b)) (if (op:val $c) (op:val $a) (op:val $b)))
(= (op:val (IfOnly $c $a)) (if (op:val $c) (op:val $a)))

; Exchanged Branch (`ExchangedArms`: True picks b, non-True picks a — rejected by op-code!)
(= (sw:val (True)) True)
(= (sw:val (False)) False)
(= (sw:val (Red)) Red)
(= (sw:val (Blue)) Blue)
(= (sw:val (Empty)) (empty))
(= (sw:val (Loop)) (sw:val (Loop)))
(= (sw:val (Superpose (Nil))) (empty))
(= (sw:val (Superpose (Cons $a $as))) (sw:val $a))
(= (sw:val (Superpose (Cons $a $as))) (sw:val (Superpose $as)))
(= (sw:val (If $c $a $b))
   (let $u (sw:val $c)
     (superpose ((let True $u (sw:val $b))
                 (if (not (== $u True)) (sw:val $a) (empty))))))

(= (check-bag $label $term $expected)
   (let* (($b-eq (collapse (eq:val $term)))
          ($b-op (collapse (op:val $term))))
     (if (and (bag-eq $b-eq $expected) (bag-eq $b-op $expected))
         (println! (PASS $label $b-eq))
         (let $_ (println! (FAIL $label eq $b-eq op $b-op expected $expected))
           (system:exit 1)))))

!(check-bag if-true          (If (True) (Red) (Blue)) (Red))
!(check-bag if-false         (If (False) (Red) (Blue)) (Blue))
!(check-bag if-nonbool-red   (If (Red) (Red) (Blue)) (Blue))
!(check-bag if-empty-cond    (If (Empty) (Red) (Blue)) ())
!(check-bag if-multi-cond    (If (Superpose (Cons (True) (Cons (False) (Nil)))) (Red) (Blue)) (Blue Red))
!(check-bag if-dup-cond      (If (Superpose (Cons (True) (Cons (True) (Nil)))) (Red) (Blue)) (Red Red))
!(check-bag if-true-skips-loop  (If (True) (Red) (Loop)) (Red))
!(check-bag if-false-skips-loop (If (False) (Loop) (Blue)) (Blue))
!(check-bag if2-true         (IfOnly (True) (Red)) (Red))
!(check-bag if2-false        (IfOnly (False) (Red)) ())
!(check-bag if2-nonbool      (IfOnly (Red) (Red)) ())
!(check-bag if2-false-skips-loop (IfOnly (False) (Loop)) ())

; Exchanged Branch flips every answer AND skips the newly unchosen arm!
!(check-eq swapped-true       (collapse (sw:val (If (True) (Red) (Blue)))) (Blue))
!(check-eq swapped-false      (collapse (sw:val (If (False) (Red) (Blue)))) (Red))
!(check-eq swapped-nonbool    (collapse (sw:val (If (Red) (Red) (Blue)))) (Red))
!(check-eq swapped-skips-loop (collapse (sw:val (If (True) (Loop) (Blue)))) (Blue))

!(println! (PIECE_1_BRANCH_AND_PRIORITY_BASIS_PASSED))
