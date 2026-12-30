; Verification of `Lambda.module` (`|->` 0-ary/multi-arity/partial
; capture-avoiding closures, `foldall` with `(agg elem acc)` order, `forall`
; including empty/nondet predicates, `hyperpose` evaluating dynamic expression
; lists, and native HO binder forms of `map-atom`, `filter-atom`, `foldl-atom`),
; plus exchanged-inference & `basis:same-theory` separation.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/LambdaPrograms.module" "LambdaLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/LambdaPrograms.module" "ExchangedForall" LNil))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (println! (PASS $name))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (is-diff? $res)
   (case $res
     (((Difference $_r $_d) True)
      ($_ False))))

(= (z-of $n)
   (if (== $n 0) ("zZero")
       (if (> $n 0) ("zPos" (d-of $n)) ("zNeg" (d-of (- 0 $n))))))
(= (d-of $n)
   (if (== $n 0) ("Zero")
       (let $r (% $n 2) (if (== $r 0) ("Even" (d-of (/ $n 2))) ("Odd" (d-of (/ (- $n 1) 2)))))))
(= (n-term $n) ("Lit" ("Int" (z-of $n))))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (op1 $o $a) (expr (("Lit" ($o)) $a)))
(= (op2 $o $a $b) (expr (("Lit" ($o)) $a $b)))
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (run $t) (collapse (LambdaLang:value $t)))

!(bind! &leff-drop (new-state 0))
!(bind! &leff-late (new-state 0))
!(bind! &lam-id (new-state 0))
(= (fresh-lam-name!)
   (let* (($k (+ (get-state &lam-id) 1))
          ($_ (change-state! &lam-id $k)))
     (lam-id $k)))
(= (leff-cell drop) &leff-drop)
(= (leff-cell late) &leff-late)
(= (leff-reset!)
   (let* (($_1 (change-state! &leff-drop 0))
          ($_2 (change-state! &leff-late 0)))
     True))
(= (leff-mark! $tag $x)
   (let $cell (leff-cell $tag)
     (change-state! $cell (+ (get-state $cell) 1))))
(= (leff-count $tag) (get-state (leff-cell $tag)))

!(let $suf (if (== (gslt:dialect) he) "-normal-raw" "-normal")
   (gslt:define &self
     (Beside 7
       (LCons (gslt:formatted "(= (LambdaLang:made{} (\"Nil\")) (fresh-lam-name!))" ($suf))
       (LCons (gslt:formatted "(= (LambdaLang:arity{} (\"Lit\" (\"Symbol\" \"eff-drop\"))) (\"Operand\" (\"NoMore\")))" ($suf))
       (LCons (gslt:formatted "(= (LambdaLang:arity{} (\"Lit\" (\"Symbol\" \"eff-tail\"))) (\"Operand\" (\"NoMore\")))" ($suf))
       (LCons (gslt:formatted "(= (LambdaLang:arity{} (\"Lit\" (\"Symbol\" \"skip-two\"))) (\"Operand\" (\"Operand\" (\"NoMore\"))))" ($suf))
       (LCons (gslt:formatted "(= (LambdaLang:call{} (\"Lit\" (\"Symbol\" \"eff-drop\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) (let $_ (leff-mark! drop $x) (if True (\"False\") (\"True\"))))" ($suf))
       (LCons (gslt:formatted "(= (LambdaLang:call{} (\"Lit\" (\"Symbol\" \"eff-tail\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) (superpose ((\"True\") (let $_ (leff-mark! late $x) (if True (\"False\") (\"True\"))))))" ($suf))
       (LCons (gslt:formatted "(= (LambdaLang:call{} (\"Lit\" (\"Symbol\" \"skip-two\")) (\"Cons\" (\"Quote\" $e) (\"Cons\" (\"Quote\" $a) (\"Nil\")))) (if (binding:same $e (\"Lit\" (\"Int\" (\"zPos\" (\"Even\" (\"Odd\" (\"Zero\"))))))) (empty) (LambdaLang:value (\"Expr\" (\"Cons\" (\"Lit\" (\"Plus\")) (\"Cons\" (\"Quote\" $a) (\"Cons\" (\"Quote\" $e) (\"Nil\"))))))))" ($suf))
              LNil))))))))))

; ---- Part 1: 0-ary, multi-arity, partial, capture-avoiding `|->` closures ---
!(let* (($a0 ("NoMore"))
        ($a1 ("Operand" ("NoMore")))
        ($a2 ("Operand" ("Operand" ("NoMore"))))
        ; (|-> () 42)
        ($thunk ("Lambda" $a0 ("LamNow" (n-term 42))))
        ; (|-> ($x) (+ $x 1))
        ($inc ("Lambda" $a1 ("LamBind" (binding:scope ("LamNow" (op2 "Plus" (idx 0) (n-term 1)))))))
        ; (|-> ($x $y) (- $x $y))
        ($sub ("Lambda" $a2 ("LamBind" (binding:scope ("LamBind" (binding:scope ("LamNow" (op2 "Minus" (idx 1) (idx 0)))))))))
        ; Capture avoidance: (let $x 10 ((|-> ($y) (let $f (|-> ($x) (- $x $y)) ($f 1))) $x)) -> -9
        ($cap ("Bind" (n-term 10)
                (binding:scope
                  (expr (("Lambda" $a1
                           ("LamBind"
                             (binding:scope
                               ("LamNow"
                                 ("Bind" ("Lambda" $a1
                                           ("LamBind"
                                             (binding:scope
                                               ("LamNow" (op2 "Minus" (idx 0) (idx 1))))))
                                   (binding:scope (expr ((idx 0) (n-term 1)))))))))
                         (idx 0))))))
        ; Generative identity: same closure == itself is True; two separate |-> evaluations are False!
        ($same-clos ("Bind" $inc (binding:scope (op2 "Equal" (idx 0) (idx 0)))))
        ($diff-clos (op2 "Equal" $inc $inc))
        ($_01 (check-eq lam-0arg    (run (expr ($thunk))) ((n-term 42))))
        ($_02 (check-eq lam-1arg    (run (expr ($inc (n-term 5)))) ((n-term 6))))
        ($_03 (check-eq lam-2arg    (run (expr ($sub (n-term 10) (n-term 3)))) ((n-term 7))))
        ($_04 (check-eq lam-partial (run (expr ((expr ($sub (n-term 10))) (n-term 3)))) ((n-term 7))))
        ($_05 (check-eq lam-capture (run $cap) ((n-term -9))))
        ($_06 (check-eq lam-eq-self (run $same-clos) (("True"))))
        ($_07 (check-eq lam-eq-diff (run $diff-clos) (("False")))))
   (println! (PART_1_LAMBDA_OK)))

; ---- Part 2: `foldall`, `forall`, `hyperpose` -------------------------------
!(let* (($a2 ("Operand" ("Operand" ("NoMore"))))
        ($add ("Lambda" $a2 ("LamBind" (binding:scope ("LamBind" (binding:scope ("LamNow" (op2 "Plus" (idx 1) (idx 0)))))))))
        ($gt0 (op1 "Less" (n-term 0)))
        ($gt1 (op1 "Less" (n-term 1)))
        ($gt10 (op1 "Less" (n-term 10)))
        ($gen12 ("Superpose" (tlist ((n-term 1) (n-term 2)))))
        ($gen23 ("Superpose" (tlist ((n-term 2) (n-term 3)))))
        ($pred-both ("Superpose" (tlist ($gt0 $gt10))))
        ($q-exprs ("Data" (expr ((op2 "Plus" (n-term 1) (n-term 1))
                                 (op2 "Plus" (n-term 2) (n-term 2))))))
        ($_01 (check-eq foldall-empty       (run ("Foldall" ("Lit" ("Plus")) ("Empty") (n-term 99))) ((n-term 99))))
        ($_02 (check-eq foldall-empty-agg   (run ("Foldall" ("Empty") ("Empty") (n-term 99))) ()))
        ($_03 (check-eq foldall-empty-init  (run ("Foldall" ("Lit" ("Plus")) ("Empty") ("Empty"))) ()))
        ($_04 (check-eq foldall-plus        (run ("Foldall" ("Lit" ("Plus")) $gen23 (n-term 0))) ((n-term 5))))
        ($_05 (check-eq foldall-lambda      (run ("Foldall" $add $gen23 (n-term 0))) ((n-term 5))))
        ; Non-commutative argument order: `(foldall - (superpose (1)) 10)` -> `(- 1 10) = -9`!
        ($_06 (check-eq foldall-sub-order   (run ("Foldall" ("Lit" ("Minus")) (n-term 1) (n-term 10))) ((n-term -9))))
        ; Failing step skips element and preserves accumulator (matching PeTTa `foldall/4`):
        ($_06b (check-eq foldall-skip-fail
                 (run ("Foldall" (sym "skip-two") ("Superpose" (tlist ((n-term 1) (n-term 2) (n-term 3)))) (n-term 0)))
                 ((n-term 4))))
        ($_07 (check-eq forall-empty        (run ("Forall" ("Empty") $gt0)) (("True"))))
        ($_08 (check-eq forall-empty-pred   (run ("Forall" ("Empty") ("Empty"))) ()))
        ($_09 (check-eq forall-12-emptypred (run ("Forall" $gen12 ("Empty"))) ()))
        ($_10 (check-eq forall-all-ok       (run ("Forall" $gen12 $gt0)) (("True"))))
        ($_11 (check-eq forall-one-bad      (run ("Forall" $gen12 $gt1)) (("False"))))
        ($_12 (check-eq forall-nondet-pred
                (sort-atom (run ("Forall" $gen12 $pred-both)))
                (sort-atom (("True") ("False")))))
        ($_13 (check-eq hyperpose-lit
                (sort-atom (run ("Hyperpose" (tlist ((op2 "Plus" (n-term 1) (n-term 1))
                                                     (op2 "Plus" (n-term 2) (n-term 2)))))))
                (sort-atom ((n-term 2) (n-term 4)))))
        ; Dynamic expression list evaluates each element expression (unlike `superpose`)!
        ($_14 (check-eq hyperpose-val-evals
                (sort-atom (run ("HyperposeList" $q-exprs)))
                (sort-atom ((n-term 2) (n-term 4)))))
        ; Effect parity for `forall`: short-circuits at first True per element
        ; AND at first counterexample across `gen`!
        ($_e0 (leff-reset!))
        ($ft  (run ("Forall" $gen12 (sym "eff-tail"))))
        ($ct  (leff-count late))
        ($_e1 (check-eq eff-forall-tail-ans   $ft (("True"))))
        ; PeTTa's `once` is lazy (0 late / 1 drop); HE's `--profile extended`
        ; `once` evaluates all branches of the single call eagerly (2 / 2, never 4).
        ($_e2 (check-eq eff-forall-tail-count $ct (if (== (gslt:dialect) he) 2 0)))
        ($_e3 (leff-reset!))
        ($fd  (run ("Forall" $gen12 (sym "eff-drop"))))
        ($cd  (leff-count drop))
        ($_e4 (check-eq eff-forall-drop-ans   $fd (("False"))))
        ($_e5 (check-eq eff-forall-drop-count $cd (if (== (gslt:dialect) he) 2 1))))
   (println! (PART_2_QUANTIFIERS_AND_HYPERPOSE_OK)))

; ---- Part 3: Native HO binder forms of `map-atom`, `filter-atom`, `foldl-atom` ----
!(let* (($l123   (expr ((n-term 1) (n-term 2) (n-term 3))))
        ($l1234  (expr ((n-term 1) (n-term 2) (n-term 3) (n-term 4))))
        ($l12345 (expr ((n-term 1) (n-term 2) (n-term 3) (n-term 4) (n-term 5))))
        ($pairs  (expr ((expr ((n-term 1) (n-term 2)))
                        (expr ((n-term 3) (n-term 4)))
                        (expr ((n-term 5) (n-term 6))))))
        ; (map-atom (1 2 3) $x (+ $x 1)) -> (2 3 4)
        ($_01 (check-eq scoped-map
                (run ("MapScope" $l123 (binding:scope (op2 "Plus" (idx 0) (n-term 1)))))
                ((expr ((n-term 2) (n-term 3) (n-term 4))))))
        ; (filter-atom (1 2 3 4 5) $x (> $x 3)) -> (4 5)
        ($_02 (check-eq scoped-filter
                (run ("FilterScope" $l12345 (binding:scope (op2 "Greater" (idx 0) (n-term 3)))))
                ((expr ((n-term 4) (n-term 5))))))
        ; (filter-atom (1 2) $x (superpose (True False))) -> (1 2) (once predTrue)
        ($_03 (check-eq scoped-filter-nondet
                (run ("FilterScope" (expr ((n-term 1) (n-term 2)))
                       (binding:scope ("Superpose" (tlist (("True") ("False")))))))
                ((expr ((n-term 1) (n-term 2))))))
        ; (foldl-atom (1 2 3) 10 $acc $x (- $acc $x)) -> 4 (left-fold acc-first order!)
        ($_04 (check-eq scoped-foldl-sub
                (run ("FoldlScope" $l123 (n-term 10)
                       (binding:scope ("LamBind" (binding:scope ("LamNow" (op2 "Minus" (idx 1) (idx 0))))))))
                ((n-term 4))))
        ; (foldl-atom ((1 2) (3 4) (5 6)) () $acc $x (append $acc $x)) -> (1 2 3 4 5 6)
        ($_05 (check-eq scoped-foldl-append
                (run ("FoldlScope" $pairs (expr ())
                       (binding:scope ("LamBind" (binding:scope ("LamNow" (op2 "AppendOp" (idx 1) (idx 0))))))))
                ((expr ((n-term 1) (n-term 2) (n-term 3) (n-term 4) (n-term 5) (n-term 6)))))))
   (println! (PART_3_SCOPED_LIST_OPS_OK)))

; ---- Part 4: Exchanged control & `basis:same-theory` separation -------------
!(let* (($ref (gslt:read-theory-in "langdef/basis/Lambda.module" "Lambda" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/LambdaPrograms.module" "ExchangedForall" LNil))
        ($_1 (check-eq exchanged-forall-empty
               (collapse (ExchangedForall:value ("Forall" ("Empty") (op1 "Less" (n-term 0)))))
               (("False"))))
        ($_2 (check-eq same-lambda-self (basis:same-theory $ref $ref ("value")) True))
        ($_3 (check-eq same-lambda-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("value"))) True)))
   (println! (PART_4_EXCHANGED_AND_SAME_THEORY_OK)))

!(println! (LAMBDA_QUANTIFIERS_PASSED))
