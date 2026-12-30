; Verification of `ListHigherOrder.module` (`id`, `is-expr`, `last`, `reverse`,
; `first-from-pair`, `second-from-pair`, `map-atom`, `filter-atom`, `foldl-atom`,
; and `chain`), including partial calls (`(+ 1)`, `(< 2)`), nondeterministic and
; empty predicates/mappers/folders, live native PeTTa differential parity, and
; exchanged-inference + `basis:same-theory` separation.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/ListHigherOrderPrograms.module" "LHOLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/ListHigherOrderPrograms.module" "ExchangedReverse" LNil))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (println! (PASS $name))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (is-diff? $res)
   (case $res
     (((Difference $_r $_d) True)
      ($_ False))))

; Helpers for building `LHOLang` AST terms.
(= (z-of $n)
   (if (== $n 0) ("zZero")
       (if (> $n 0) ("zPos" (d-of $n)) ("zNeg" (d-of (- 0 $n))))))
(= (d-of $n)
   (if (== $n 0) ("Zero")
       (let $r (% $n 2) (if (== $r 0) ("Even" (d-of (/ $n 2))) ("Odd" (d-of (/ (- $n 1) 2)))))))
(= (n-term $n) ("Lit" ("Int" (z-of $n))))
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (op1 $o $a) (expr (("Lit" ($o)) $a)))
(= (op2 $o $a $b) (expr (("Lit" ($o)) $a $b)))
(= (op3 $o $a $b $c) (expr (("Lit" ($o)) $a $b $c)))
(= (run $t) (collapse (LHOLang:value $t)))

!(bind! &eff-keep (new-state 0))
!(bind! &eff-drop (new-state 0))
!(bind! &eff-late (new-state 0))
(= (eff-cell keep) &eff-keep)
(= (eff-cell drop) &eff-drop)
(= (eff-cell late) &eff-late)
(= (eff-reset!)
   (let* (($_1 (change-state! &eff-keep 0))
          ($_2 (change-state! &eff-drop 0))
          ($_3 (change-state! &eff-late 0)))
     True))
(= (eff-mark! $tag $x)
   (let $cell (eff-cell $tag)
     (change-state! $cell (+ (get-state $cell) 1))))
(= (eff-count $tag) (get-state (eff-cell $tag)))

; Install 8 guest helper functions into `LHOLang` (`no-ans`, `to-sym`, `both`,
; `two-ans`, `two-f`, plus effect-observing `seen`, `skip`, `tail`) to test
; nondeterministic, empty, and single-evaluation effect-count HO combinator cases!
!(let $suf (if (== (gslt:dialect) he) "-raw" "")
   (gslt:define &self
     (Beside 16
       (LCons (gslt:formatted "(= (LHOLang:arity{} (\"Lit\" (\"Symbol\" \"no-ans\"))) (\"Operand\" (\"NoMore\")))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:arity{} (\"Lit\" (\"Symbol\" \"to-sym\"))) (\"Operand\" (\"NoMore\")))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:arity{} (\"Lit\" (\"Symbol\" \"both\"))) (\"Operand\" (\"NoMore\")))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:arity{} (\"Lit\" (\"Symbol\" \"two-ans\"))) (\"Operand\" (\"NoMore\")))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:arity{} (\"Lit\" (\"Symbol\" \"two-f\"))) (\"Operand\" (\"Operand\" (\"NoMore\"))))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:arity{} (\"Lit\" (\"Symbol\" \"seen\"))) (\"Operand\" (\"NoMore\")))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:arity{} (\"Lit\" (\"Symbol\" \"skip\"))) (\"Operand\" (\"NoMore\")))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:arity{} (\"Lit\" (\"Symbol\" \"tail\"))) (\"Operand\" (\"NoMore\")))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:call{} (\"Lit\" (\"Symbol\" \"no-ans\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) (empty))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:call{} (\"Lit\" (\"Symbol\" \"to-sym\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) (\"Lit\" (\"Symbol\" \"a\")))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:call{} (\"Lit\" (\"Symbol\" \"both\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) (superpose ((\"True\") (\"False\"))))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:call{} (\"Lit\" (\"Symbol\" \"two-ans\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) (superpose ($x (LHOLang:value (\"Expr\" (\"Cons\" (\"Lit\" (\"Plus\")) (\"Cons\" (\"Quote\" $x) (\"Cons\" (\"Lit\" (\"Int\" (\"zPos\" (\"Even\" (\"Odd\" (\"Even\" (\"Odd\" (\"Zero\")))))))) (\"Nil\")))))))))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:call{} (\"Lit\" (\"Symbol\" \"two-f\")) (\"Cons\" (\"Quote\" $a) (\"Cons\" (\"Quote\" $b) (\"Nil\")))) (superpose ((LHOLang:value (\"Expr\" (\"Cons\" (\"Lit\" (\"Plus\")) (\"Cons\" (\"Quote\" $a) (\"Cons\" (\"Quote\" $b) (\"Nil\")))))) (LHOLang:value (\"Expr\" (\"Cons\" (\"Lit\" (\"Times\")) (\"Cons\" (\"Quote\" $a) (\"Cons\" (\"Quote\" $b) (\"Nil\")))))))))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:call{} (\"Lit\" (\"Symbol\" \"seen\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) (let $_ (eff-mark! keep $x) (superpose ((\"False\") (\"True\") (\"True\")))))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:call{} (\"Lit\" (\"Symbol\" \"skip\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) (let $_ (eff-mark! drop $x) (if True (\"False\") (\"True\"))))" ($suf))
       (LCons (gslt:formatted "(= (LHOLang:call{} (\"Lit\" (\"Symbol\" \"tail\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) (superpose ((\"True\") (let $_ (eff-mark! late $x) (if True (\"False\") (\"True\"))))))" ($suf))
              LNil)))))))))))))))))))

; ---- Part 1: List utilities & predicates ------------------------------------
!(let* (($l123 (expr ((n-term 1) (n-term 2) (n-term 3))))
        ($l321 (expr ((n-term 3) (n-term 2) (n-term 1))))
        ($pair (expr ((sym "A") (sym "B"))))
        ($tri  (expr ((sym "A") (sym "B") (sym "C"))))
        ($emp  (expr ()))
        ($_01 (check-eq util-id-int       (run (op1 "IdOp" (n-term 42))) ((n-term 42))))
        ($_02 (check-eq util-id-expr      (run (op1 "IdOp" $l123)) ($l123)))
        ($_03 (check-eq util-is-expr-list (run (op1 "IsExprOp" $l123)) (("True"))))
        ($_04 (check-eq util-is-expr-emp  (run (op1 "IsExprOp" $emp)) (("True"))))
        ($_05 (check-eq util-is-expr-int  (run (op1 "IsExprOp" (n-term 1))) (("False"))))
        ($_06 (check-eq util-is-expr-sym  (run (op1 "IsExprOp" (sym "a"))) (("False"))))
        ($_07 (check-eq util-is-expr-bool (run (op1 "IsExprOp" ("True"))) (("False"))))
        ($_08 (check-eq util-last-123     (run (op1 "LastOp" $l123)) ((n-term 3))))
        ($_09 (check-eq util-last-empty   (run (op1 "LastOp" $emp)) ()))
        ($_10 (check-eq util-rev-123      (run (op1 "ReverseOp" $l123)) ($l321)))
        ($_11 (check-eq util-rev-empty    (run (op1 "ReverseOp" $emp)) ($emp)))
        ($_12 (check-eq util-first-pair   (run (op1 "FirstFromPair" $pair)) ((sym "A"))))
        ($_13 (check-eq util-second-pair  (run (op1 "SecondFromPair" $pair)) ((sym "B"))))
        ($_14 (check-eq util-first-tri    (run (op1 "FirstFromPair" $tri)) ()))
        ($_15 (check-eq util-first-empty  (run (op1 "FirstFromPair" $emp)) ())))
   (println! (PART_1_LIST_UTIL_OK)))

; ---- Part 2: Higher-order `map-atom`, `filter-atom`, `foldl-atom` + `chain` -
!(let* (($l12   (expr ((n-term 1) (n-term 2))))
        ($l123  (expr ((n-term 1) (n-term 2) (n-term 3))))
        ($l1234 (expr ((n-term 1) (n-term 2) (n-term 3) (n-term 4))))
        ($emp   (expr ()))
        ; Partial functions via `Expressions.module` `Partial`: `(+ 1)` and `(< 2)`!
        ($plus1 (op1 "Plus" (n-term 1)))
        ($lt2   (op1 "Less" (n-term 2)))
        ($_01 (check-eq ho-map-partial
                (run (op2 "MapAtom" $l123 $plus1))
                ((expr ((n-term 2) (n-term 3) (n-term 4))))))
        ($_02 (check-eq ho-map-empty
                (run (op2 "MapAtom" $emp $plus1))
                ($emp)))
        ($_03 (check-eq ho-map-no-ans
                (run (op2 "MapAtom" $l12 (sym "no-ans")))
                ()))
        ($_04 (check-eq ho-map-cartesian
                (run (op2 "MapAtom" $l12 (sym "two-ans")))
                ((expr ((n-term 1) (n-term 2)))
                 (expr ((n-term 1) (n-term 12)))
                 (expr ((n-term 11) (n-term 2)))
                 (expr ((n-term 11) (n-term 12))))))
        ($_05 (check-eq ho-filter-partial
                (run (op2 "FilterAtom" $l1234 $lt2))
                ((expr ((n-term 3) (n-term 4))))))
        ($_06 (check-eq ho-filter-empty
                (run (op2 "FilterAtom" $emp $lt2))
                ($emp)))
        ($_07 (check-eq ho-filter-nonbool
                (run (op2 "FilterAtom" $l123 (sym "to-sym")))
                ($emp)))
        ($_08 (check-eq ho-filter-no-ans
                (run (op2 "FilterAtom" $l12 (sym "no-ans")))
                ($emp)))
        ($_09 (check-eq ho-filter-both-once
                (run (op2 "FilterAtom" (expr ((n-term 1))) (sym "both")))
                ((expr ((n-term 1))))))
        ($_10 (check-eq ho-foldl-plus
                (run (op3 "FoldlAtom" $l1234 (n-term 0) ("Lit" ("Plus"))))
                ((n-term 10))))
        ($_11 (check-eq ho-foldl-empty
                (run (op3 "FoldlAtom" $emp (n-term 99) ("Lit" ("Plus"))))
                ((n-term 99))))
        ($_12 (check-eq ho-foldl-nondet
                (run (op3 "FoldlAtom" $l12 (n-term 1) (sym "two-f")))
                ((n-term 4) (n-term 4) (n-term 3) (n-term 2))))
        ($_13 (check-eq chain-basic
                (run ("Chain" (op2 "Plus" (n-term 2) (n-term 4))
                       (binding:scope (op2 "Times" (n-term 3) (idx 0)))))
                ((n-term 18))))
        ($_14 (check-eq chain-empty
                (run ("Chain" ("Empty") (binding:scope (n-term 42))))
                ()))
        ($_15 (check-eq chain-nondet
                (run ("Chain" ("Superpose" (tlist ((n-term 1) (n-term 2))))
                       (binding:scope (op2 "Plus" (idx 0) (n-term 10)))))
                ((n-term 11) (n-term 12))))
        ; Single-evaluation effect parity: each item evaluated at most once,
        ; short-circuiting at first True and never retrying on False.
        ($rbr (expr ((sym "red") (sym "blue") (sym "red"))))
        ($_e0 (eff-reset!))
        ($rk  (run (op2 "FilterAtom" $rbr (sym "seen"))))
        ($ck  (eff-count keep))
        ($_e1 (check-eq eff-filter-keep-ans   $rk ($rbr)))
        ($_e2 (check-eq eff-filter-keep-count $ck 3))
        ($_e3 (eff-reset!))
        ($rd  (run (op2 "FilterAtom" $rbr (sym "skip"))))
        ($cd  (eff-count drop))
        ($_e4 (check-eq eff-filter-drop-ans   $rd ($emp)))
        ($_e5 (check-eq eff-filter-drop-count $cd 3))
        ($_e6 (eff-reset!))
        ($rt  (run (op2 "FilterAtom" $rbr (sym "tail"))))
        ($ct  (eff-count late))
        ($_e7 (check-eq eff-filter-tail-ans   $rt ($rbr)))
        ; PeTTa's `once` is lazy (0 late markers); HE's `--profile extended`
        ; `once` evaluates all branches of the single call eagerly (3, never 6).
        ($_e8 (check-eq eff-filter-tail-count $ct (if (== (gslt:dialect) he) 3 0))))
   (println! (PART_2_HIGHER_ORDER_AND_CHAIN_OK)))

; ---- Part 3: Exchanged control & `basis:same-theory` separation -------------
!(let* (($ref (gslt:read-theory-in "langdef/basis/ListHigherOrder.module" "ListHigherOrder" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/ListHigherOrderPrograms.module" "ExchangedReverse" LNil))
        ($l123 (expr ((n-term 1) (n-term 2) (n-term 3))))
        ($_1 (check-eq exchanged-reverse-unchanged
               (collapse (ExchangedReverse:value (op1 "ReverseOp" $l123)))
               ($l123)))
        ($_2 (check-eq same-lho-self (basis:same-theory $ref $ref ("call")) True))
        ($_3 (check-eq same-lho-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("call"))) True)))
   (println! (PART_3_EXCHANGED_AND_SAME_THEORY_OK)))

!(println! (LIST_HIGHER_ORDER_PASSED))
