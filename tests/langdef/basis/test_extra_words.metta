; Verification of additive basis theories:
; - `Sorting.SortDedupOf` (`sort` with mixed Int/Float deduplication)
; - `Lists.ListExcludeOf` (`exclude-item` structural filter)
; - `Spaces.AddAtomsOf` (`add-atoms` written vs `let`-bound lists returning `()`)
; - `Spaces.TransactionOf` (`transaction` atomic commit, empty rollback, nesting)
; - `MatchBranches.SwitchOf` (`switch` value-matching without `Empty` fallback)
; - `Text.TextOf` (`atom_concat`, `atom_chars`, `parse`, `sread`, `repra`)
; Plus exchanged-inference control (`ExchangedSort`) and `basis:same-theory`.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/ExtraWordsPrograms.module" "ExtraLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/ExtraWordsPrograms.module" "ExchangedSort" LNil))

!(bind! &epass (new-state 0))
!(bind! &sp-seq (new-state 0))
!(bind! &tx-stack (new-state ()))
!(bind! &store (new-state ()))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &epass (+ (get-state &epass) 1))
         (println! (PASS $name)))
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
(= (f-fin $sign $sig $exp) ("Lit" ("Float" ("fFinite" ($sign) (d-of $sig) (z-of $exp)))))
(= (f-zero)  ("Lit" ("Float" ("fZero"))))
(= (f-nzero) ("Lit" ("Float" ("fNegZero"))))
(= (f-1)     (f-fin "fPlus" 4503599627370496 -52))
(= (s-term $s) ("Lit" ("Str" $s)))
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (op1 $o $a) (expr (("Lit" ($o)) $a)))
(= (op2 $o $a $b) (expr (("Lit" ($o)) $a $b)))
(= (run $t) (collapse (ExtraLang:value $t)))

; Transactional list-backed store for `holds`/`added`/`txOpened`/`txCommitted`/`txAborted`.
(= (mk-space!)
   (let* (($k (+ (get-state &sp-seq) 1))
          ($_ (change-state! &sp-seq $k)))
     (expr ((sym "Space") (n-term $k)))))
(= (store-add! $s $u)
   (let $_ (change-state! &store (append (get-state &store) ((entry $s $u))))
     True))
(= (store-holds-in $s $xs)
   (if (== $xs ()) (empty)
       (let ($h $t) (decons-atom $xs)
         (case $h
           (((entry $s2 $u)
             (if (binding:same $s $s2)
                 (superpose ($u (store-holds-in $s $t)))
                 (store-holds-in $s $t)))
            ($_ (store-holds-in $s $t)))))))
(= (store-holds $s) (store-holds-in $s (get-state &store)))

(= (tx-open!)
   (let* (($snap (get-state &store))
          ($stk  (get-state &tx-stack))
          ($id   (+ (length $stk) 1))
          ($_    (change-state! &tx-stack (cons (tx $id $snap) $stk))))
     (n-term $id)))
(= (tx-commit! $tok)
   (let* (($stk (get-state &tx-stack))
          ($_   (change-state! &tx-stack (cdr-atom $stk))))
     True))
(= (tx-abort! $tok)
   (let* (($stk (get-state &tx-stack))
          ((tx $_id $snap) (car-atom $stk))
          ($_1  (change-state! &store $snap))
          ($_2  (change-state! &tx-stack (cdr-atom $stk))))
     True))

; Minimal lexicographic name order & text hooks for `Sorting`/`Text`.
(= (name-lt $a $b) (if (@< $a $b) True (empty)))
(= (term-as-text ("Lit" ("Symbol" $s))) $s)
(= (term-as-text ("Lit" ("Str" $s))) $s)
(= (term-as-text ("Lit" ("Int" ("zPos" ("Even" ("Odd" ("Zero"))))))) "2")
(= (term-as-text ("Lit" ("Int" ("zPos" ("Odd" ("Zero")))))) "1")
(= (text-concat $a $b) (repr (atom_concat (parse (repr (term-as-text $a))) (parse (repr (term-as-text $b))))))
(= (text-concat-raw $a $b)
   (let* (($sa (term-as-text $a))
          ($sb (term-as-text $b)))
     (format-args "{}{}" ($sa $sb))))
(= (chars-of ("Lit" ("Symbol" "abc"))) (tlist ((sym "a") (sym "b") (sym "c"))))
(= (chars-of ("Lit" ("Str" ""))) ("Nil"))
(= (parse-of ("Lit" ("Str" "(+ 1 2)"))) (op2 "Plus" (n-term 1) (n-term 2)))
(= (parse-of ("Lit" ("Str" "foo"))) (sym "foo"))
(= (parse-of ("Lit" ("Int" $z))) ("Lit" ("Int" $z)))
(= (repra-of ("Lit" ("Symbol" "a"))) "a")
(= (repra-of ("Expr" ("Cons" ("Lit" ("Int" ("zPos" ("Odd" ("Zero"))))) ("Cons" ("Lit" ("Int" ("zPos" ("Even" ("Odd" ("Zero")))))) ("Nil"))))) "[1,2]")

!(let $suf (if (== (gslt:dialect) he) "-raw" "")
   (gslt:define &self
     (Beside 14
       (LCons (gslt:formatted "(= (ExtraLang:nameLess{} $a $b) (name-lt $a $b))" ($suf))
       (LCons (gslt:formatted "(= (ExtraLang:boolName{} (\"False\")) \"false\")" ($suf))
       (LCons (gslt:formatted "(= (ExtraLang:boolName{} (\"True\")) \"true\")" ($suf))
       (LCons (gslt:formatted "(= (ExtraLang:valName{} (\"Plus\")) \"+\")" ($suf))
       (LCons (gslt:formatted "(= (ExtraLang:holds{} $s) (store-holds $s))" ($suf))
       (LCons (gslt:formatted "(= (ExtraLang:added{} $s $u) (store-add! $s $u))" ($suf))
       (LCons (gslt:formatted "(= (ExtraLang:freshSpace{} (\"Nil\")) (mk-space!))" ($suf))
       (LCons (gslt:formatted "(= (ExtraLang:txOpened{} (\"Nil\")) (tx-open!))" ($suf))
       (LCons (gslt:formatted "(= (ExtraLang:txCommitted{} $tok) (tx-commit! $tok))" ($suf))
       (LCons (gslt:formatted "(= (ExtraLang:txAborted{} $tok) (tx-abort! $tok))" ($suf))
       (LCons (gslt:formatted "(= (ExtraLang:textConcat{} $a $b) (text-concat-raw $a $b))" ($suf))
       (LCons (gslt:formatted "(= (ExtraLang:textChars{} $a) (chars-of $a))" ($suf))
       (LCons (gslt:formatted "(= (ExtraLang:textParse{} $a) (parse-of $a))" ($suf))
       (LCons (gslt:formatted "(= (ExtraLang:termRepra{} $a) (repra-of $a))" ($suf))
              LNil)))))))))))))))))

!(gslt:define &self
   (Beside 4
     (LCons "(= (ExchangedSort:nameLess $a $b) (name-lt $a $b))"
     (LCons "(= (ExchangedSort:boolName (\"False\")) \"false\")"
     (LCons "(= (ExchangedSort:boolName (\"True\")) \"true\")"
     (LCons "(= (ExchangedSort:valName (\"Plus\")) \"+\")"
            LNil))))))

; ---- Part 1: `Sorting.SortDedupOf` (`sort`) ---------------------------------
!(let* (($_01 (check-eq sort-dedup-mixed
                (run (op1 "SortOp" (expr ((n-term 3) (n-term 1) (n-term 2) (n-term 1) (f-1) (n-term 0) (f-zero) (f-nzero)))))
                ((expr ((f-nzero) (f-zero) (n-term 0) (f-1) (n-term 1) (n-term 2) (n-term 3))))))
        ($_02 (check-eq sort-dedup-syms
                (run (op1 "SortOp" (expr ((sym "c") (sym "a") (sym "b") (sym "a")))))
                ((expr ((sym "a") (sym "b") (sym "c"))))))
        ($_03 (check-eq sort-empty (run (op1 "SortOp" (expr ()))) ((expr ()))))
        ($_04 (check-eq sort-nonlist-empty (run (op1 "SortOp" (n-term 5))) ())))
   (println! (PART_1_SORT_OK)))

; ---- Part 2: `Lists.ListExcludeOf` (`exclude-item`) -------------------------
!(let* (($_01 (check-eq excl-basic
                (run (op2 "ExcludeItem" (n-term 2) (expr ((n-term 1) (n-term 2) (n-term 3) (n-term 2) (n-term 4)))))
                ((expr ((n-term 1) (n-term 3) (n-term 4))))))
        ($_02 (check-eq excl-structural-float
                (run (op2 "ExcludeItem" (n-term 1) (expr ((n-term 1) (f-1) (n-term 2) (n-term 1) (n-term 3)))))
                ((expr ((f-1) (n-term 2) (n-term 3))))))
        ($_03 (check-eq excl-absent
                (run (op2 "ExcludeItem" (n-term 9) (expr ((n-term 1) (n-term 2)))))
                ((expr ((n-term 1) (n-term 2))))))
        ($_04 (check-eq excl-nil
                (run (op2 "ExcludeItem" (n-term 1) (expr ())))
                ((expr ()))))
        ($_05 (check-eq excl-nonlist-empty
                (run (op2 "ExcludeItem" (n-term 1) (n-term 5)))
                ())))
   (println! (PART_2_EXCLUDE_ITEM_OK)))

; ---- Part 3: `Spaces.AddAtomsOf` (`add-atoms`) & `TransactionOf` ------------
!(let* (($sp1 (car-atom (run (expr (("Lit" ("NewSpace")))))))
        ($_01 (check-eq add-atoms-written-ret
                (run ("AddAtoms" $sp1 (expr ((expr ((sym "a") (op2 "Plus" (n-term 1) (n-term 2))))
                                             (expr ((sym "b") (n-term 2)))))))
                ((expr ()))))
        ($_02 (check-eq add-atoms-let-bound-ret
                (run ("Bind" (op2 "ConsOp" (expr ((sym "c") (op2 "Plus" (n-term 3) (n-term 4)))) (expr ()))
                       (binding:scope ("AddAtoms" $sp1 (idx 0)))))
                ((expr ()))))
        ($_03 (check-eq add-atoms-contents
                (run (op1 "GetAtoms" $sp1))
                ((expr ((sym "a") (op2 "Plus" (n-term 1) (n-term 2))))
                 (expr ((sym "b") (n-term 2)))
                 (expr ((sym "c") (n-term 7))))))
        ; `transaction`: commit, rollback on empty, nested outer-fail rollback, nondet commit.
        ($sp2 (car-atom (run (expr (("Lit" ("NewSpace")))))))
        ($_04 (check-eq tx-commit-val
                (run ("Transaction"
                       ("Progn" (tlist (("AddAtom" $sp2 (expr ((sym "ok") (n-term 1))))
                                        (n-term 42))))))
                ((n-term 42))))
        ($_05 (check-eq tx-rollback-empty
                (run ("Transaction"
                       ("Progn" (tlist (("AddAtom" $sp2 (expr ((sym "bad") (n-term 2))))
                                        ("Empty"))))))
                ()))
        ($_06 (check-eq tx-nested-outer-fail
                (run ("Transaction"
                       ("Progn" (tlist (("Transaction"
                                          ("Progn" (tlist (("AddAtom" $sp2 (expr ((sym "nest") (n-term 3))))
                                                           (n-term 1)))))
                                        ("Empty"))))))
                ()))
        ($_07 (check-eq tx-first-answer-only
                (run ("Transaction"
                       ("Progn" (tlist (("AddAtom" $sp2 (expr ((sym "multi") (n-term 4))))
                                        ("Superpose" (tlist ((n-term 10) (n-term 20)))))))))
                ((n-term 10))))
        ($_08 (check-eq tx-store-only-committed
                (run (op1 "GetAtoms" $sp2))
                ((expr ((sym "ok") (n-term 1)))
                 (expr ((sym "multi") (n-term 4)))))))
   (println! (PART_3_ADD_ATOMS_AND_TRANSACTION_OK)))

; ---- Part 4: `MatchBranches.SwitchOf` (`switch` vs `case`) ------------------
!(let* (($arms ("MatchArm" (n-term 2) (sym "two")
                 ("EmptyArm" (sym "was_empty")
                   ("BindArm" (binding:scope (expr ((sym "got") (idx 0))))
                     ("NoArms")))))
        ($_01 (check-eq switch-evals-scrut
                (run ("Switch" (op2 "Plus" (n-term 1) (n-term 1)) $arms))
                ((sym "two"))))
        ($_02 (check-eq switch-empty-no-fallback
                (run ("Switch" ("Empty") $arms))
                ()))
        ($_03 (check-eq case-empty-does-fallback
                (run ("Case" ("Empty") $arms))
                ((sym "was_empty"))))
        ($_04 (check-eq switch-nondet
                (run ("Switch" ("Superpose" (tlist ((n-term 1) (n-term 2))))
                       ("MatchArm" (n-term 1) (sym "one")
                         ("MatchArm" (n-term 2) (sym "two") ("NoArms")))))
                ((sym "one") (sym "two"))))
        ($_05 (check-eq switch-miss-empty
                (run ("Switch" (n-term 99)
                       ("MatchArm" (n-term 1) (sym "one") ("NoArms"))))
                ())))
   (println! (PART_4_SWITCH_OK)))

; ---- Part 5: `Text.TextOf` (`atom_concat`, `atom_chars`, `parse`, `sread`, `repra`)
!(let* (($_01 (check-eq text-atom-concat-sym
                (run (op2 "AtomConcatOp" (sym "foo") (sym "bar")))
                ((sym "foobar"))))
        ($_02 (check-eq text-atom-concat-str
                (run (op2 "AtomConcatOp" (s-term "item_") (n-term 2)))
                ((sym "item_2"))))
        ($_03 (check-eq text-atom-chars-sym
                (run (op1 "AtomCharsOp" (sym "abc")))
                ((expr ((sym "a") (sym "b") (sym "c"))))))
        ($_04 (check-eq text-atom-chars-empty
                (run (op1 "AtomCharsOp" (s-term "")))
                ((expr ()))))
        ($_05 (check-eq text-parse-expr
                (run (op1 "ParseOp" (s-term "(+ 1 2)")))
                ((op2 "Plus" (n-term 1) (n-term 2)))))
        ($_06 (check-eq text-sread-expr
                (run (op1 "SreadOp" (s-term "(+ 1 2)")))
                ((op2 "Plus" (n-term 1) (n-term 2)))))
        ($_07 (check-eq text-parse-int
                (run (op1 "ParseOp" (n-term 5)))
                ((n-term 5))))
        ($_08 (check-eq text-repra-sym
                (run (op1 "RepraOp" (sym "a")))
                ((sym "a"))))
        ($_09 (check-eq text-repra-list
                (run (op1 "RepraOp" (expr ((n-term 1) (n-term 2)))))
                ((sym "[1,2]")))))
   (println! (PART_5_TEXT_OK)))

; ---- Part 6: Exchanged control, `basis:same-theory`, and count guard --------
!(let* (($ref (gslt:read-theory-in "tests/langdef/basis/ExtraWordsPrograms.module" "ExtraLang" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/ExtraWordsPrograms.module" "ExchangedSort" LNil))
        ($_01 (check-eq exchanged-sort-keeps-dups
                (collapse (ExchangedSort:value (op1 "SortOp" (expr ((n-term 2) (n-term 1) (n-term 1))))))
                ((expr ((n-term 1) (n-term 1) (n-term 2))))))
        ($_02 (check-eq same-extra-self (basis:same-theory $ref $ref ("call")) True))
        ($_03 (check-eq same-extra-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("call"))) True))
        ; Guard against silent `(empty)`: 4 + 5 + 8 + 5 + 9 + 3 = 34 checks!
        ($_04 (check-eq total-extra-pass-count (get-state &epass) 34)))
   (println! (PART_6_EXCHANGED_AND_COUNT_OK)))

!(println! (EXTRA_WORDS_PASSED))
