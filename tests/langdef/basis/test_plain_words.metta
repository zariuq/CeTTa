; Verification of `langdef/basis/PlainWords.module` across all ten plain-MeTTa
; basis theories (`list_to_set`, `remove-all-atom`, `nop`, `is-ground`,
; `=alpha`, `copy_term`, `is-space`, `add-atom-nodup`, `format-args`, `unify`),
; including real unbound host variables for `is-ground`, exchanged-inference
; control (`ExchangedNop`), and `basis:same-theory` separation.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/PlainWordsPrograms.module" "PlainWordsLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/PlainWordsPrograms.module" "ExchangedNop" LNil))

!(bind! &pwpass (new-state 0))
!(bind! &pw-sp  (new-space))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &pwpass (+ (get-state &pwpass) 1))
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
(= (s-term $s) ("Lit" ("Str" $s)))
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (op1 $o $a) (expr (("Lit" ($o)) $a)))
(= (op2 $o $a $b) (expr (("Lit" ($o)) $a $b)))
(= (run $t) (collapse (PlainWordsLang:value $t)))

(= (pats $ps)
   (if (== $ps ()) ("NoPatterns")
       (let ($h $t) (decons-atom $ps) ("MorePatterns" $h (pats $t)))))
(= (p-parts $ps) ("Parts" (pats $ps)))

; Host hooks for open runtime judgments in `PlainWordsLang`.
(= (pw-is-unk? $x) (if (is-var $x) True (empty)))
(= (pw-alpha-same? $a $b) (if (=alpha $a $b) True (empty)))
(= (pw-copy $x) (copy_term $x))
(= (pw-is-space? $x)
   (case $x
     ((("Lit" ("Symbol" $s)) (if (str:starts-with $s "&") True (empty)))
      ($_ (empty)))))
(= (pw-holds $s) (match &pw-sp (in $s $u) $u))
(= (pw-added $s $u) (let $_ (add-atom &pw-sp (in $s $u)) True))
(= (pw-added-nodup $s $u)
   (let $dups (collapse (match &pw-sp (in $s $old) (if (=alpha $old $u) hit (empty))))
     (if (== $dups ()) (let $_ (add-atom &pw-sp (in $s $u)) True) True)))
(= (pw-tlist-to-host ("Nil")) ())
(= (pw-tlist-to-host ("Cons" $h $t))
   (let $hv
     (case $h
       ((("Lit" ("Int" ("zPos" ("Odd" ("Zero"))))) 1)
        (("Lit" ("Str" $s)) $s)
        (("Lit" ("Symbol" $s)) (atom_concat $s ""))
        ($_ $h)))
     (cons-atom $hv (pw-tlist-to-host $t))))
(= (pw-format $fmt $args) (format-args $fmt (pw-tlist-to-host $args)))

!(let $suf (if (== (gslt:dialect) he) "-raw" "")
   (gslt:define &self
     (Beside 8
       (LCons (gslt:formatted "(= (PlainWordsLang:unknown{} (\"Nil\")) $any)" ($suf))
       (LCons (gslt:formatted "(= (PlainWordsLang:isUnknown{} $x) (pw-is-unk? $x))" ($suf))
       (LCons (gslt:formatted "(= (PlainWordsLang:alphaSame{} $a $b) (pw-alpha-same? $a $b))" ($suf))
       (LCons (gslt:formatted "(= (PlainWordsLang:copiedTerm{} $x) (pw-copy $x))" ($suf))
       (LCons (gslt:formatted "(= (PlainWordsLang:isSpaceRef{} $x) (pw-is-space? $x))" ($suf))
       (LCons (gslt:formatted "(= (PlainWordsLang:holds{} $s) (pw-holds $s))" ($suf))
       (LCons (gslt:formatted "(= (PlainWordsLang:added{} $s $u) (pw-added $s $u))" ($suf))
       (LCons (gslt:formatted "(= (PlainWordsLang:addedNodup{} $s $u) (pw-added-nodup $s $u))" ($suf))
              LNil)))))))))))
!(let $suf (if (== (gslt:dialect) he) "-raw" "")
   (gslt:define &self
     (Beside 1
       (LCons (gslt:formatted "(= (PlainWordsLang:textFormat{} $fmt $args) (pw-format $fmt $args))" ($suf))
              LNil))))

; ---- Part 1: `list_to_set`, `remove-all-atom`, and `nop` --------------------
!(let* (($_01 (check-eq lts-dedup    (run (op1 "ListToSetOp" (expr ((n-term 3) (n-term 1) (n-term 2) (n-term 1) (n-term 3)))))
                                     ((expr ((n-term 3) (n-term 1) (n-term 2))))))
        ($_02 (check-eq lts-empty    (run (op1 "ListToSetOp" (expr ()))) ((expr ()))))
        ($_03 (check-eq lts-nonlist  (run (op1 "ListToSetOp" (n-term 5))) ()))
        ($_04 (check-eq rem-all-hit  (run (op2 "RemoveAllAtomOp" (n-term 1) (expr ((n-term 1) (n-term 2) (n-term 1) (n-term 3)))))
                                     ((expr ((n-term 2) (n-term 3))))))
        ($_05 (check-eq rem-all-miss (run (op2 "RemoveAllAtomOp" (n-term 9) (expr ((n-term 1) (n-term 2)))))
                                     ((expr ((n-term 1) (n-term 2))))))
        ($_06 (check-eq rem-all-nonl (run (op2 "RemoveAllAtomOp" (n-term 1) (n-term 5))) ()))
        ($_07 (check-eq nop-one      (run (op1 "NopOp" (op2 "Plus" (n-term 1) (n-term 2)))) ((expr ()))))
        ($_08 (check-eq nop-empty    (run (op1 "NopOp" ("Empty"))) ()))
        ($_09 (check-eq nop-two      (run (op1 "NopOp" ("Superpose" (tlist ((n-term 1) (n-term 2)))))) ((expr ()) (expr ())))))
   (println! (PART_1_LISTS_AND_NOP_OK)))

; ---- Part 2: `is-ground`, `=alpha`, `copy_term` -----------------------------
!(let* (($_01 (check-eq ground-int    (run (op1 "IsGroundOp" (n-term 5))) (("True"))))
        ($_02 (check-eq ground-empty  (run (op1 "IsGroundOp" (expr ()))) (("True"))))
        ($_03 (check-eq ground-nested (run (op1 "IsGroundOp" (expr ((sym "f") (n-term 1) (expr ((sym "g") (n-term 2))))))) (("True"))))
        ($_04 (check-eq ground-var    (run ("Some" (binding:scope (op1 "IsGroundOp" (idx 0))))) (("False"))))
        ($_05 (check-eq ground-in-ex  (run ("Some" (binding:scope (op1 "IsGroundOp" (expr ((sym "f") (n-term 1) (expr ((sym "g") (idx 0))))))))) (("False"))))
        ($_06 (check-eq ground-part   (run ("Some" (binding:scope (op1 "IsGroundOp" (op1 "Plus" (idx 0)))))) (("False"))))
        ($_07 (check-eq alpha-same-v  (run ("Some" (binding:scope ("Some" (binding:scope
                                        (op2 "AlphaEqOp" (expr ((sym "f") (idx 1) (idx 1))) (expr ((sym "f") (idx 0) (idx 0)))))))))
                                      (("True"))))
        ($_08 (check-eq alpha-diff-v  (run ("Some" (binding:scope ("Some" (binding:scope ("Some" (binding:scope
                                        (op2 "AlphaEqOp" (expr ((sym "f") (idx 2) (idx 1))) (expr ((sym "f") (idx 0) (idx 0)))))))))))
                                      (("False"))))
        ($_09 (check-eq alpha-ground  (run (op2 "AlphaEqOp" (expr ((sym "a") (n-term 1))) (expr ((sym "a") (n-term 1))))) (("True"))))
        ($_10 (check-eq copy-ground   (run (op1 "CopyTermOp" (expr ((sym "k") (n-term 1) (n-term 2))))) ((expr ((sym "k") (n-term 1) (n-term 2))))))
        ($_11 (check-eq copy-fresh    (run ("Some" (binding:scope
                                        ("Bind" (expr ((sym "pair") (idx 0) (idx 0)))
                                          (binding:scope
                                            ("Bind" (op1 "CopyTermOp" (idx 0))
                                              (binding:scope (op2 "AlphaEqOp" (idx 1) (idx 0)))))))))
                                      (("True")))))
   (println! (PART_2_UNKNOWNS_PLAIN_OK)))

; ---- Part 3: `is-space`, `add-atom-nodup`, `format-args`, 4-arg `unify` -----
!(let* (($_01 (check-eq is-space-self   (run (op1 "IsSpaceOp" (sym "&self"))) (("True"))))
        ($_02 (check-eq is-space-named  (run (op1 "IsSpaceOp" (sym "&s")))    (("True"))))
        ($_03 (check-eq is-space-sym    (run (op1 "IsSpaceOp" (sym "foo")))   (("False"))))
        ($_04 (check-eq is-space-int    (run (op1 "IsSpaceOp" (n-term 1)))    (("False"))))
        ($_05 (check-eq nodup-add-1     (run ("AddAtomNodup" (sym "&s") (expr ((sym "p") (op2 "Plus" (n-term 1) (n-term 2)))))) ((expr ()))))
        ($_06 (check-eq nodup-add-2     (run ("AddAtomNodup" (sym "&s") (expr ((sym "p") (op2 "Plus" (n-term 1) (n-term 2)))))) ((expr ()))))
        ($_07 (check-eq nodup-count-1   (run (op1 "GetAtoms" (sym "&s")))
                                        ((expr ((sym "p") (expr (("Lit" ("Plus")) (n-term 1) (n-term 2))))))))
        ($_08 (check-eq nodup-var-1     (run ("Some" (binding:scope ("AddAtomNodup" (sym "&s2") (expr ((sym "q") (idx 0))))))) ((expr ()))))
        ($_09 (check-eq nodup-var-2     (run ("Some" (binding:scope ("AddAtomNodup" (sym "&s2") (expr ((sym "q") (idx 0))))))) ((expr ()))))
        ($_10 (check-eq nodup-var-cnt   (length (run (op1 "GetAtoms" (sym "&s2")))) 1))
        ($_11 (check-eq fmt-args-ok     (run (op2 "FormatArgsOp" (s-term "a={} b={}") (expr ((n-term 1) (s-term "hi"))))) ((s-term "a=1 b=hi"))))
        ($_12 (check-eq fmt-args-plain  (run (op2 "FormatArgsOp" (s-term "plain") (expr ()))) ((s-term "plain"))))
        ($_13 (check-eq unify-uneval-no (run ("UnifyPeTTa" (op2 "Plus" (n-term 1) (n-term 2)) ("Is" (n-term 3)) ("Now" (sym "yes")) (sym "no")))
                                        ((sym "no"))))
        ($_14 (check-eq unify-uneval-ok (run ("UnifyPeTTa" (op2 "Plus" (n-term 1) (n-term 2))
                                               (p-parts (("Is" ("Lit" ("Plus"))) ("Is" (n-term 1)) ("Is" (n-term 2))))
                                               ("Now" (sym "yes")) (sym "no")))
                                        ((sym "yes"))))
        ($_15 (check-eq unify-bind      (run ("Bind" (op2 "Plus" (n-term 1) (n-term 2))
                                               (binding:scope
                                                 ("UnifyPeTTa" (expr ((sym "Box") (idx 0)))
                                                   (p-parts (("Is" (sym "Box")) ("New")))
                                                   ("With" (binding:scope ("Now" (op2 "Plus" (idx 0) (n-term 10)))))
                                                   (sym "miss")))))
                                        ((n-term 13))))
        ($_16 (check-eq unify-miss      (run ("UnifyPeTTa" (expr ((sym "Box") (n-term 1)))
                                               (p-parts (("Is" (sym "Other")) ("New")))
                                               ("With" (binding:scope ("Now" (idx 0))))
                                               (sym "miss")))
                                        ((sym "miss")))))
   (println! (PART_3_SPACES_FORMAT_UNIFY_OK)))

; ---- Part 4: Exchanged control, `basis:same-theory`, and count guard --------
!(let* (($ref (gslt:read-theory-in "tests/langdef/basis/PlainWordsPrograms.module" "PlainWordsLang" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/PlainWordsPrograms.module" "ExchangedNop" LNil))
        ($_01 (check-eq exchanged-nop
                (collapse (ExchangedNop:value (op1 "NopOp" (n-term 5))))
                (("True"))))
        ($_02 (check-eq same-pw-self (basis:same-theory $ref $ref ("call")) True))
        ($_03 (check-eq same-pw-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("call"))) True))
        ; Guard: 9 + 11 + 16 + 3 = 39 checks!
        ($_04 (check-eq total-pw-pass-count (get-state &pwpass) 39)))
   (println! (PART_4_EXCHANGED_AND_COUNT_OK)))

!(println! (PLAIN_WORDS_PASSED))
