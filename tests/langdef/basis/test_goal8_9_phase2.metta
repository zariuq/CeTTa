; Comprehensive verification of Goal 8 (`Spaces.module`) and Goal 9 Phase 2
; (`Sorting.module` and `Floats.module` exact IEEE 754 binary64):
;   1. `SpacesAndState`: real CeTTa space/state effect ports backing `match`
;      (via `Patterns.fits`), `add-atom` (unevaluated + bound-var substitution),
;      `remove-atom` (removes all copies, returns True/False), `add-reduct`,
;      `get-atoms`, `new-space`, `new-state`, `get-state`, `change-state!`.
;   2. `Sorting`: `msort` matching PeTTa/CeTTa standard term order across
;      integers, `()`, symbols, booleans, and nested expressions.
;   3. `Floats`: bit-exact IEEE 754 binary64 (`newtons_method` 3.9199999999999995,
;      `(/ 1 3)` = 0.3333333333333333, `sqrt(2)` = 1.4142135623730951,
;      `(/ 6 2)` = exact Int 3, `(/ 7 2)` = 3.5, mixed Int/Float ops, exact
;      large-int vs float comparison, rounding modes, subnormal/overflow/clamp,
;      NaN/Inf, negative-exponent `pow-math`).
;   4. Exchanged-inference controls flipping both live answers and `basis:same-theory`.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/Goal89Phase2Programs.module" "SpacesLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/Goal89Phase2Programs.module" "SortingLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/Goal89Phase2Programs.module" "FloatsLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/Goal89Phase2Programs.module" "ExchangedSpaces" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/Goal89Phase2Programs.module" "ExchangedSorting" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/Goal89Phase2Programs.module" "ExchangedFloor" LNil))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (println! (PASS $name))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (is-diff? $res)
   (case $res
     (((Difference $_r $_d) True)
      ($_ False))))

; ---- Term construction helpers ---------------------------------------------
(= (z-of $n)
   (if (== $n 0) ("zZero")
       (if (> $n 0) ("zPos" (d-of $n)) ("zNeg" (d-of (- 0 $n))))))
(= (d-of $n)
   (if (== $n 0) ("Zero")
       (let $r (% $n 2) (if (== $r 0) ("Even" (d-of (/ $n 2))) ("Odd" (d-of (/ (- $n 1) 2)))))))
(= (n-term $n) ("Lit" ("Int" (z-of $n))))
(= (f-fin $sign $sig $exp) ("Lit" ("Float" ("fFinite" ($sign) (d-of $sig) (z-of $exp)))))
(= (f-lit $f) ("Lit" ("Float" $f)))
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (op0 $o) (expr (("Lit" ($o)))))
(= (op1 $o $a) (expr (("Lit" ($o)) $a)))
(= (op2 $o $a $b) (expr (("Lit" ($o)) $a $b)))

; ---- Part 1: Spaces & State backed by real CeTTa spaces --------------------
; Wire the open effect judgments of `SpacesLang` (and `ExchangedSpaces`) to
; real CeTTa spaces so step-by-step execution exercises real mutable spaces/states!
!(bind! &space-reg (new-space))
!(bind! &state-reg (new-space))
!(bind! &id-counter (new-space))
!(add-atom &id-counter (next-id 1))

(= (alloc-id)
   (let* (($n (once (match &id-counter (next-id $k) $k)))
          ($n1 (+ $n 1))
          ($_1 (remove-atom &id-counter (next-id $n)))
          ($_2 (add-atom &id-counter (next-id $n1))))
     $n))

; Helper: find or lazily create space/state cell by arbitrary `Term` name
(= (get-space-cell $name)
   (let $found (collapse (once (match &space-reg (sp $name $cell) $cell)))
     (if (== $found ())
         (let* (($cell (new-space)) ($_ (add-atom &space-reg (sp $name $cell)))) $cell)
         (car-atom $found))))
(= (get-state-cell $name) (once (match &state-reg (st $name $cell) $cell)))
(= (bind-state $name $init)
   (let* (($cell (new-space)) ($_1 (add-atom $cell (val $init))) ($_2 (add-atom &state-reg (st $name $cell)))) True))

!(let $suf (if (== (gslt:dialect) he) "-raw" "")
   (gslt:define &self
     (Beside 7
       (LCons (gslt:formatted "(= (SpacesLang:freshSpace{} (\"Nil\")) (let* (($id (alloc-id)) ($handle (\"Lit\" (fresh-space-handle $id))) ($s (new-space)) ($_ (add-atom &space-reg (sp $handle $s)))) $handle))" ($suf))
       (LCons (gslt:formatted "(= (SpacesLang:added{} $name $u) (let $_ (add-atom (get-space-cell $name) (atom-row $u)) True))" ($suf))
       (LCons (gslt:formatted "(= (SpacesLang:holds{} $name) (match (get-space-cell $name) (atom-row $u) $u))" ($suf))
       (LCons (gslt:formatted "(= (SpacesLang:removed{} $name $u) (let* (($cell (get-space-cell $name)) ($had (collapse (match $cell (atom-row $u) hit)))) (if (== $had ()) (\"False\") (let $_ (remove-atom $cell (atom-row $u)) (\"True\")))))" ($suf))
       (LCons (gslt:formatted "(= (SpacesLang:stateRead{} $name) (once (match (get-state-cell $name) (val $v) $v)))" ($suf))
       (LCons (gslt:formatted "(= (SpacesLang:stateChanged{} $name $v) (let* (($cell (get-state-cell $name)) ($_1 (collapse (match $cell (val $old) (remove-atom $cell (val $old))))) ($_2 (add-atom $cell (val $v)))) True))" ($suf))
       (LCons (gslt:formatted "(= (ExchangedSpaces:added{} $name $u) (let $_ (add-atom (get-space-cell $name) (atom-row $u)) True))" ($suf))
              LNil))))))))))

!(let* (($_sp (collapse (SpacesLang:value (op0 "NewSpace"))))
        (($sp-term) $_sp)
        ; 0. Fresh space identity isolation: pre-creating ordinary symbol `"&sp-1"`
        ;    must NEVER collide with subsequent `(new-space)` calls, and two
        ;    `(new-space)` calls must be distinct!
        ($_000a (check-eq space-precreate-sym-add (collapse (SpacesLang:value ("AddAtom" (sym "&sp-1") (sym "ordinary")))) (("True"))))
        (($sp-fresh1) (collapse (SpacesLang:value (op0 "NewSpace"))))
        (($sp-fresh2) (collapse (SpacesLang:value (op0 "NewSpace"))))
        ($_000b (check-eq space-fresh-distinct (== $sp-fresh1 $sp-fresh2) False))
        ($_000c (check-eq space-fresh1-empty (collapse (SpacesLang:value (op1 "GetAtoms" $sp-fresh1))) ()))
        ($_000d (check-eq space-fresh2-empty (collapse (SpacesLang:value (op1 "GetAtoms" $sp-fresh2))) ()))
        ($_000e (check-eq space-fresh1-add (collapse (SpacesLang:value ("AddAtom" $sp-fresh1 (sym "only-in-fresh1")))) (("True"))))
        ($_000f (check-eq space-sym-unaffected (collapse (SpacesLang:value (op1 "GetAtoms" (sym "&sp-1")))) ((sym "ordinary"))))
        ($_000g (check-eq space-fresh2-unaffected (collapse (SpacesLang:value (op1 "GetAtoms" $sp-fresh2))) ()))
        ; 1. `add-atom` stores `(+ 1 2)` UNEVALUATED and returns `True` (and arbitrary atoms name spaces!)
        ($raw-plus (op2 "Plus" (n-term 1) (n-term 2)))
        ($named-sp (expr ((sym "my") (sym "space"))))
        ($_00a (check-eq space-any-atom-add (collapse (SpacesLang:value ("AddAtom" $named-sp (n-term 17)))) (("True"))))
        ($_00b (check-eq space-any-atom-get (collapse (SpacesLang:value (op1 "GetAtoms" $named-sp))) ((n-term 17))))
        ($_01 (check-eq space-add-raw
                (collapse (SpacesLang:value ("AddAtom" $sp-term $raw-plus)))
                (("True"))))
        ($_02 (check-eq space-get-raw
                (collapse (SpacesLang:value (op1 "GetAtoms" $sp-term)))
                ($raw-plus)))
        ; 2. `remove-atom` removes `(+ 1 2)` -> `True`, second call -> `False`!
        ($_03 (check-eq space-rem-hit
                (collapse (SpacesLang:value ("RemoveAtom" $sp-term $raw-plus)))
                (("True"))))
        ($_04 (check-eq space-rem-miss
                (collapse (SpacesLang:value ("RemoveAtom" $sp-term $raw-plus)))
                (("False"))))
        ($_05 (check-eq space-empty-after-rem
                (collapse (SpacesLang:value (op1 "GetAtoms" $sp-term)))
                ()))
        ; 3. `(let $v (+ 1 2) (add-atom &sp (bound $v)))` substitutes bound `$v = 3`!
        ($_06 (check-eq space-add-with-bound
                (collapse (SpacesLang:value
                  ("Bind" $raw-plus
                    (binding:scope ("AddAtom" $sp-term (expr ((sym "bound") (idx 0))))))))
                (("True"))))
        ; 4. `add-reduct` evaluates `(+ 1 2)` to `3`!
        ($_07 (check-eq space-add-reduct
                (collapse (SpacesLang:value (op2 "AddReduct" $sp-term $raw-plus)))
                (("True"))))
        ($_08 (check-eq space-atoms-two
                (collapse (SpacesLang:value (op1 "GetAtoms" $sp-term)))
                ((expr ((sym "bound") (n-term 3))) (n-term 3))))
        ; 5. `match` via `Patterns.fits` matches `(bound $x)` and evaluates `(+ $x 10)` -> `13`!
        ($pat-bound ("Parts" ("MorePatterns" ("Is" (sym "bound")) ("MorePatterns" ("New") ("NoPatterns")))))
        ($body-add10 ("With" (binding:scope ("Now" (op2 "Plus" (idx 0) (n-term 10))))))
        ($_09 (check-eq space-match-fits
                (collapse (SpacesLang:value ("MatchSpace" $sp-term $pat-bound $body-add10)))
                ((n-term 13))))
        ; 6. Duplicate multiplicity: two adds -> two copies; one remove removes BOTH!
        ($dup-atom (expr ((sym "q") (n-term 1))))
        ($_10 (check-eq space-dup-add1 (collapse (SpacesLang:value ("AddAtom" $sp-term $dup-atom))) (("True"))))
        ($_11 (check-eq space-dup-add2 (collapse (SpacesLang:value ("AddAtom" $sp-term $dup-atom))) (("True"))))
        ($_12 (check-eq space-dup-match-count
                (collapse (SpacesLang:value ("MatchSpace" $sp-term ("Is" $dup-atom) ("Now" (n-term 99)))))
                ((n-term 99) (n-term 99))))
        ($_13 (check-eq space-dup-rem-all (collapse (SpacesLang:value ("RemoveAtom" $sp-term $dup-atom))) (("True"))))
        ($_14 (check-eq space-dup-gone
                (collapse (SpacesLang:value ("MatchSpace" $sp-term ("Is" $dup-atom) ("Now" (n-term 99)))))
                ()))
        ; 7. State (`get-state`, `change-state!`) bound externally by name (`&st`)!
        ($st-term (sym "&st"))
        ($_b  (bind-state $st-term (n-term 3)))
        ($_15 (check-eq state-get-init (collapse (SpacesLang:value (op1 "GetState" $st-term))) ((n-term 3))))
        ($_16 (check-eq state-change (collapse (SpacesLang:value (op2 "ChangeState" $st-term (op2 "Plus" (n-term 3) (n-term 4))))) (("True"))))
        ($_17 (check-eq state-get-after (collapse (SpacesLang:value (op1 "GetState" $st-term))) ((n-term 7))))
        ; 8. ExchangedSpaces flips `AddAtom` return from `True` to `False`!
        ($_18 (check-eq exchanged-space-add-false
                (collapse (ExchangedSpaces:value ("AddAtom" $sp-term $dup-atom)))
                (("False")))))
   (println! (PART_1_SPACES_AND_STATE_OK)))

; ---- Part 2: Sorting (`msort`) with open `nameLess` / `boolName` / `valName` ----
(= (val-spell $v)
   (case $v
     ((("Plus") "+")
      (("Minus") "-")
      (("Times") "*")
      (("Less") "<")
      (("Greater") ">")
      (("Equal") "==")
      (("MsortOp") "msort")
      ($_ (repr $v)))))

!(let $suf (if (== (gslt:dialect) he) "-raw" "")
   (gslt:define &self
     (Beside 4
       (LCons (gslt:formatted "(= (SortingLang:nameLess{} $a $b) (if (and (not (== $a $b)) (== (sort-atom ($a $b)) ($a $b))) True (empty)))" ($suf))
       (LCons (gslt:formatted "(= (SortingLang:boolName{} (\"False\")) \"false\")" ($suf))
       (LCons (gslt:formatted "(= (SortingLang:boolName{} (\"True\")) \"true\")" ($suf))
       (LCons (gslt:formatted "(= (SortingLang:valName{} $v) (val-spell $v))" ($suf))
              LNil)))))))

(= (srun $t) (collapse (SortingLang:value $t)))

!(let* (($_01 (check-eq msort-empty (srun (op1 "MsortOp" (expr ()))) ((expr ()))))
        ($_02 (check-eq msort-ints-dup
                (srun (op1 "MsortOp" (expr ((n-term 3) (n-term 1) (n-term 2) (n-term 1)))))
                ((expr ((n-term 1) (n-term 1) (n-term 2) (n-term 3))))))
        ($_03 (check-eq msort-neg-ints
                (srun (op1 "MsortOp" (expr ((n-term -5) (n-term 3) (n-term 0) (n-term -10) (n-term 2)))))
                ((expr ((n-term -10) (n-term -5) (n-term 0) (n-term 2) (n-term 3))))))
        ($_04 (check-eq msort-mixed-ranks
                (srun (op1 "MsortOp"
                  (expr ((sym "Z") (expr ()) (sym "a") (expr ((n-term 0) (n-term 9)))
                         (expr ((n-term 1))) (expr ((n-term 1) (n-term 2)))
                         ("False") ("True") (n-term 1)))))
                ((expr ((n-term 1) (expr ()) (sym "Z") (sym "a") ("False") ("True")
                        (expr ((n-term 0) (n-term 9))) (expr ((n-term 1))) (expr ((n-term 1) (n-term 2))))))))
        ($_04b (check-eq msort-operator-and-sym
                (srun (op1 "MsortOp" (expr ((sym "a") ("Lit" ("Plus"))))))
                ((expr (("Lit" ("Plus")) (sym "a"))))))
        ($_04c (check-eq msort-two-operators
                (srun (op1 "MsortOp" ("Quote" (expr (("Lit" ("Plus")) ("Lit" ("Plus")))))))
                ((expr (("Lit" ("Plus")) ("Lit" ("Plus")))))))
        ($_04d (check-eq msort-ops-and-bools
                (srun (op1 "MsortOp"
                  (expr ((sym "a") (n-term 1) ("Lit" ("Plus")) (expr ()) ("False") ("True")
                         ("Lit" ("Minus")) ("Lit" ("MsortOp"))))))
                ((expr ((n-term 1) (expr ()) ("Lit" ("Plus")) ("Lit" ("Minus")) (sym "a")
                        ("False") ("Lit" ("MsortOp")) ("True"))))))
        ($_04e (check-eq msort-equal-name-bool
                (srun (op1 "MsortOp" (expr ((sym "true") ("True")))))
                ((expr ((sym "true") ("True"))))))
        ($_05 (check-eq msort-nested-lex
                (srun (op1 "MsortOp"
                  (expr ((expr ((sym "b"))) (expr ((sym "a") (sym "c")))
                         (expr ((sym "a"))) (expr ((sym "a") (sym "b")))))))
                ((expr ((expr ((sym "a"))) (expr ((sym "a") (sym "b")))
                        (expr ((sym "a") (sym "c"))) (expr ((sym "b"))))))))
        ($_06 (check-eq exchanged-msort-desc
                (collapse (ExchangedSorting:value (op1 "MsortOp" (expr ((n-term 1) (n-term 3) (n-term 2))))))
                ((expr ((n-term 3) (n-term 2) (n-term 1)))))))
   (println! (PART_2_SORTING_OK)))

; ---- Part 3: Floats (exact IEEE 754 binary64 over BinArithText!) ------------
(= (frun $t) (collapse (FloatsLang:value $t)))

; Exact binary64 constants (verified against IEEE 754 double bit patterns):
;   0.5   = 2^52 * 2^-53
;   0.4   = 7205759403792794 * 2^-54
;   1.0   = 2^52 * 2^-52
;   1.4   = 6305039478318694 * 2^-52
;   1.5   = 6755399441055744 * 2^-52
;   2.0   = 2^52 * 2^-51
;   2.25  = 5066549580791808 * 2^-51
;   2.5   = 5629499534213120 * 2^-51
;   3.0   = 6755399441055744 * 2^-51
;   3.5   = 7881299347898368 * 2^-51
;   5.2   = 5854679515581645 * 2^-50
;   5.4   = 6079859496950170 * 2^-50
;   5.6   = 6305039478318694 * 2^-50
;   5.8   = 6530219459687219 * 2^-50
;   8.0   = 2^52 * 2^-49
;   1/3   = 6004799503160661 * 2^-54   (0.3333333333333333)
;   sqrt2 = 6369051672525773 * 2^-52   (1.4142135623730951)
;   3.9199999999999995 = 8827055269646173 * 2^-51  (`newtons_method.metta`!)
;   2^53  = 9007199254740992 = 2^52 * 2^1

!(let* (($f05    (f-fin "fPlus"  4503599627370496 -53))
        ($f04    (f-fin "fPlus"  7205759403792794 -54))
        ($f10    (f-fin "fPlus"  4503599627370496 -52))
        ($f14    (f-fin "fPlus"  6305039478318694 -52))
        ($f15    (f-fin "fPlus"  6755399441055744 -52))
        ($f20    (f-fin "fPlus"  4503599627370496 -51))
        ($f225   (f-fin "fPlus"  5066549580791808 -51))
        ($f25    (f-fin "fPlus"  5629499534213120 -51))
        ($fn25   (f-fin "fMinus" 5629499534213120 -51))
        ($f30    (f-fin "fPlus"  6755399441055744 -51))
        ($f35    (f-fin "fPlus"  7881299347898368 -51))
        ($fn35   (f-fin "fMinus" 7881299347898368 -51))
        ($fn12   (f-fin "fMinus" 5404319552844595 -52))
        ($fn17   (f-fin "fMinus" 7656119366529843 -52))
        ($f52    (f-fin "fPlus"  5854679515581645 -50))
        ($f54    (f-fin "fPlus"  6079859496950170 -50))
        ($f56    (f-fin "fPlus"  6305039478318694 -50))
        ($f58    (f-fin "fPlus"  6530219459687219 -50))
        ($f80    (f-fin "fPlus"  4503599627370496 -49))
        ($f1d3   (f-fin "fPlus"  6004799503160661 -54))
        ($fsqrt2 (f-fin "fPlus"  6369051672525773 -52))
        ($fnewt  (f-fin "fPlus"  8827055269646171 -51))
        ($f2p53  (f-fin "fPlus"  4503599627370496   1))
        ($f2m54  (f-fin "fPlus"  4503599627370496 -106))
        ($f2m100 (f-fin "fPlus"  4503599627370496 -152))
        ($fmax   (f-fin "fPlus"  9007199254740991 971))
        ($fzero  (f-lit ("fZero")))
        ($fnzero (f-lit ("fNegZero")))
        ($fpinf  (f-lit ("fPosInf")))
        ($fninf  (f-lit ("fNegInf")))
        ($fnan   (f-lit ("fNaN")))
        ; 1. Exact `newtons_method.metta` arithmetic bit-for-bit!
        ($_01 (check-eq float-newtons-step (frun (op2 "Plus" (op2 "Times" $f05 $f20) $f04)) ($f14)))
        ($_02 (check-eq float-newtons-energy
                (frun (op2 "Plus" (op2 "Times" $f14 $f14) (op2 "Times" $f14 $f14)))
                ($fnewt)))
        ; 2. Exact PeTTa `/` (Int on exact quotient, Float otherwise, empty on /0)
        ($_03 (check-eq float-div-exact-pos (frun (op2 "DivOp" (n-term 6) (n-term 2))) ((n-term 3))))
        ($_04 (check-eq float-div-exact-neg (frun (op2 "DivOp" (n-term -6) (n-term 2))) ((n-term -3))))
        ($_05 (check-eq float-div-half      (frun (op2 "DivOp" (n-term 7) (n-term 2))) ($f35)))
        ($_06 (check-eq float-div-nhalf     (frun (op2 "DivOp" (n-term -7) (n-term 2))) ($fn35)))
        ($_07 (check-eq float-div-fi        (frun (op2 "DivOp" $f30 (n-term 2))) ($f15)))
        ($_08 (check-eq float-div-1-3       (frun (op2 "DivOp" (n-term 1) (n-term 3))) ($f1d3)))
        ($_09 (check-eq float-div-zero-ii   (frun (op2 "DivOp" (n-term 1) (n-term 0))) ()))
        ($_10 (check-eq float-div-zero-ff   (frun (op2 "DivOp" $f10 $fzero)) ()))
        ($_11 (check-eq float-div-zero-00   (frun (op2 "DivOp" $fzero $fzero)) ()))
        ; 3. Mixed Int/Float `+`, `-`, `*`, comparisons, `min`/`max`/`min-atom`/`max-atom`
        ($_12 (check-eq float-plus-if  (frun (op2 "Plus"  (n-term 1) $f05)) ($f15)))
        ($_13 (check-eq float-minus-if (frun (op2 "Minus" (n-term 1) $f05)) ($f05)))
        ($_14 (check-eq float-times-if (frun (op2 "Times" (n-term 2) $f05)) ($f10)))
        ($_15 (check-eq float-lt-if    (frun (op2 "Less"  (n-term 1) $f15)) (("True"))))
        ($_16 (check-eq float-le-if-eq (frun (op2 "LessEq" (n-term 1) $f10)) (("True"))))
        ($_17 (check-eq float-ge-fi-eq (frun (op2 "GreaterEq" $f10 (n-term 1))) (("True"))))
        ($_18 (check-eq float-nan-lt   (frun (op2 "Less" $fnan $f10)) (("False"))))
        ($_19 (check-eq float-nan-le   (frun (op2 "LessEq" $fnan $f10)) (("False"))))
        ($_20 (check-eq float-min-if-keep-int   (frun (op2 "MinOp" (n-term 1) $f25)) ((n-term 1))))
        ($_21 (check-eq float-max-if-keep-float (frun (op2 "MaxOp" (n-term 1) $f25)) ($f25)))
        ($_22 (check-eq float-min-atom-mixed    (frun (op1 "MinAtom" (expr ((n-term 2) $f15 (n-term 3))))) ($f15)))
        ($_23 (check-eq float-max-atom-mixed    (frun (op1 "MaxAtom" (expr ((n-term 2) $f35 (n-term 3))))) ($f35)))
        ; 4. Mixed large-int vs float arithmetic order matches CeTTa `swi_compare`
        ;    (promotes int to double: 2^53+1 rounds to 2^53.0; 2^53+2 > 2^53.0),
        ;    while `min`/`max`/`==`/`!=`/`msort` stay exact via `zCmpF64`!
        ($_24 (check-eq float-large-int-gt    (frun (op2 "Greater" (n-term 9007199254740993) $f2p53)) (("False"))))
        ($_25 (check-eq float-large-int-le    (frun (op2 "LessEq"  (n-term 9007199254740993) $f2p53)) (("True"))))
        ($_25b (check-eq float-large-int-gtp2 (frun (op2 "Greater" (n-term 9007199254740994) $f2p53)) (("True"))))
        ($_26 (check-eq float-large-int-eq    (frun (op2 "LessEq"  (n-term 9007199254740992) $f2p53)) (("True"))))
        ($_26b (check-eq float-large-int-min  (frun (op2 "MinOp"   (n-term 9007199254740993) $f2p53)) ($f2p53)))
        ($_26c (check-eq float-large-int-max  (frun (op2 "MaxOp"   (n-term 9007199254740993) $f2p53)) ((n-term 9007199254740993))))
        ($_26d (check-eq float-max-tie-second (frun (op2 "MaxOp"   (n-term 1) $f10)) ($f10)))
        ($_26e (check-eq float-min-tie-first  (frun (op2 "MinOp"   (n-term 1) $f10)) ((n-term 1))))
        ($_26f (check-eq float-min-atom-tie   (frun (op1 "MinAtom" (expr ((n-term 1) $f10)))) ($f10)))
        ($_26g (check-eq float-max-atom-tie   (frun (op1 "MaxAtom" (expr ((n-term 1) $f10)))) ($f10)))
        ; 5. Rounding (`floor`, `ceil`, `trunc`, half-away `round`), `abs-math`, `sqrt-math`, `pow-math`, `isnan`/`isinf`
        ($_27 (check-eq float-floor-pos  (frun (op1 "FloorMath" $f58))  ((n-term 5))))
        ($_28 (check-eq float-floor-neg  (frun (op1 "FloorMath" $fn12)) ((n-term -2))))
        ($_29 (check-eq float-floor-int  (frun (op1 "FloorMath" (n-term 3))) ((n-term 3))))
        ($_30 (check-eq float-ceil-pos   (frun (op1 "CeilMath"  $f52))  ((n-term 6))))
        ($_31 (check-eq float-ceil-neg   (frun (op1 "CeilMath"  $fn17)) ((n-term -1))))
        ($_32 (check-eq float-trunc-pos  (frun (op1 "TruncMath" $f56))  ((n-term 5))))
        ($_33 (check-eq float-trunc-neg  (frun (op1 "TruncMath" $fn17)) ((n-term -1))))
        ($_34 (check-eq float-round-54   (frun (op1 "RoundMath" $f54))  ((n-term 5))))
        ($_35 (check-eq float-round-56   (frun (op1 "RoundMath" $f56))  ((n-term 6))))
        ($_36 (check-eq float-round-25   (frun (op1 "RoundMath" $f25))  ((n-term 3))))
        ($_37 (check-eq float-round-n25  (frun (op1 "RoundMath" $fn25)) ((n-term -3))))
        ($_38 (check-eq float-abs-neg    (frun (op1 "AbsMath"   $fn35)) ($f35)))
        ($_39 (check-eq float-abs-nzero  (frun (op1 "AbsMath"   $fnzero)) ($fzero)))
        ($_40 (check-eq float-sqrt-9     (frun (op1 "SqrtMath"  (n-term 9))) ($f30)))
        ($_41 (check-eq float-sqrt-225   (frun (op1 "SqrtMath"  $f225)) ($f15)))
        ($_42 (check-eq float-sqrt-2     (frun (op1 "SqrtMath"  (n-term 2))) ($fsqrt2)))
        ($_43 (check-eq float-sqrt-neg   (frun (op1 "SqrtMath"  (n-term -1))) ()))
        ($_44 (check-eq float-pow-2-n1   (frun (op2 "PowMath"   (n-term 2) (n-term -1))) ($f05)))
        ($_45 (check-eq float-pow-f2-3   (frun (op2 "PowMath"   $f20 (n-term 3))) ($f80)))
        ($_46 (check-eq float-pow-f2-n1  (frun (op2 "PowMath"   $f20 (n-term -1))) ($f05)))
        ($_47 (check-eq float-isnan-nan  (frun (op1 "IsNaNMath" $fnan))  (("True"))))
        ($_48 (check-eq float-isnan-0    (frun (op1 "IsNaNMath" $fzero)) (("False"))))
        ($_49 (check-eq float-isinf-inf  (frun (op1 "IsInfMath" $fpinf)) (("True"))))
        ($_50 (check-eq float-isinf-ninf (frun (op1 "IsInfMath" $fninf)) (("True"))))
        ($_51 (check-eq float-isinf-0    (frun (op1 "IsInfMath" $fzero)) (("False"))))
        ; 6. IEEE 754 round-to-nearest-even tie, large-gap clamp, and overflow!
        ($_52 (check-eq float-tie-even   (frun (op2 "Minus" $f10 $f2m54))  ($f10)))
        ($_53 (check-eq float-clamp-add  (frun (op2 "Plus"  $f10 $f2m100)) ($f10)))
        ($_54 (check-eq float-clamp-sub  (frun (op2 "Minus" $f10 $f2m100)) ($f10)))
        ($_55 (check-eq float-overflow   (frun (op2 "Times" $fmax $f20))   ($fpinf)))
        ; 7. ExchangedFloor flips `floor-math 5.2` from `5` to `6`!
        ($_56 (check-eq exchanged-floor-is-ceil
                (collapse (ExchangedFloor:value (op1 "FloorMath" $f52)))
                ((n-term 6))))
        ; 8. Mixed `Int`/`Float` `msort` (`-0.0 < 0.0 < 0 < 1.0 < 1 < 1.5 < 2.0 < 2`)!
        ($_57 (check-eq float-msort-ties
                (frun (op1 "MsortOp" (expr ((n-term 1) $f20 $f15 (n-term 2) (n-term 0) $fzero $fnzero $f10))))
                ((expr ($fnzero $fzero (n-term 0) $f10 (n-term 1) $f15 $f20 (n-term 2))))))
        ; 9. Deep numeric equality (`1 == 1.0`, `0 == -0.0`, `(1 2) == (1.0 2.0)`, `nan == nan`, `2^53+1 /= 2^53.0`)!
        ($_58 (check-eq numeq-1-10       (collapse (FloatsLang:numEq (n-term 1) $f10)) (("True"))))
        ($_59 (check-eq numeq-0-nzero    (collapse (FloatsLang:numEq (n-term 0) $fnzero)) (("True"))))
        ($_60 (check-eq numeq-0-0        (collapse (FloatsLang:numEq $fzero $fnzero)) (("True"))))
        ($_61 (check-eq numeq-nan-nan    (collapse (FloatsLang:numEq $fnan $fnan)) (("True"))))
        ($_62 (check-eq numeq-deep-expr  (collapse (FloatsLang:numEq (expr ((n-term 1) (n-term 2))) (expr ($f10 $f20)))) (("True"))))
        ($_63 (check-eq numeq-large-neq  (collapse (FloatsLang:numEq (n-term 9007199254740993) $f2p53)) (("False"))))
        ($_64 (check-eq numeq-large-eq   (collapse (FloatsLang:numEq (n-term 9007199254740992) $f2p53)) (("True"))))
        ; 10. Direct `==`, `!=`, and `sort-atom` through `FloatsLang:value` (zero overlap!)
        ($_65 (check-eq call-eq-1-10     (frun (op2 "Equal" (n-term 1) $f10)) (("True"))))
        ($_66 (check-eq call-neq-1-10    (frun (op2 "NotEqual" (n-term 1) $f10)) (("False"))))
        ($_67 (check-eq call-eq-large    (frun (op2 "Equal" (n-term 9007199254740993) $f2p53)) (("False"))))
        ($_68 (check-eq call-neq-large   (frun (op2 "NotEqual" (n-term 9007199254740993) $f2p53)) (("True"))))
        ($_69 (check-eq call-sort-float  (frun (op1 "SortAtomOp" (expr ((n-term 1) $f10 $f05)))) ((expr ($f05 $f10 (n-term 1))))))
        ($_70 (check-eq call-sort-nonl   (frun (op1 "SortAtomOp" (n-term 5))) ((expr ())))))
   (println! (PART_3_FLOATS_IEEE754_OK)))

; ---- Part 4: `basis:same-theory` separation on all three new modules --------
!(let* (($f  "tests/langdef/basis/Goal89Phase2Programs.module")
        ($sp (gslt:read-theory-in "langdef/basis/Spaces.module" "SpacesAndState" LNil))
        ($so (gslt:read-theory-in "langdef/basis/Sorting.module" "Sorting" LNil))
        ($fl (gslt:read-theory-in "langdef/basis/Floats.module" "Floats" LNil))
        ($esp (gslt:read-theory-in $f "ExchangedSpaces" LNil))
        ($eso (gslt:read-theory-in $f "ExchangedSorting" LNil))
        ($efl (gslt:read-theory-in $f "ExchangedFloor" LNil))
        ($_1 (check-eq same-spaces-self (basis:same-theory $sp $sp ("value" "call")) True))
        ($_2 (check-eq same-spaces-rejects-exchanged (is-diff? (basis:same-theory $esp $sp ("value"))) True))
        ($_3 (check-eq same-sorting-self (basis:same-theory $so $so ("call")) True))
        ($_4 (check-eq same-sorting-rejects-exchanged (is-diff? (basis:same-theory $eso $so ("call"))) True))
        ($_5 (check-eq same-floats-self (basis:same-theory $fl $fl ("call")) True))
        ($_6 (check-eq same-floats-rejects-exchanged (is-diff? (basis:same-theory $efl $fl ("call"))) True)))
   (println! (PART_4_SAME_THEORY_OK)))

!(println! (GOAL8_9_PHASE2_PASSED))
