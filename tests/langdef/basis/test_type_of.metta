; Verification of `TypeOf.module` (`get-type` / `typeOf` and `get-metatype` /
; `metaType`) across numbers (Int & Float), strings, truth values, symbols with
; and without declarations, builtins & multi-arity user functions, registered
; special-form symbols, expressions (empty, plain, declared arrow head, bad
; arg, bad arity, `%Undefined%` param, `Atom` param, 0-ary arrow, overloads,
; recursive types, exact expression declarations), partial calls, lambdas,
; strict evaluation vs `quote`, and exchanged-inference + `basis:same-theory`.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/TypeOfPrograms.module" "TypeOfLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/TypeOfPrograms.module" "ExchangedTypeOf" LNil))

!(bind! &tpass (new-state 0))
!(bind! &lam-seq (new-state 0))
!(bind! &decls (new-space))
!(bind! &regs (new-space))

(= (fresh-lam!)
   (let* (($k (+ (get-state &lam-seq) 1))
          ($_ (change-state! &lam-seq $k)))
     (lam-id $k)))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &tpass (+ (get-state &tpass) 1))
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
(= (s-term $s) ("Lit" ("Str" $s)))
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (t-num)   ("Lit" ("NumberType")))
(= (t-str)   ("Lit" ("StringType")))
(= (t-bool)  ("Lit" ("BoolType")))
(= (t-undef) ("Lit" ("UndefType")))
(= (t-arr)   ("Lit" ("ArrowSym")))
(= (mt-gnd)  ("Lit" ("GroundedMT")))
(= (mt-sym)  ("Lit" ("SymbolMT")))
(= (mt-expr) ("Lit" ("ExprMT")))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (op1 $o $a) (expr (("Lit" ($o)) $a)))
(= (op2 $o $a $b) (expr (("Lit" ($o)) $a $b)))
(= (arrow $xs) (expr (cons (t-arr) $xs)))
(= (run $t) (collapse (TypeOfLang:value $t)))
(= (gtype $x) (run (op1 "GetType" $x)))
(= (gmeta $x) (run (op1 "GetMetaType" $x)))

; Wire open `declared`, `registered`, and `made` hooks plus sample user functions.
!(let $suf (if (== (gslt:dialect) he) "-raw" "")
   (gslt:define &self
     (Beside 8
       (LCons (gslt:formatted "(= (TypeOfLang:declared{} $x) (match &decls (decl $x $ty) $ty))" ($suf))
       (LCons (gslt:formatted "(= (TypeOfLang:registered{} $x) (match &regs (reg $x) True))" ($suf))
       (LCons (gslt:formatted "(= (TypeOfLang:made{} (\"Nil\")) (fresh-lam!))" ($suf))
       (LCons (gslt:formatted "(= (TypeOfLang:arity{} (\"Lit\" (\"Symbol\" \"myfn\"))) (\"Operand\" (\"Operand\" (\"NoMore\"))))" ($suf))
       (LCons (gslt:formatted "(= (TypeOfLang:arity{} (\"Lit\" (\"Symbol\" \"untypedfn\"))) (\"Operand\" (\"Operand\" (\"NoMore\"))))" ($suf))
       (LCons (gslt:formatted "(= (TypeOfLang:arity{} (\"Lit\" (\"Symbol\" \"poly\"))) (\"Operand\" (\"NoMore\")))" ($suf))
       (LCons (gslt:formatted "(= (TypeOfLang:arity{} (\"Lit\" (\"Symbol\" \"poly\"))) (\"Operand\" (\"Operand\" (\"Operand\" (\"NoMore\")))))" ($suf))
       (LCons (gslt:formatted "(= (TypeOfLang:call{} (\"Lit\" (\"Symbol\" \"myfn\")) (\"Cons\" (\"Quote\" $a) (\"Cons\" (\"Quote\" $b) (\"Nil\")))) $a)" ($suf))
              LNil)))))))))))

; Populate PeTTa registered special forms and space type declarations `(: x T)`.
(= (add-reg! $k) (add-atom &regs (reg $k)))
(= (add-decl! $k $v) (add-atom &decls (decl $k $v)))
!(let* (($_r1 (add-reg! (sym "let")))
        ($_r2 (add-reg! (sym "match")))
        ($_r3 (add-reg! (sym "eval")))
        ($_r4 (add-reg! (sym "myfn")))
        ($num   (t-num))
        ($str   (t-str))
        ($bool  (t-bool))
        ($undef (t-undef))
        ($atom  (sym "Atom"))
        ($lst   (sym "Lst"))
        ($f35   (f-fin "fPlus" 7881299347898368 -51))
        ($_01 (add-decl! (n-term 5) (sym "CustomFive")))
        ($_02 (add-decl! $f35 (sym "CustomFloat")))
        ($_03 (add-decl! (s-term "hi") (sym "CustomStr")))
        ($_04 (add-decl! ("True") (sym "CustomTrue")))
        ($_05 (add-decl! (sym "mytag") (sym "MyType")))
        ($_06 (add-decl! (sym "multi") (sym "A")))
        ($_07 (add-decl! (sym "multi") (sym "B")))
        ($_08 (add-decl! (sym "myfn") (arrow ($num $num $num))))
        ($_09 (add-decl! (sym "f") (arrow ($num $bool))))
        ($_10 (add-decl! (sym "h") (arrow ($undef $bool))))
        ($_11 (add-decl! (sym "q") (arrow ($atom $bool))))
        ($_12 (add-decl! (sym "c") (arrow ($bool))))
        ($_13 (add-decl! (sym "p") (arrow ($num $bool))))
        ($_14 (add-decl! (sym "p") (arrow ($str (sym "Int")))))
        ($_15 (add-decl! (sym "Cons") (arrow ($num $lst $lst))))
        ($_16 (add-decl! (sym "Nil") $lst))
        ($_17 (add-decl! (expr ((sym "box") (n-term 1))) (sym "BoxedOne")))
        ($_18 (add-decl! (expr ((sym "f") (n-term 7))) (sym "SpecialSeven"))))
   True)

; ---- Part 1: Intrinsic kinds (cut before `declared`) ------------------------
!(let* (($f35   (f-fin "fPlus" 7881299347898368 -51))
        ($num   (t-num))
        ($str   (t-str))
        ($bool  (t-bool))
        ($gnd   (mt-gnd))
        ($_01 (check-eq type-int-cut      (gtype (n-term 5)) ($num)))
        ($_02 (check-eq meta-int          (gmeta (n-term 5)) ($gnd)))
        ($_03 (check-eq type-float-cut    (gtype $f35) ($num)))
        ($_04 (check-eq meta-float        (gmeta $f35) ($gnd)))
        ($_05 (check-eq type-str-cut      (gtype (s-term "hi")) ($str)))
        ($_06 (check-eq meta-str          (gmeta (s-term "hi")) ($gnd)))
        ($_07 (check-eq type-true-cut     (gtype ("True")) ($bool)))
        ($_08 (check-eq type-false        (gtype ("False")) ($bool)))
        ($_09 (check-eq meta-true         (gmeta ("True")) ($gnd)))
        ($_10 (check-eq meta-false        (gmeta ("False")) ($gnd))))
   (println! (PART_1_INTRINSIC_KINDS_OK)))

; ---- Part 2: Symbols, functions, and registered special forms ---------------
!(let* (($num   (t-num))
        ($undef (t-undef))
        ($gnd   (mt-gnd))
        ($symt  (mt-sym))
        ($_01 (check-eq type-sym-undef    (gtype (sym "plain")) ($undef)))
        ($_02 (check-eq meta-sym-undef    (gmeta (sym "plain")) ($symt)))
        ($_03 (check-eq type-sym-decl     (gtype (sym "mytag")) ((sym "MyType"))))
        ($_04 (check-eq meta-sym-decl     (gmeta (sym "mytag")) ($symt)))
        ($_05 (check-eq type-sym-multi    (sort-atom (gtype (sym "multi"))) (sort-atom ((sym "A") (sym "B")))))
        ($_06 (check-eq meta-sym-multi    (gmeta (sym "multi")) ($symt)))
        ($_07 (check-eq type-builtin-plus (gtype ("Lit" ("Plus"))) ($undef)))
        ($_08 (check-eq meta-builtin-plus (gmeta ("Lit" ("Plus"))) ($gnd)))
        ($_09 (check-eq type-userfn       (gtype (sym "myfn")) ((arrow ($num $num $num)))))
        ; `myfn` has BOTH `arity` and `registered`: `once` ensures ONE `Grounded`!
        ($_10 (check-eq meta-userfn-once  (gmeta (sym "myfn")) ($gnd)))
        ($_11 (check-eq type-untypedfn    (gtype (sym "untypedfn")) ($undef)))
        ($_12 (check-eq meta-untypedfn    (gmeta (sym "untypedfn")) ($gnd)))
        ; `poly` has TWO `arity` clauses: `once` ensures ONE `Grounded`!
        ($_13 (check-eq meta-multi-arity  (gmeta (sym "poly")) ($gnd)))
        ($_14 (check-eq meta-spec-let     (gmeta (sym "let")) ($gnd)))
        ($_15 (check-eq meta-spec-match   (gmeta (sym "match")) ($gnd)))
        ($_16 (check-eq meta-spec-eval    (gmeta (sym "eval")) ($gnd)))
        ($_17 (check-eq meta-unreg-if     (gmeta (sym "if")) ($symt)))
        ($_18 (check-eq meta-unreg-coll   (gmeta (sym "collapse")) ($symt)))
        ($_19 (check-eq meta-self-sym     (gmeta (sym "&self")) ($symt))))
   (println! (PART_2_SYMBOLS_AND_FUNCTIONS_OK)))

; ---- Part 3: Expressions (arrow head, tuple fallback, exact declarations) ---
!(let* (($num   (t-num))
        ($str   (t-str))
        ($bool  (t-bool))
        ($undef (t-undef))
        ($atom  (sym "Atom"))
        ($lst   (sym "Lst"))
        ($exprt (mt-expr))
        ($_01 (check-eq type-empty-expr   (gtype (expr ())) ((expr ()))))
        ($_02 (check-eq meta-empty-expr   (gmeta (expr ())) ($exprt)))
        ($_03 (check-eq type-plain-expr
                (gtype (expr ((sym "plain") (n-term 5) (s-term "hi") ("True"))))
                ((expr ($undef $num $str $bool)))))
        ($_04 (check-eq meta-plain-expr
                (gmeta (expr ((sym "plain") (n-term 5))))
                ($exprt)))
        ($_05 (check-eq type-decl-head-ok
                (gtype (expr ((sym "f") (n-term 5))))
                ($bool)))
        ($_06 (check-eq type-decl-head-bad-arg
                (gtype (expr ((sym "f") (s-term "no"))))
                ((expr ((arrow ($num $bool)) $str)))))
        ($_07 (check-eq type-decl-head-bad-arity
                (gtype (expr ((sym "f") (n-term 5) (n-term 6))))
                ((expr ((arrow ($num $bool)) $num $num)))))
        ($_08 (check-eq type-undef-param-plain
                (gtype (expr ((sym "h") (sym "plain"))))
                ($bool)))
        ($_09 (check-eq type-undef-param-num
                (gtype (expr ((sym "h") (n-term 5))))
                ($bool)))
        ($_10 (check-eq type-atom-param-is-tuple
                (gtype (expr ((sym "q") (n-term 5))))
                ((expr ((arrow ($atom $bool)) $num)))))
        ($_11 (check-eq type-zero-ary-arrow
                (gtype (expr ((sym "c"))))
                ($bool)))
        ($_12 (check-eq type-overload-num
                (gtype (expr ((sym "p") (n-term 5))))
                ($bool)))
        ($_13 (check-eq type-overload-str
                (gtype (expr ((sym "p") (s-term "s"))))
                ((sym "Int"))))
        ($_14 (check-eq type-overload-miss-cartesian
                (sort-atom (gtype (expr ((sym "p") ("True")))))
                (sort-atom ((expr ((arrow ($num $bool)) $bool))
                            (expr ((arrow ($str (sym "Int"))) $bool))))))
        ($_15 (check-eq type-recursive-ok
                (gtype (expr ((sym "Cons") (n-term 1) (expr ((sym "Cons") (n-term 2) (sym "Nil"))))))
                ($lst)))
        ($_16 (check-eq type-recursive-miss
                (gtype (expr ((sym "Cons") (sym "plain") (sym "Nil"))))
                ((expr ((arrow ($num $lst $lst)) $undef $lst)))))
        ($_17 (check-eq type-exact-expr-plus-tuple
                (sort-atom (gtype (expr ((sym "box") (n-term 1)))))
                (sort-atom ((expr ($undef $num)) (sym "BoxedOne")))))
        ($_18 (check-eq type-exact-expr-miss
                (gtype (expr ((sym "box") (n-term 2))))
                ((expr ($undef $num)))))
        ($_19 (check-eq type-head-and-exact-both
                (sort-atom (gtype (expr ((sym "f") (n-term 7)))))
                (sort-atom ($bool (sym "SpecialSeven"))))))
   (println! (PART_3_EXPRESSIONS_OK)))

; ---- Part 4: Partial calls, lambdas, strict eval vs quote, empty ------------
!(let* (($num   (t-num))
        ($undef (t-undef))
        ($gnd   (mt-gnd))
        ($a0    ("NoMore"))
        ($a1    ("Operand" ("NoMore")))
        ($a2    ("Operand" ("Operand" ("NoMore"))))
        ($lam0  ("Lambda" $a0 ("LamNow" (n-term 1))))
        ($lam1  ("Lambda" $a1 ("LamBind" (binding:scope ("LamNow" (op2 "Plus" (idx 0) (n-term 1)))))))
        ($lam2  ("Lambda" $a2 ("LamBind" (binding:scope ("LamBind" (binding:scope ("LamNow" (op2 "Plus" (idx 1) (idx 0)))))))))
        ($_01 (check-eq type-partial-builtin (gtype (op1 "Plus" (n-term 1))) ($undef)))
        ($_02 (check-eq meta-partial-builtin (gmeta (op1 "Plus" (n-term 1))) ()))
        ($_03 (check-eq type-partial-userfn  (gtype (expr ((sym "myfn") (n-term 1)))) ($undef)))
        ($_04 (check-eq meta-partial-userfn  (gmeta (expr ((sym "myfn") (n-term 1)))) ()))
        ($_05 (check-eq type-partial-lambda  (gtype (expr ($lam2 (n-term 1)))) ($undef)))
        ($_06 (check-eq meta-partial-lambda  (gmeta (expr ($lam2 (n-term 1)))) ()))
        ($_07 (check-eq type-lambda-0        (gtype $lam0) ($undef)))
        ($_08 (check-eq meta-lambda-0        (gmeta $lam0) ($gnd)))
        ($_09 (check-eq type-lambda-1        (gtype $lam1) ($undef)))
        ($_10 (check-eq meta-lambda-1        (gmeta $lam1) ($gnd)))
        ($_11 (check-eq type-strict-eval     (gtype (op2 "Plus" (n-term 1) (n-term 2))) ($num)))
        ($_12 (check-eq type-quoted-call
                (gtype ("Data" (op2 "Plus" (n-term 1) (n-term 2))))
                ((expr ($undef $num $num)))))
        ($_13 (check-eq type-empty-arg       (gtype ("Empty")) ()))
        ($_14 (check-eq meta-empty-arg       (gmeta ("Empty")) ())))
   (println! (PART_4_PARTIALS_LAMBDAS_AND_EVAL_OK)))

; ---- Part 5: Exchanged control & `basis:same-theory` separation -------------
!(let* (($ref (gslt:read-theory-in "langdef/basis/TypeOf.module" "TypeOf" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/TypeOfPrograms.module" "ExchangedTypeOf" LNil))
        ($_1 (check-eq exchanged-type-int
               (collapse (ExchangedTypeOf:value (op1 "GetType" (n-term 5))))
               ((t-bool))))
        ($_2 (check-eq exchanged-meta-true
               (collapse (ExchangedTypeOf:value (op1 "GetMetaType" ("True"))))
               ((mt-sym))))
        ($_3 (check-eq same-typeof-self (basis:same-theory $ref $ref ("call")) True))
        ($_4 (check-eq same-typeof-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("call"))) True))
        ; Guard against silent `(empty)`: 10 + 19 + 19 + 14 + 4 = 66 checks!
        ($_5 (check-eq total-typeof-pass-count (get-state &tpass) 66)))
   (println! (PART_5_EXCHANGED_AND_COUNT_OK)))

!(println! (TYPE_OF_PASSED))
