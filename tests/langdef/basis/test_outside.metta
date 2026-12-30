; Standalone unit test of `lib/gslt/petta/outside.metta` wired against the
; full compiled `langdef/basis/PeTTa.module` ("PeTTa"), exercising all 32 open
; outside judgments of PeTTa step by step.
!(import! &self "../../../lib/gslt/petta/outside.metta")
!(import! &self system)

!(bind! &opass (new-state 0))

(= (check-eq $name $got $expected)
   (if (== $got $expected)
       (let $_ (change-state! &opass (+ (get-state &opass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (check-alpha-res $name $got $tag $expected-form)
   (case $got
     (((($t $s))
       (if (and (== $t $tag) (=alpha (parse $s) $expected-form))
           (let $_ (change-state! &opass (+ (get-state &opass) 1))
             (println! (PASS $name)))
           (let $_ (println! (FAIL $name got $got expected (($tag $expected-form))))
             (system:exit 1))))
      ($_ (let $_ (println! (FAIL $name got $got expected (($tag $expected-form))))
            (system:exit 1))))))

(= (prog-text)
   "(: dbl (-> Number Number)) (= (dbl $x) (+ $x $x)) (= (fib $n) (if (< $n 2) $n (+ (fib (- $n 1)) (fib (- $n 2)))))")

!(let* (($d (gslt:definition-of "langdef/basis/PeTTa.module" "PeTTa" LNil))
        ($_1 (gslt:define &self (gslt:to-metta "language" petta "langdef/basis/PeTTa.module" "PeTTa" LNil)))
        ($_2 (outside:use-program $d (prog-text)))
        ($_3 (gslt:define &self (gslt:asked-program $d (prog-text))))
        ($_4 (outside:seed-self (: my-sym MyType)))
        ($_4b (outside:seed-self (: dup-sym DupType)))
        ($_4c (outside:seed-self (: dup-sym DupType)))
        ($_4d (outside:seed-self (: id-ty (-> $t $t))))
        ($_4e (outside:seed-self (: (tp a) MyType)))
        ($_4f (outside:seed-self (: (tp b) MyType)))
        ($_5 (outside:seed-self (fact alpha 10)))
        ($_6 (outside:bind-state &st (outside:to-def 42))))
   True)

(= (ask $expr)
   (let $d (outside:definition)
     (collapse (outside:eval-question (parse (gslt:question $d (prog-text) $expr))))))

; ---- Part 1: Arithmetic, floats, user functions, checked signatures ---------
!(let* (($_01 (check-eq arith-add      (ask "(+ 1 2)")       ((Ok "3"))))
        ($_02 (check-eq arith-div-flt  (ask "(/ 7 2)")       ((Ok "3.5"))))
        ($_03 (check-eq arith-flt-add  (ask "(+ 1.5 2.5)")   ((Ok "4.0"))))
        ($_04 (check-eq fn-dbl-ok      (ask "(dbl 6)")       ((Ok "12"))))
        ($_05 (check-eq fn-dbl-bad-ty  (ask "(dbl foo)")     ()))
        ($_06 (check-eq fn-fib-6       (ask "(fib 6)")       ((Ok "8")))))
   (println! (PART_1_CORE_OK)))

; ---- Part 2: Spaces, &self, add-atoms, new-space ----------------------------
!(let* (($_01 (check-eq self-match     (ask "(match &self (fact $k $v) ($k $v))") ((Ok "(alpha 10)"))))
        ($_02 (check-eq space-add-get  (ask "(progn (add-atom &s (p 1)) (add-atom &s (p 2)) (sort-atom (collapse (match &s (p $x) $x))))") ((Ok "(1 2)"))))
        ($_03 (check-eq space-rem-hit  (ask "(remove-atom &s (p 1))") ((Ok "true"))))
        ($_04 (check-eq space-rem-miss (ask "(remove-atom &s (p 9))") ((Ok "false"))))
        ($_05 (check-eq space-after    (ask "(collapse (get-atoms &s))") ((Ok "((p 2))"))))
        ($_06 (check-eq space-batch    (ask "(let $sp (new-space) (progn (add-atoms $sp ((a 1) (a 2))) (size-atom (collapse (get-atoms $sp)))))") ((Ok "2")))))
   (println! (PART_2_SPACES_OK)))

; ---- Part 3: Transactions & mutable state (spaces roll back, state persists) -
!(let* (($_01 (check-eq tx-commit-first (ask "(collapse (transaction (progn (add-atom &tx (ok 1)) (change-state! &st 99) (superpose (10 20)))))") ((Ok "(10)"))))
        ($_02 (check-eq state-after-ok  (ask "(get-state &st)") ((Ok "99"))))
        ($_03 (check-eq tx-abort-empty  (ask "(collapse (transaction (progn (add-atom &tx (rolled 2)) (change-state! &st 777) (empty))))") ((Ok "()"))))
        ($_04 (check-eq tx-space-rolled (ask "(collapse (get-atoms &tx))") ((Ok "((ok 1))"))))
        ($_05 (check-eq tx-state-nb     (ask "(get-state &st)") ((Ok "777")))))
   (println! (PART_3_TX_AND_STATE_OK)))

; ---- Part 4: Errors, stop, attempted (catch), and uncaught error reporting ---
!(let* (($_01 (check-alpha-res catch-div0     (ask "(catch (/ 1 0))") Ok (quote (Error (evaluation_error zero_divisor) (context (/ / 2) $u01)))))
        ($_02 (check-alpha-res catch-arith    (ask "(catch (+ 1 a))") Ok (quote (Error (type_error evaluable (/ a 0)) (context (/ + 3) $u02)))))
        ($_03 (check-alpha-res catch-multi    (ask "(sort-atom (collapse (catch (superpose (1 (/ 1 0) 2)))))") Ok (quote (1 (Error (evaluation_error zero_divisor) (context (/ / 2) $u03))))))
        ($_04 (check-alpha-res catch-st-undef (ask "(catch (get-state &missing))") Ok (quote (Error (existence_error variable &missing) (context (: system (/ nb_getval 2)) $u04)))))
        ($_05 (check-alpha-res catch-st-type  (ask "(catch (change-state! 5 ok))") Ok (quote (Error (type_error atom 5) (context (: system (/ nb_setval 2)) $u05)))))
        ($_06 (check-alpha-res uncaught-div0  (ask "(/ 1 0)") Stopped (quote (Error (evaluation_error zero_divisor) (context (/ / 2) $u06)))))
        ($_07 (check-eq catch-excess-p (ask "(catch (let $f + ($f 1 2 3)))") ((Ok "(Error (domain_error (function_input_arities + (2)) 3) none)"))))
        ($_08 (check-eq catch-excess-u (ask "(catch (dbl 1 2))") ((Ok "(Error (domain_error (function_input_arities dbl (1)) 2) none)"))))
        ($_09 (check-eq catch-excess-l (ask "(catch (let $f (|-> ($x) $x) ($f 1 2)))") ((Ok "(Error (domain_error (function_input_arities lambda_1 (1)) 2) none)"))))
        ($_10 (check-eq catch-rem-var  (ask "(let (Error $e $_c) (catch (remove-atom &self $u)) $e)") ((Ok "instantiation_error"))))
        ($_11 (check-eq catch-add-var  (ask "(let (Error $e $_c) (catch (add-atom &self $u)) $e)") ((Ok "instantiation_error")))))
   (println! (PART_4_ERRORS_OK)))

; ---- Part 5: Sorting, repr/text, eval, lambdas, types, unknowns, testing -----
!(let* (($_01 (check-eq sort-msort     (ask "(msort (3 1 2 1))") ((Ok "(1 1 2 3)"))))
        ($_02 (check-eq sort-dedup     (ask "(sort (3 1 2 1))") ((Ok "(1 2 3)"))))
        ($_03 (check-eq sort-mixed     (ask "(sort-atom (b a + True False 1))") ((Ok "(1 + a b false true)"))))
        ($_04 (check-eq text-repr      (ask "(repr a)") ((Ok "\"a\""))))
        ($_05 (check-eq text-repr2     (ask "(repr (repr a))") ((Ok "\"\\\"a\\\"\""))))
        ($_06 (check-eq text-repra     (ask "(repra (a 1))") ((Ok "[a,1]"))))
        ($_07 (check-eq text-concat    (ask "(atom_concat foo bar)") ((Ok "foobar"))))
        ($_08 (check-eq text-chars     (ask "(atom_chars foo)") ((Ok "(f o o)"))))
        ($_09 (check-eq text-parse     (ask "(parse \"(+ 1 2)\")") ((Ok "(+ 1 2)"))))
        ($_10 (check-eq eval-direct    (ask "(eval (+ 1 2))") ((Ok "3"))))
        ($_11 (check-eq eval-quoted    (ask "(let $x (quote (+ 1 2)) (eval $x))") ((Ok "3"))))
        ($_12 (check-eq eval-user-fn   (ask "(eval (dbl 5))") ((Ok "10"))))
        ($_13 (check-eq eval-if        (ask "(eval (if True 10 20))") ((Ok "10"))))
        ($_14 (check-eq lam-apply      (ask "((|-> ($x) (+ $x 1)) 5)") ((Ok "6"))))
        ($_15 (check-eq lam-eq-id      (ask "(let $f (|-> ($x) $x) (== $f $f))") ((Ok "true"))))
        ($_16 (check-eq lam-neq-two    (ask "(== (|-> ($x) $x) (|-> ($x) $x))") ((Ok "false"))))
        ($_17 (check-eq quant-foldall  (ask "(foldall + (superpose (1 2 3)) 0)") ((Ok "6"))))
        ($_18 (check-eq quant-forall   (ask "(forall (superpose (1 2 3)) (|-> ($x) (> $x 0)))") ((Ok "true"))))
        ($_19 (check-eq type-decl      (ask "(get-type my-sym)") ((Ok "MyType"))))
        ($_20 (check-eq type-num       (ask "(get-type 5)") ((Ok "Number"))))
        ($_21 (check-eq meta-reg       (ask "(get-metatype let)") ((Ok "Grounded"))))
        ($_22 (check-eq meta-user      (ask "(get-metatype dbl)") ((Ok "Grounded"))))
        ($_23 (check-eq meta-sym       (ask "(get-metatype my-sym)") ((Ok "Symbol"))))
        ($_24 (check-eq unk-isvar-t    (ask "(is-var $x)") ((Ok "true"))))
        ($_25 (check-eq unk-isvar-f    (ask "(is-var 5)") ((Ok "false"))))
        ($_26 (check-eq unk-alpha      (ask "(is-alpha-member (f 1) ((f $x)))") ((Ok "true"))))
        ($_27 (check-eq unk-clp-ground (ask "(#+ 3 4)") ((Ok "7"))))
        ($_28 (check-eq out-time       (ask "(> (current-time) 0)") ((Ok "true"))))
        ($_29 (check-eq out-test       (ask "(test (+ 1 2) 3)") ((Ok "true"))))
        ($_30 (check-eq out-assert     (ask "(assert True)") ((Ok "true"))))
        ($_31 (check-eq sym-empty      (ask "(let $e (atom_concat \"\" \"\") (get-metatype $e))") ((Ok "Symbol"))))
        ($_32 (check-eq sym-empty-cat  (ask "(let $e (atom_concat \"\" \"\") (atom_concat $e ok))") ((Ok "ok"))))
        ($_33 (check-eq sym-dollar     (ask "(repra (atom_concat \"$\" \"\"))") ((Ok "$"))))
        ($_34 (check-eq type-dedup     (ask "(collapse (get-type dup-sym))") ((Ok "(DupType)"))))
        ; Priority 2 PeTTa basis parity checks: strings in `sort-atom`, total
        ; `car-atom`/`cdr-atom`, `TypeOfVarOf` on unbound vars, and `TestingFormOf`.
        ($_35 (check-eq sort-strings   (ask "(sort-atom (\"b\" \"a\" 1 1.5 () a True False (1)))")
                                       ((Ok "(1 1.5 \"a\" \"b\" () a false true (1))"))))
        ($_36 (check-eq car-noncons-5  (ask "(car-atom 5)") ((Ok "()"))))
        ($_37 (check-eq cdr-noncons-5  (ask "(cdr-atom 5)") ((Ok "()"))))
        ($_38 (check-eq car-noncons-s  (ask "(car-atom foo)") ((Ok "()"))))
        ($_39 (check-eq cdr-noncons-s  (ask "(cdr-atom foo)") ((Ok "()"))))
        ($_40 (check-eq meta-var       (ask "(get-metatype $x)") ((Ok "Variable"))))
        ($_41 (check-eq type-var-isvar (ask "(let $t (get-type $x) (is-var $t))") ((Ok "true"))))
        ($_42 (check-eq testform-0
                (collapse (language:value ("TestForm" ("Empty") ("Expr" ("Nil")))))
                (("True"))))
        ($_43 (check-eq testform-1
                (collapse (language:value ("TestForm" ("Lit" ("Int" ("zPos" ("Odd" ("Zero"))))) ("Lit" ("Int" ("zPos" ("Odd" ("Zero"))))))))
                (("True"))))
        ($_44 (check-eq testform-2-multi
                (collapse (language:value
                  ("TestForm"
                    ("Superpose" ("Cons" ("Lit" ("Int" ("zPos" ("Odd" ("Zero")))))
                                  ("Cons" ("Lit" ("Int" ("zPos" ("Odd" ("Zero"))))) ("Nil"))))
                    ("Expr" ("Cons" ("Lit" ("Int" ("zPos" ("Odd" ("Zero")))))
                             ("Cons" ("Lit" ("Int" ("zPos" ("Odd" ("Zero"))))) ("Nil")))))))
                (("True"))))
        ($_45 (check-eq testcollect-many
                (collapse (language:testCollectVal
                  ("Cons" ("Lit" ("Int" ("zPos" ("Odd" ("Zero")))))
                   ("Cons" ("Lit" ("Int" ("zPos" ("Even" ("Odd" ("Zero")))))) ("Nil")))))
                (("Expr" ("Cons" ("Lit" ("Int" ("zPos" ("Odd" ("Zero")))))
                          ("Cons" ("Lit" ("Int" ("zPos" ("Even" ("Odd" ("Zero")))))) ("Nil")))))))
        ; Joined basis modules (`MathConsts`, `MathFuncs`, `LogicOps`, `HostRuntime`):
        ($_46 (check-eq mc-pi-gt-3     (ask "(> pi 3)") ((Ok "true"))))
        ($_47 (check-eq mc-min-pi-4    (ask "(min pi 4)") ((Ok "pi"))))
        ($_48 (check-alpha-res mc-div0 (ask "(catch (/ pi 0))") Ok (quote (Error (evaluation_error zero_divisor) (context (/ / 2) $u48)))))
        ($_49 (check-eq mc-isinf       (ask "(isinf-math inf)") ((Ok "true"))))
        ($_50 (check-eq mc-isnan       (ask "(isnan-math nan)") ((Ok "true"))))
        ($_51 (check-eq mf-exp-0       (ask "(exp 0)") ((Ok "1.0"))))
        ($_52 (check-eq mf-log-10-100  (ask "(log-math 10 100)") ((Ok "2.0"))))
        ($_53 (check-eq mf-sin-0       (ask "(sin-math 0)") ((Ok "0.0"))))
        ($_54 (check-alpha-res mf-ovf  (ask "(catch (exp 1000.0))") Ok (quote (Error (evaluation_error float_overflow) (context (/ exp 2) $u54)))))
        ($_55 (check-eq lo-implies-tf  (ask "(implies True False)") ((Ok "false"))))
        ($_56 (check-eq lo-implies-ft  (ask "(implies False True)") ((Ok "true"))))
        ($_57 (check-eq lo-unif-ok     (ask "(=? (f $x b) (f a $y))") ((Ok "true"))))
        ($_58 (check-eq lo-unif-no     (ask "(=? (f 1) (f 2))") ((Ok "false"))))
        ($_59 (check-eq lo-hash1-det   (ask "(== (term_hash (foo 1)) (term_hash (foo 1)))") ((Ok "true"))))
        ($_60 (check-eq hr-reduce      (ask "(reduce (quote (+ 1 2)))") ((Ok "3"))))
        ($_61 (check-eq hr-rand-int    (ask "(random-int 7 7)") ((Ok "7"))))
        ($_62 (check-eq hr-fmt-time    (ask "(format-time \"hello\")") ((Ok "hello"))))
        ; Space formatting, fresh variables on get-atoms, polymorphic types, and non-list/random error parity:
        ($_63 (check-eq new-space-fmt  (ask "(is-member (atom_concat \"(\" \"\") (atom_chars (new-space)))") ((Ok "true"))))
        ($_64 (check-eq holds-freshvar (ask "(let $s (new-space) (progn (add-atom $s (f $x)) (let (f $a) (get-atoms $s) (let (f $b) (get-atoms $s) (let True (= $a 1) (is-var $b))))))") ((Ok "true"))))
        ($_65 (check-eq type-poly-ok   (ask "(collapse (get-type (id-ty 42)))") ((Ok "(Number)"))))
        ($_66 (check-eq type-open-bind (ask "(sort-atom (collapse (let MyType (get-type (tp $x)) $x)))") ((Ok "(a b)"))))
        ($_67 (check-eq nonlist-size   (ask "(size-atom 5)") ((Ok "()"))))
        ($_68 (check-eq nonlist-uniq   (ask "(unique-atom 5)") ((Ok "()"))))
        ($_69 (check-eq nonlist-inter  (ask "(intersection-atom 5 (a))") ((Ok "()"))))
        ($_70 (check-eq nonlist-min    (ask "(min-atom 5)") ((Ok "()"))))
        ($_71 (check-eq nonlist-max    (ask "(max-atom 5)") ((Ok "()"))))
        ($_72 (check-eq empty-min      (ask "(collapse (min-atom ()))") ((Ok "()"))))
        ($_73 (check-alpha-res rf-err  (ask "(catch (random-float 0 \"s\"))") Ok (quote (Error (type_error evaluable "s") $u73))))
        ($_74 (check-alpha-res ri-err  (ask "(catch (random-int 0 \"s\"))") Ok (quote (Error (type_error integer "s") $u74))))
        ; Joined basis modules (`TypedSpaces`, `BindState`):
        ($_75 (check-eq ts-set-dedup   (ask "(let $s (new-space set) (progn (add-atom $s a) (add-atom $s b) (add-atom $s a) (space-len $s)))") ((Ok "2"))))
        ($_76 (check-eq ts-count-clear (ask "(let $s (new-space set) (progn (add-atom $s x) (remove-all-atoms $s) (count-atoms $s)))") ((Ok "0"))))
        ($_77 (check-eq ts-map-replace (ask "(let $m (new-space map replace) (progn (add-atom $m (k 1)) (add-atom $m (k 2)) (add-atom $m (j 3)) (space-len $m)))") ((Ok "2"))))
        ($_78 (check-eq ts-map-shape   (ask "(let $m (new-space map replace) (progn (add-atom $m (k 1)) (add-atom $m (j 2)) (space:map:shape $m)))") ((Ok "(MapShape 2)"))))
        ($_79 (check-eq ts-stack-pop   (ask "(let $st (new-space stack) (progn (add-atom $st 10) (add-atom $st 20) (space:stack:pop $st)))") ((Ok "20"))))
        ($_80 (check-eq ts-queue-peek  (ask "(let $q (new-space queue) (progn (add-atom $q 10) (add-atom $q 20) (space:queue:peek $q)))") ((Ok "10"))))
        ($_81 (check-eq ts-wrong-kind  (ask "(let $q (new-space queue) (car-atom (space:stack:pop $q)))") ((Ok "space:stack:pop"))))
        ($_82 (check-eq bs-bind-state  (ask "(let $_ (bind! &bs-test (new-state 42)) (get-state &bs-test))") ((Ok "42"))))
        ($_83 (check-eq bs-non-state   (ask "(collapse (bind! &bs-bad 99))") ((Ok "()"))))
        ($_84 (check-alpha-res bs-err  (ask "(catch (bind! 5 (new-state 1)))") Ok (quote (Error (type_error atom 5) (context (: system (/ nb_setval 2)) $u84)))))
        ; Unbound variable in expression head position (`quietly` `is-var` guard):
        ($_85 (check-eq unk-head-let   (ask "(let ($x (42 (if (== $x 2) 43 44))) (3 (42 $z)) (+ $x $z))") ((Ok "47"))))
        ($_86 (check-eq unk-head-alpha (ask "(is-alpha-member $x ($y $z $w))") ((Ok "true"))))
        ; Joined basis modules (`EvalInSpaceOf`, `GetTypeSpaceOf`; `BoundedStreamOf`
        ; lives in `PeTTaExtended` and stays inert data in plain `PeTTa`):
        ($_87 (let* (($sp (language:freshSpace ("Nil")))
                     ($_a (language:added $sp (outside:to-def (quote (= (dbl $x) (+ $x 100))))))
                     ($_b (language:added $sp (outside:to-def (quote (: dbl (-> Number Number))))))
                     ($_b2 (language:added $sp (outside:to-def (quote (: bar (-> Number String))))))
                     ($_c (language:added $sp (outside:to-def (quote (: tag MyTag))))))
                (progn
                  ; Ambient `(dbl 5)` is 10, but inside `$sp` `EvalC`/`EvalIn` yields 105!
                  (check-eq es-evalc-sp
                    (collapse (language:value ("EvalC" ("Expr" ("Cons" ("Lit" ("Symbol" "dbl")) ("Cons" (outside:to-def 5) ("Nil")))) ("Quote" $sp))))
                    ((outside:to-def 105)))
                  (check-eq es-evalin-sp
                    (collapse (language:value ("EvalIn" ("Expr" ("Cons" ("Lit" ("Symbol" "dbl")) ("Cons" (outside:to-def 5) ("Nil")))) ("Quote" $sp))))
                    ((outside:to-def 105)))
                  (check-eq es-evalc-self
                    (collapse (language:value ("EvalC" ("Expr" ("Cons" ("Lit" ("Symbol" "dbl")) ("Cons" (outside:to-def 5) ("Nil")))) ("Lit" ("Symbol" "&self")))))
                    ((outside:to-def 10)))
                  ; `GetTypeSpace`: well-typed arrow -> String, ill-typed -> (), direct decl -> MyTag, unknown -> %Undefined%
                  (check-eq es-gts-ok
                    (collapse (language:value ("GetTypeSpace" ("Quote" $sp) ("Expr" ("Cons" ("Lit" ("Symbol" "bar")) ("Cons" (outside:to-def 5) ("Nil")))))))
                    (("Lit" ("StringType"))))
                  (check-eq es-gts-bad
                    (collapse (language:value ("GetTypeSpace" ("Quote" $sp) ("Expr" ("Cons" ("Lit" ("Symbol" "bar")) ("Cons" (outside:to-def "bad") ("Nil")))))))
                    ())
                  (check-eq es-gts-decl
                    (collapse (language:value ("GetTypeSpace" ("Quote" $sp) ("Lit" ("Symbol" "tag")))))
                    (("Lit" ("Symbol" "MyTag"))))
                  (check-eq es-gts-undef
                    (collapse (language:value ("GetTypeSpace" ("Quote" $sp) ("Lit" ("Symbol" "ghost")))))
                    (("Lit" ("UndefType")))))))
        ; Negative control: plain `PeTTa` does NOT include `BoundedStreamOf`
        ; (`SelectN`, `Collect1`, `Reify1` have no `language:value` rules in plain `PeTTa`).
        ($_88 (check-eq plain-no-bounded
                (let $gen ("Superpose" ("Cons" (outside:to-def 1) ("Cons" (outside:to-def 2) ("Nil"))))
                  ((collapse (language:value ("SelectN" (outside:to-def 1) $gen)))
                   (collapse (language:value ("Collect1" $gen)))
                   (collapse (language:value ("Reify1" $gen)))))
                (() () ())))
        ($_89 (check-eq total-pass     (get-state &opass) 122)))
   (println! (OUTSIDE_PETTA_PASSED)))
