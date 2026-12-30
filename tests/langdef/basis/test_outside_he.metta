; Standalone verification of `lib/gslt/petta/outside_he.metta` wired against
; the compiled `langdef/basis/HE.module` ("HE"), covering all 15 open outside
; judgments of HE (error tags, formatted error messages, type tags, spaces,
; first-class state handles, `unify`, `declared`, `get-type`/`get-metatype`,
; checked calls, `repr`, `println!`, and unknowns).
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self "../../../lib/gslt/petta/outside_he.metta")
!(import! &self (library binding))
!(import! &self system)

!(bind! &ohepass (new-state 0))

(= (check-eq $name $got $expected)
   (if (== $got $expected)
       (let $_ (change-state! &ohepass (+ (get-state &ohepass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (prog-text)
   "(: dbl (-> Number Number)) (= (dbl $x) (+ $x $x)) (: mk (-> Symbol Foo)) (= (only-one 1) hit) (: only-one (-> Number Symbol)) (: Nil (List $a)) (: Cons (-> $a (List $a) (List $a)))")

!(let* (($d (gslt:definition-of "langdef/basis/HE.module" "HE" LNil))
        ($_1 (gslt:define &self (gslt:to-metta "language" petta "langdef/basis/HE.module" "HE" LNil)))
        ($_2 (outside:use-program $d (prog-text)))
        ($_3 (gslt:define &self (gslt:asked-program $d (prog-text))))
        ($_4 (outside:seed-self (: dbl (-> Number Number))))
        ($_5 (outside:seed-self (: mk (-> Symbol Foo))))
        ($_6 (outside:seed-self (: only-one (-> Number Symbol))))
        ($_7 (outside:seed-self (fact alpha 10)))
        ($_8 (outside:seed-self (: Nil (List $a))))
        ($_9 (outside:seed-self (: Cons (-> $a (List $a) (List $a))))))
   True)

(= (ask-he $expr)
   (let* (($d (outside:definition))
          ($p (parse (gslt:question $d (prog-text) $expr))))
     (outside:he-format-list (collapse (eval $p)))))

; ---- Part 1: HE arithmetic, errors, and keeping -----------------------------
!(let* (($_01 (check-eq he-add          (ask-he "(+ 1 2)")            ("3")))
        ($_02 (check-eq he-div0         (ask-he "(/ 1 0)")            ("(Error (/ 1 0) DivisionByZero)")))
        ($_03 (check-eq he-bad-arg      (ask-he "(+ \"s\" 1)")        ("(Error (+ \"s\" 1) (BadArgType 1 Number String))")))
        ($_04 (check-eq he-kept-sym     (ask-he "(+ x 1)")            ("(+ x 1)")))
        ($_05 (check-eq he-wrong-arity  (ask-he "(+ 1)")              ("(Error (+ 1) IncorrectNumberOfArguments)")))
        ($_06 (check-eq he-if-bad       (ask-he "(if 5 a b)")         ("(Error (if 5 a b) (BadArgType 1 Bool Number))")))
        ($_07 (check-eq he-if-kept      (ask-he "(if x a b)")         ("(if x a b)"))))
   (println! (PART_1_HE_CORE_OK)))

; ---- Part 2: HE lists and formatted error messages --------------------------
!(let* (($_01 (check-eq he-car-empty    (ask-he "(car-atom ())")      ("(Error (car-atom ()) \"car-atom expects a non-empty expression as an argument\")")))
        ($_02 (check-eq he-cons-bad     (ask-he "(cons-atom a b)")    ("(Error (cons-atom a b) expected: (cons-atom <head> (: <tail> Expression)), found: (cons-atom a b))")))
        ($_03 (check-eq he-decons-empty (ask-he "(decons-atom ())")   ("(Error (decons-atom ()) expected: (decons-atom (: <expr> Expression)), found: (decons-atom ()))")))
        ($_04 (check-eq he-min-bad      (ask-he "(min-atom (a))")     ("(Error (min-atom (a)) Only numbers are allowed in expression: (a))")))
        ($_05 (check-eq he-cons-ok      (ask-he "(cons-atom (+ 1 2) (b))") ("((+ 1 2) b)")))
        ($_06 (check-eq he-car-eval     (ask-he "(car-atom ((+ 1 2) b))")  ("3")))
        ($_07 (check-eq he-car-5-bad    (ask-he "(car-atom 5)")            ("(Error (car-atom 5) (BadArgType 1 Expression Number))")))
        ($_08 (check-eq he-cdr-5-bad    (ask-he "(cdr-atom 5)")            ("(Error (cdr-atom 5) (BadArgType 1 Expression Number))"))))
   (println! (PART_2_HE_LISTS_OK)))

; ---- Part 3: HE declared types (`HETypes`) & `get-type`/`get-metatype` ------
!(let* (($_01 (check-eq he-dbl-ok       (ask-he "(dbl 6)")            ("12")))
        ($_02 (check-eq he-dbl-bad      (ask-he "(dbl \"s\")")        ("(Error (dbl \"s\") (BadArgType 1 Number String))")))
        ($_03 (check-eq he-dbl-arity    (ask-he "(dbl 1 2)")          ("(Error (dbl 1 2) IncorrectNumberOfArguments)")))
        ($_04 (check-eq he-only-one-ok  (ask-he "(only-one 1)")       ("hit")))
        ($_05 (check-eq he-only-one-kp  (ask-he "(only-one 2)")       ("(only-one 2)")))
        ($_06 (check-eq he-mk-ok        (ask-he "(mk a)")             ("(mk a)")))
        ($_07 (check-eq he-mk-bad       (ask-he "(mk 5)")             ("(Error (mk 5) (BadArgType 1 Symbol Number))")))
        ($_08 (check-eq he-gettype-5    (ask-he "(get-type 5)")       ("Number")))
        ($_09 (check-eq he-gettype-nil  (ask-he "(get-type ())")      ("%Undefined%")))
        ($_10 (check-eq he-gettype-q    (ask-he "(get-type (quote 5))") ("Atom")))
        ($_11 (check-eq he-meta-5       (ask-he "(get-metatype 5)")   ("Grounded")))
        ($_12 (check-eq he-meta-sym     (ask-he "(get-metatype foo)") ("Symbol")))
        ($_13 (check-eq he-poly-ok      (ask-he "(Cons 1 (Cons 2 Nil))") ("(Cons 1 (Cons 2 Nil))")))
        ($_14 (check-eq he-poly-bad     (ask-he "(Cons 2 (Cons \"s\" Nil))") ("(Error (Cons 2 (Cons \"s\" Nil)) (BadArgType 2 (List Number) (List String)))"))))
   (println! (PART_3_HE_TYPES_OK)))

; ---- Part 4: HE spaces, first-class state, `unify`, `repr`, `quote` ---------
!(let* (($_01 (check-eq he-self-match   (ask-he "(match &self (fact $k $v) ($k $v))") ("(alpha 10)")))
        ($_02 (check-eq he-add-unit     (ask-he "(add-atom &s (p 1))") ("()")))
        ($_03 (check-eq he-unify-space
                (outside:he-format-list
                  (collapse (language:value-normal
                    ("UnifyForm" ("Lit" ("Symbol" "&s"))
                      ("Parts" ("MorePatterns" ("Is" ("Lit" ("Symbol" "p"))) ("MorePatterns" ("New") ("NoPatterns"))))
                      ("With" (binding:scope ("Now" (idx 0))))
                      ("Lit" ("Symbol" "miss"))))))
                ("1")))
        ($_04 (check-eq he-rem-unit     (ask-he "(remove-atom &s (p 1))") ("()")))
        ($_05 (check-eq he-unify-miss
                (outside:he-format-list
                  (collapse (language:value-normal
                    ("UnifyForm" ("Lit" ("Symbol" "&s"))
                      ("Parts" ("MorePatterns" ("Is" ("Lit" ("Symbol" "p"))) ("MorePatterns" ("New") ("NoPatterns"))))
                      ("With" (binding:scope ("Now" (idx 0))))
                      ("Lit" ("Symbol" "miss"))))))
                ("miss")))
        ($_06 (check-eq he-unify-term
                (outside:he-format-list
                  (collapse (language:value-normal
                    ("UnifyForm"
                      ("Expr" ("Cons" ("Lit" ("Symbol" "pair"))
                        ("Cons" ("Lit" ("Int" ("zPos" ("Odd" ("Zero")))))
                        ("Cons" ("Lit" ("Int" ("zPos" ("Even" ("Odd" ("Zero")))))) ("Nil")))))
                      ("Parts" ("MorePatterns" ("Is" ("Lit" ("Symbol" "pair")))
                        ("MorePatterns" ("New") ("MorePatterns" ("New") ("NoPatterns")))))
                      ("With" (binding:scope ("With" (binding:scope ("Now"
                        ("Expr" ("Cons" ("Lit" ("Plus")) ("Cons" (idx 1) ("Cons" (idx 0) ("Nil"))))))))))
                      ("Lit" ("Symbol" "no"))))))
                ("3")))
        ($_07 (check-eq he-state-flow   (ask-he "(let $st (new-state 10) (let $st2 (change-state! $st 42) (get-state $st2)))") ("42")))
        ($_07b (check-eq he-state-fmt   (ask-he "(new-state 10)") ("(State 10)")))
        ($_07c (check-eq he-state-ty    (ask-he "(let $st (new-state 10) (get-type $st))") ("(StateMonad Number)")))
        ($_08 (check-eq he-repr         (ask-he "(repr (a 1))") ("\"(a 1)\"")))
        ($_09 (check-eq he-quote-kept   (ask-he "(quote (+ 1 2))") ("(quote (+ 1 2))")))
        ($_10 (check-eq he-unquote-eval (ask-he "(unquote (quote (+ 1 2)))") ("3"))))
   (println! (PART_4_HE_SPACES_STATE_OK)))

; Top-level count guard (outside `let*` so an empty branch cannot skip it): 7 + 8 + 14 + 12 = 41 checks!
!(check-eq total-ohe-pass (get-state &ohepass) 41)
!(println! (OUTSIDE_HE_PASSED))
