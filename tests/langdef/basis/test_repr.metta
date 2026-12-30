; Verification of `Repr.module` (`repr` open-port term formatting returning a
; distinct `Str` value), matching live PeTTa `repr` on integers, symbols,
; strings, nested `(repr (repr a))`, empty/nested expressions, and partial
; calls, plus exchanged-inference & `basis:same-theory` separation.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_programs))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/ReprPrograms.module" "ReprLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/ReprPrograms.module" "ExchangedRepr" LNil))

; Format `ReprLang` values preserving the `Str` vs `Symbol` distinction:
; `("Lit" ("Str" $s))` renders as a quoted string literal `(repr $s)`, while
; other terms delegate to `gslt:as-host-writes`.
(= (repr-format-term $x)
   (case $x
     ((("Lit" ("Str" $s)) (repr $s))
      (("Expr" $ts) (gslt:format "({})" (repr-format-list $ts)))
      ($_ (gslt:as-host-writes $x)))))
(= (repr-format-list ("Nil")) "")
(= (repr-format-list ("Cons" $h ("Nil"))) (repr-format-term $h))
(= (repr-format-list ("Cons" $h ("Cons" $h2 $t)))
   (gslt:format "{} {}" (repr-format-term $h) (repr-format-list ("Cons" $h2 $t))))

; Host adapter for the open `termRepr(Term) -> (StrText)` port.
!(let $suf (if (== (gslt:dialect) he) "-raw" "")
   (gslt:define &self
     (Beside 1
       (LCons (gslt:formatted "(= (ReprLang:termRepr{} $x) (repr-format-term $x))" ($suf)) LNil))))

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
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (str-term $s) ("Lit" ("Str" $s)))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (op1 $o $a) (expr (("Lit" ($o)) $a)))
(= (run $t) (collapse (ReprLang:value $t)))

!(let* (($nested (expr ((sym "A") (expr ((sym "B") (sym "C"))))))
        ($_01 (check-eq repr-int         (run (op1 "ReprOp" (n-term 42))) ((str-term "42"))))
        ($_02 (check-eq repr-sym         (run (op1 "ReprOp" (sym "a"))) ((str-term "a"))))
        ($_03 (check-eq repr-str         (run (op1 "ReprOp" (str-term "42"))) ((str-term (repr "42")))))
        ; Nested `(repr (repr a))` preserves string quotes (matching live PeTTa `(repr (repr a))`)!
        ($_04 (check-eq repr-nested-repr (run (op1 "ReprOp" (op1 "ReprOp" (sym "a")))) ((str-term (repr "a")))))
        ($_05 (check-eq repr-str-vs-sym  (binding:same (str-term "a") (sym "a")) False))
        ($_06 (check-eq repr-empty       (run (op1 "ReprOp" (expr ()))) ((str-term "()"))))
        ($_07 (check-eq repr-expr        (run (op1 "ReprOp" $nested)) ((str-term "(A (B C))"))))
        ($_08 (check-eq repr-partial     (run (op1 "ReprOp" (op1 "Plus" (n-term 1)))) ((str-term "(partial + (1))"))))
        ($_09 (check-eq exchanged-repr
                (collapse (ExchangedRepr:value (op1 "ReprOp" (expr ()))))
                ((expr ()))))
        ($ref (gslt:read-theory-in "langdef/basis/Repr.module" "Repr" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/ReprPrograms.module" "ExchangedRepr" LNil))
        ($_10 (check-eq same-repr-self (basis:same-theory $ref $ref ("call")) True))
        ($_11 (check-eq same-repr-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("call"))) True)))
   (println! (REPR_PASSED)))
