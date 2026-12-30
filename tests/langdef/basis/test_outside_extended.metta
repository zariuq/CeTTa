; Verification of extended-profile `PeTTaExtended()` and `HostWithFloatsExtended()`
; (`BoundedStreamOf`: `collect`, `reify`, `select`/1, `select`/2) wired through
; `lib/gslt/petta/outside.metta`. Plain `PeTTa()` omits `BoundedStreamOf` and is
; tested separately in `test_outside.metta`.
!(import! &self "../../../lib/gslt/petta/outside.metta")
!(import! &self system)

!(bind! &epass (new-state 0))

(= (check-eq $name $got $expected)
   (if (== $got $expected)
       (let $_ (change-state! &epass (+ (get-state &epass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (prog-text)
   "(= (dbl $x) (+ $x $x))")

!(let* (($d (gslt:definition-of "langdef/basis/PeTTa.module" "PeTTaExtended" LNil))
        ($_1 (gslt:define &self (gslt:to-metta "language" petta "langdef/basis/PeTTa.module" "PeTTaExtended" LNil)))
        ($_2 (outside:use-program $d (prog-text)))
        ($_3 (gslt:define &self (gslt:asked-program $d (prog-text)))))
   True)

(= (ask $expr)
   (let $d (outside:definition)
     (collapse (outside:eval-question (parse (gslt:question $d (prog-text) $expr))))))

!(let* (($gen ("Superpose" ("Cons" (outside:to-def 1) ("Cons" (outside:to-def 2) ("Cons" (outside:to-def 3) ("Nil"))))))
        ($hfe (gslt:read-theory-in "langdef/basis/Host.module" "HostWithFloatsExtended" LNil))
        ($_01 (check-eq core-dbl (ask "(dbl 6)") ((Ok "12"))))
        ($_02 (check-eq host-ext-reads
                (case $hfe (((gslt:theory-document "HostWithFloatsExtended" $_a $_b) True) ($_ False)))
                True))
        ($_03 (check-eq bs-collect
                (let (("Expr" $ts)) (collapse (language:value ("Collect1" $gen)))
                  (sort-atom (outside:termlist-to-host $ts)))
                (1 2 3)))
        ($_04 (check-eq bs-reify
                (let (("Expr" $ts)) (collapse (language:value ("Reify1" $gen)))
                  (sort-atom (outside:termlist-to-host $ts)))
                (1 2 3)))
        ($_05 (check-eq bs-select1
                (collapse (language:value ("Select1" $gen)))
                ((outside:to-def 1))))
        ($_06 (check-eq bs-select0
                (collapse (language:value ("SelectN" (outside:to-def 0) ("Expr" ("Cons" ("Lit" ("DivOp")) ("Cons" (outside:to-def 1) ("Cons" (outside:to-def 0) ("Nil"))))))))
                (("Expr" ("Nil")))))
        ($_07 (check-eq bs-select2
                (collapse (language:value ("SelectN" (outside:to-def 2) $gen)))
                (("Expr" ("Cons" (outside:to-def 1) ("Cons" (outside:to-def 2) ("Nil")))))))
        ($_08 (check-eq bs-select-neg
                (let ($err) (collapse (language:value ("SelectN" (outside:to-def -1) ("Expr" ("Cons" ("Lit" ("DivOp")) ("Cons" (outside:to-def 1) ("Cons" (outside:to-def 0) ("Nil"))))))))
                  (outside:to-host $err))
                (quote (Error (select -1 (/ 1 0)) UnsignedIntegerIsExpected))))
        ($_09 (check-eq total-pass (get-state &epass) 8)))
   (println! (OUTSIDE_PETTA_EXTENDED_PASSED)))
