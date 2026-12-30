; Verification of `StreamOps.module` (`StreamOpsPeTTaOf` vs `StreamOpsHEOf`),
; covering both PeTTa's exact `superpose`-gated binary stream ops (where
; non-`superpose` `(union a b)` stays ordinary data `(union a b)`) and HE's
; unrestricted binary stream ops, plus exchanged-inference & `basis:same-theory`
; separation.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/StreamOpsPrograms.module" "StreamPeTTaLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/StreamOpsPrograms.module" "StreamHELang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/StreamOpsPrograms.module" "ExchangedStreamSub" LNil))

(= (check-bag $name $got $expected)
   (if (binding:same (sort-atom $got) (sort-atom $expected))
       (println! (PASS $name))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (println! (PASS $name))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (is-diff? $res)
   (case $res
     (((Difference $_r $_d) True)
      ($_ False))))

(= (sym $s) ("Lit" ("Symbol" $s)))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (sup $xs) ("Superpose" (tlist $xs)))
(= (suplit $xs) ("SupLit" (tlist $xs)))
(= (run-p $t) (collapse (StreamPeTTaLang:value $t)))
(= (run-h $t) (collapse (StreamHELang:value $t)))

!(let* (($a (sym "a")) ($b (sym "b")) ($c (sym "c")) ($d (sym "d"))
        ; ---- PeTTa stream semantics ----
        ($_01 (check-bag petta-unique-dups
                (run-p ("UniqueStream" (sup ($a $b $c $d $d))))
                ($a $b $c $d)))
        ($_02 (check-bag petta-unique-empty
                (run-p ("UniqueStream" ("Empty")))
                ()))
        ($_03 (check-bag petta-union-sup-lit
                (run-p ("UnionSup" (suplit ($a $b $b $c)) (suplit ($b $c $c $d))))
                ($a $b $b $c $b $c $c $d)))
        ($_04 (check-bag petta-union-sup-var
                (run-p ("UnionSup" ("SupVar" (expr ($a $b))) ("SupVar" (expr ($b $c)))))
                ($a $b $b $c)))
        ($_05 (check-bag petta-inter-sup
                (run-p ("IntersectionSup" (suplit ($a $b $c $c)) (suplit ($b $c $c $c $d))))
                ($b $c $c)))
        ($_06 (check-bag petta-sub-sup
                (run-p ("SubtractionSup" (suplit ($a $b $b $c)) (suplit ($b $c $c $d))))
                ($a $b)))
        ; Non-`superpose` `(union a b)` in PeTTa stays an ordinary data expression!
        ($_07 (check-eq petta-union-non-sup-is-data
                (run-p (expr ((sym "union") $a $b)))
                ((expr ((sym "union") $a $b)))))
        ; ---- HE stream semantics (unrestricted operands) ----
        ($_08 (check-bag he-union-any
                (run-h ("UnionStream" $a $b))
                ($a $b)))
        ($_09 (check-bag he-union-of-uniques
                (run-h ("UnionStream" ("UniqueStream" (sup ($a $a))) ("UniqueStream" (sup ($b $b)))))
                ($a $b)))
        ($_10 (check-bag he-sub-of-union
                (run-h ("SubtractionStream" ("UnionStream" $a (sup ($b $b))) (sup ($b))))
                ($a $b)))
        ; ---- Exchanged control & `basis:same-theory` separation ----
        ($_11 (check-bag exchanged-sub-flips
                (collapse (ExchangedStreamSub:value ("SubtractionSup" (suplit ($a $b $b $c)) (suplit ($b $c $c $d)))))
                ($c $d)))
        ($ref-p (gslt:read-theory-in "langdef/basis/StreamOps.module" "StreamOpsPeTTa" LNil))
        ($ref-h (gslt:read-theory-in "langdef/basis/StreamOps.module" "StreamOpsHE" LNil))
        ($ex    (gslt:read-theory-in "tests/langdef/basis/StreamOpsPrograms.module" "ExchangedStreamSub" LNil))
        ($_12 (check-eq same-petta-self (basis:same-theory $ref-p $ref-p ("value")) True))
        ($_13 (check-eq same-petta-vs-he (is-diff? (basis:same-theory $ref-p $ref-h ("value"))) True))
        ($_14 (check-eq same-petta-vs-exchanged (is-diff? (basis:same-theory $ex $ref-p ("value"))) True)))
   (println! (STREAM_OPS_PASSED)))
