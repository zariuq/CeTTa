; End-to-end unfolding & step-by-step verification of `TypeOf.module`
; (`get-type` and `get-metatype`) joined into `PeTTa.module` (`PeTTa` and
; `PeTTaWithIntegers`) and `Host.module` (`Host` and `HostWithFloats`):
;   1. Real `get-type` and `get-metatype` programs unfold byte-for-byte with
;      zero tax and match native CeTTa PeTTa across numbers, strings, truth
;      values, symbols, expressions, partials, and `== ... Expression`.
;   2. Step-by-step execution through `PeTTa.module` agrees with unfolded.
;   3. `PeTTaWithIntegers` (via `TypeOfCoreOf`) unfolds `get-type`/`get-metatype`
;      byte-for-byte too.
;   4. Exchanged control (`ExchangedTypeOf`) refuses native `get-type` on `$x`
;      and unfolds concrete `(get-type 5)` to its own `Bool` rule.
!(import! &self (library gslt_programs))
!(import! &self (library binding))
!(import! &self system)

!(bind! &tlangs (new-space))
!(bind! &tupass (new-state 0))
!(let $petta (gslt:definition-of "langdef/basis/PeTTa.module" "PeTTa" LNil)
   (add-atom &tlangs (lang petta $petta)))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &tupass (+ (get-state &tupass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (check-t-unfold $label $prog $call $expected)
   (match &tlangs (lang petta $def)
     (let* (($unfolded (gslt:unfolded-program $def $prog))
            ($text (gslt:metta-text $unfolded))
            ($_same (check-eq (unfold-text $label) $text $prog))
            ($reg (gslt:define &self $unfolded))
            ($_reg (check-eq (unfold-define $label) $reg defined))
            ($q (gslt:expression-in-metta $def $prog $call))
            ($ans (collapse (let $v (gslt:answers &self $q) (repr $v))))
            ($ref (collapse (let $p (parse $call) (let $v2 (evalc $p &self) (repr $v2)))))
            ($_ans (check-eq (unfold-val $label) (sort-atom $ans) (sort-atom $expected)))
            ($_nat (check-eq (unfold-vs-native $label) (sort-atom $ans) (sort-atom $ref))))
       True)))

; ---- Part 1: Real unfolded `get-type` and `get-metatype` programs -----------
!(check-t-unfold type-int
   "(= (ut-t1 $x) (get-type $x))"
   "(ut-t1 5)"
   ("Number"))
!(check-t-unfold type-float
   "(= (ut-t2 $x) (get-type $x))"
   "(ut-t2 3.5)"
   ("Number"))
!(check-t-unfold type-bool
   "(= (ut-t3 $x) (get-type $x))"
   "(ut-t3 True)"
   ("Bool"))
!(check-t-unfold type-plain-sym
   "(= (ut-t4 $x) (get-type $x))"
   "(ut-t4 plain)"
   ("%Undefined%"))
!(check-t-unfold type-empty-expr
   "(= (ut-t5 $x) (get-type $x))"
   "(ut-t5 ())"
   ("()"))
!(check-t-unfold type-plain-expr
   "(= (ut-t6 $x) (get-type $x))"
   "(ut-t6 (plain 5 True))"
   ("(%Undefined% Number Bool)"))
!(check-t-unfold meta-int
   "(= (ut-m1 $x) (get-metatype $x))"
   "(ut-m1 5)"
   ("Grounded"))
!(check-t-unfold meta-builtin
   "(= (ut-m2 $x) (get-metatype $x))"
   "(ut-m2 +)"
   ("Grounded"))
!(check-t-unfold meta-sym
   "(= (ut-m3 $x) (get-metatype $x))"
   "(ut-m3 plain)"
   ("Symbol"))
!(check-t-unfold meta-expr
   "(= (ut-m4 $x) (get-metatype $x))"
   "(ut-m4 (1 2))"
   ("Expression"))
!(check-t-unfold meta-partial-empty
   "(= (ut-m5 $x) (get-metatype (+ $x)))"
   "(ut-m5 1)"
   ())
!(check-t-unfold meta-cmp-expr
   "(= (ut-m6 $x) (if (== (get-metatype $x) Expression) yes no))"
   "(ut-m6 (a b))"
   ("yes"))
!(println! (PART_1_UNFOLDED_TYPE_OF_OK))

; ---- Part 2: Step-by-step agreement through `PeTTa.module` ------------------
!(let $compiled (gslt:to-metta "language" petta "langdef/basis/PeTTa.module" "PeTTa" LNil)
   (check-eq petta-step-define (gslt:define &self $compiled) defined))

(= (check-t-step $label $prog $call)
   (match &tlangs (lang petta $def)
     (let* (($asked-eqs (gslt:asked-program $def $prog))
            ($_reg (check-eq (step-define $label) (gslt:define &self $asked-eqs) defined))
            ($q-step (parse (gslt:question $def $prog $call)))
            ($steps (collapse (let $v (eval $q-step) (gslt:as-host-writes $v))))
            ($unfolded (gslt:unfolded-program $def $prog))
            ($_u (gslt:define &self $unfolded))
            ($q-fast (gslt:expression-in-metta $def $prog $call))
            ($fast (collapse (let $v2 (gslt:answers &self $q-fast) (repr $v2)))))
       (check-eq (step-vs-unfolded $label) (sort-atom $steps) (sort-atom $fast)))))

!(check-t-step step-type-int   "(= (st-t1 $x) (get-type $x))"     "(st-t1 5)")
!(check-t-step step-type-flt   "(= (st-t2 $x) (get-type $x))"     "(st-t2 3.5)")
!(check-t-step step-type-bool  "(= (st-t3 $x) (get-type $x))"     "(st-t3 False)")
!(check-t-step step-type-sym   "(= (st-t4 $x) (get-type $x))"     "(st-t4 plain)")
!(check-t-step step-type-expr  "(= (st-t5 $x) (get-type $x))"     "(st-t5 (plain 5 True))")
!(check-t-step step-meta-int   "(= (st-m1 $x) (get-metatype $x))" "(st-m1 5)")
!(check-t-step step-meta-plus  "(= (st-m2 $x) (get-metatype $x))" "(st-m2 +)")
!(check-t-step step-meta-sym   "(= (st-m3 $x) (get-metatype $x))" "(st-m3 plain)")
!(check-t-step step-meta-expr  "(= (st-m4 $x) (get-metatype $x))" "(st-m4 (1 2))")
!(println! (PART_2_STEP_VS_UNFOLDED_TYPE_OF_OK))

; ---- Part 3: `PeTTaWithIntegers` & `ExchangedTypeOf` control ----------------
!(let* (($int-def (gslt:definition-of "langdef/basis/PeTTa.module" "PeTTaWithIntegers" LNil))
        ($pi "(= (ut-int-t $x) (get-type $x))")
        ($ui (gslt:unfolded-program $int-def $pi))
        ($_1 (check-eq petta-int-unfolds-get-type (gslt:metta-text $ui) $pi))
        ($ex-def (gslt:definition-of "tests/langdef/basis/TypeOfPrograms.module" "ExchangedTypeOf" LNil))
        ($px-var "(= (ex-gt-v $x) (get-type $x))")
        ($ux-var (gslt:unfolded-program $ex-def $px-var))
        ($_2 (check-eq exchanged-type-var-refused
               (case $ux-var (((gslt:invalid $_why $_what) True) ($_ False)))
               True))
        ($px-lit "(= (ex-gt-lit) (get-type 5))")
        ($ux-lit (gslt:unfolded-program $ex-def $px-lit))
        ($_3 (check-eq exchanged-type-lit-unfolds-bool (gslt:metta-text $ux-lit) "(= (ex-gt-lit) Bool)"))
        ($_4 (check-eq exchanged-type-lit-define (gslt:define &self $ux-lit) defined))
        ($qx (gslt:expression-in-metta $ex-def $px-lit "(ex-gt-lit)"))
        ($ax (collapse (let $v (gslt:answers &self $qx) (repr $v))))
        ($_5 (check-eq exchanged-type-gives-bool $ax ("Bool")))
        ; Guard: 12*4 + 1 + 9*2 + 5 = 72 checks!
        ($_6 (check-eq total-unfolded-typeof-count (get-state &tupass) 72)))
   (println! (PART_3_EXCHANGED_AND_COUNT_OK)))

!(println! (UNFOLDED_TYPE_OF_PASSED))
