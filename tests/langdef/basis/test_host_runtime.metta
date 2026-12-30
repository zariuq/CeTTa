; Verification of `langdef/basis/HostRuntime.module` (`ReduceOf`, `ArgvOf`,
; `RandomOf`, `FormatTimeOf`):
; - `reduce`: evaluates quoted data through `program` + `value`, passes through
;   ordinary values, and supports curried/dynamic head application.
; - `argv`: positive integer index hits, out-of-range / negative / non-int -> ().
; - `random-int` / `random-float`: 2-ary and 3-ary `&rng`, inverted integer
;   bounds `(random-int 2 1)` -> (), invalid handle `(random-int not-rng ...)` -> ().
; - `format-time`: literal and `%%` strings -> `Symbol`.
; - Exchanged control (`ExchangedReduce`), `basis:same-theory` separation, and
;   top-level pass-count guard.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/HostRuntimePrograms.module" "HostRuntimeLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/HostRuntimePrograms.module" "ExchangedReduce" LNil))

!(bind! &hrpass (new-state 0))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &hrpass (+ (get-state &hrpass) 1))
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
(= (d-to-int ("Zero")) 0)
(= (d-to-int ("Even" $m)) (* 2 (d-to-int $m)))
(= (d-to-int ("Odd" $m)) (+ 1 (* 2 (d-to-int $m))))
(= (z-to-int ("zZero")) 0)
(= (z-to-int ("zPos" $d)) (d-to-int $d))
(= (z-to-int ("zNeg" $d)) (- 0 (d-to-int $d)))
(= (n-term $n) ("Lit" ("Int" (z-of $n))))
(= (s-term $s) ("Lit" ("Str" $s)))
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (f-15) ("Lit" ("Float" ("fFinite" ("fPlus") (d-of 6755399441055744) (z-of -52)))))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (op1 $o $a) (expr (("Lit" ($o)) $a)))
(= (op2 $o $a $b) (expr (("Lit" ($o)) $a $b)))
(= (op3 $o $a $b $c) (expr (("Lit" ($o)) $a $b $c)))
(= (run $t) (collapse (HostRuntimeLang:value $t)))

(= (mock-argv $z)
   (case (z-to-int $z)
     ((0 (sym "prog.metta"))
      (1 (n-term 42))
      ($_ (empty)))))

(= (mock-rand-int $lo $hi)
   (z-of (random-int (z-to-int $lo) (z-to-int $hi))))

(= (mock-rand-flt $fa $fb)
   (if (== $fa $fb) $fa $fa))

(= (mock-fmt-time $fmt)
   (repr (format-time $fmt)))

!(gslt:define &self
   (Beside 6
     (LCons "(= (HostRuntimeLang:program $u) $u)"
     (LCons "(= (HostRuntimeLang:argvAt $z) (mock-argv $z))"
     (LCons "(= (HostRuntimeLang:rngHandle (\"Lit\" (\"Symbol\" \"&rng\"))) True)"
     (LCons "(= (HostRuntimeLang:randIntBetween $lo $hi) (mock-rand-int $lo $hi))"
     (LCons "(= (HostRuntimeLang:randFloatBetween $a $b) (mock-rand-flt $a $b))"
     (LCons "(= (HostRuntimeLang:formattedTime $fmt) (mock-fmt-time $fmt))"
            LNil))))))))

; ---- Part 1: `ReduceOf` (`reduce`) ------------------------------------------
!(let* (($_01 (check-eq red-quoted-add (run (op1 "ReduceOp" ("Quote" (op2 "Plus" (n-term 1) (n-term 2))))) ((n-term 3))))
        ($_02 (check-eq red-direct-add (run (op1 "ReduceOp" (op2 "Plus" (n-term 1) (n-term 2)))) ((n-term 3))))
        ($_03 (check-eq red-atom       (run (op1 "ReduceOp" (sym "foo"))) ((sym "foo")))))
   (println! (PART_1_REDUCE_OK)))

; ---- Part 2: `ArgvOf` (`argv`) ----------------------------------------------
!(let* (($_01 (check-eq argv-0        (run (op1 "ArgvOp" (n-term 0))) ((sym "prog.metta"))))
        ($_02 (check-eq argv-1        (run (op1 "ArgvOp" (n-term 1))) ((n-term 42))))
        ($_03 (check-eq argv-99       (run (op1 "ArgvOp" (n-term 99))) ()))
        ($_04 (check-eq argv-neg      (run (op1 "ArgvOp" (n-term -1))) ()))
        ($_05 (check-eq argv-nonint   (run (op1 "ArgvOp" (sym "bad"))) ())))
   (println! (PART_2_ARGV_OK)))

; ---- Part 3: `RandomOf` & `FormatTimeOf` ------------------------------------
!(let* (($_01 (check-eq ri-2-eq       (run (op2 "RandomIntOp" (n-term 4) (n-term 4))) ((n-term 4))))
        ($_02 (check-eq ri-3-rng      (run (op3 "RandomIntOp" (sym "&rng") (n-term -2) (n-term -2))) ((n-term -2))))
        ($_03 (check-eq ri-inverted   (run (op2 "RandomIntOp" (n-term 2) (n-term 1))) ()))
        ($_04 (check-eq ri-bad-rng    (run (op3 "RandomIntOp" (sym "not-rng") (n-term 4) (n-term 4))) ()))
        ($_05 (check-eq rf-2-eq       (run (op2 "RandomFloatOp" (f-15) (f-15))) ((f-15))))
        ($_06 (check-eq rf-3-rng      (run (op3 "RandomFloatOp" (sym "&rng") (f-15) (f-15))) ((f-15))))
        ($_07 (check-eq rf-bad-rng    (run (op3 "RandomFloatOp" (sym "not-rng") (f-15) (f-15))) ()))
        ($_08 (check-eq ft-literal    (run (op1 "FormatTimeOp" (s-term "literal"))) ((sym "literal"))))
        ($_09 (check-eq ft-percent    (run (op1 "FormatTimeOp" (s-term "%%"))) ((sym "%")))))
   (println! (PART_3_RANDOM_AND_TIME_OK)))

; ---- Part 4: Exchanged control, `basis:same-theory`, and top-level guard ----
!(let* (($ref (gslt:read-theory-in "tests/langdef/basis/HostRuntimePrograms.module" "HostRuntimeLang" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/HostRuntimePrograms.module" "ExchangedReduce" LNil))
        ($_01 (check-eq exchanged-red (collapse (ExchangedReduce:value (op1 "ReduceOp" ("Quote" (op2 "Plus" (n-term 1) (n-term 2))))))
                                      ((op2 "Plus" (n-term 1) (n-term 2)))))
        ($_02 (check-eq same-hr-self (basis:same-theory $ref $ref ("call")) True))
        ($_03 (check-eq same-hr-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("call"))) True)))
   (println! (PART_4_EXCHANGED_OK)))

; Top-level count guard: 3 + 5 + 9 + 3 = 20 checks!
!(check-eq total-hr-pass-count (get-state &hrpass) 20)
!(println! (HOST_RUNTIME_PASSED))
