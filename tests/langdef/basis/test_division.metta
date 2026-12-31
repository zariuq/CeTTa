; Verification of `langdef/basis/Division.module` (`RegistersWithDivision`):
;   Part A: Structural lowering checks for all 5 division/remainder kinds
;           (`TruncQuot`, `ExactQuot`, `TruncRem`, `FloorRem`, `FloorQuot`),
;           all 6 divisor shapes (`DivZero`, `DivOne`, `DivNegOne`, `DivPos`,
;           `DivNeg`, `DivWord`), compound-operand lifting, and composition
;           through `Registers.module` (`program`, `stacked`, `placed` with
;           full spilling `Room = Full`).
;   Part B: Live pure-MeTTa differential evaluation of actual lowered
;           `Division.module` bodies over exact 64-bit total `SDiv`/`SRem` and
;           checked `Plus`/`Minus` word semantics against live PeTTa `/` & `%`,
;           exact truncated `/` & `%` (HE semantics, cross-checked live in
;           `tests/he/division_rounding_oracle.metta`), and exact floored
;           quotient across 240 `(a, b)` pairs (2,402 checks, zero Python).
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self (library str))
!(import! &self system)

!(bind! &dpass (new-state 0))

(= (check-eq $name $got $expected)
   (if (== $got $expected)
       (let $_ (change-state! &dpass (+ (get-state &dpass) 1)) True)
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (check-true $name $cond)
   (check-eq $name $cond True))

!(let $prog (gslt:to-metta "langdef/basis/Division.module" "RegistersWithDivision" LNil)
   (gslt:define &self $prog))

(= (lower-body $body)
   (let ("Does" $out) (once (RegistersWithDivision:divided ("Does" $body))) $out))

(= (has-head $head $term)
   (if (== (get-metatype $term) Expression)
       (if (== $term ()) False
           (let ($h $rest) (decons-atom $term)
             (if (== $h $head) True (has-head-list $head $rest))))
       False))

(= (has-head-list $head $xs)
   (if (== $xs ()) False
       (let ($x $rest) (decons-atom $xs)
         (if (has-head $head $x) True (has-head-list $head $rest)))))

; ---- Part A: Structural & Registers composition checks ----
!(let* (
  ; 1. DivZero lowers directly to Other for every DivKind
  ($_01 (check-eq zero-tq (lower-body ("Divide" ("TruncQuot") ("Number" 7) ("DivZero"))) ("Other")))
  ($_02 (check-eq zero-eq (lower-body ("Divide" ("ExactQuot") ("Number" 7) ("DivZero"))) ("Other")))
  ($_03 (check-eq zero-tr (lower-body ("Divide" ("TruncRem") ("Number" 7) ("DivZero"))) ("Other")))
  ($_04 (check-eq zero-fr (lower-body ("Divide" ("FloorRem") ("Number" 7) ("DivZero"))) ("Other")))
  ($_05 (check-eq zero-fq (lower-body ("Divide" ("FloorQuot") ("Number" 7) ("DivZero"))) ("Other")))

  ; 2. DivOne: quotients return dividend directly; remainders return Zero
  ($_06 (check-eq one-tq (lower-body ("Divide" ("TruncQuot") ("Number" 9) ("DivOne"))) ("Answer" ("Number" 9))))
  ($_07 (check-eq one-eq (lower-body ("Divide" ("ExactQuot") ("Number" 9) ("DivOne"))) ("Answer" ("Number" 9))))
  ($_08 (check-eq one-fq (lower-body ("Divide" ("FloorQuot") ("Number" 9) ("DivOne"))) ("Answer" ("Number" 9))))
  ($_09 (check-eq one-tr (lower-body ("Divide" ("TruncRem") ("Number" 9) ("DivOne"))) ("Answer" ("Number" ("Zero")))))
  ($_10 (check-eq one-fr (lower-body ("Divide" ("FloorRem") ("Number" 9) ("DivOne"))) ("Answer" ("Number" ("Zero")))))

  ; 3. DivNegOne: quotients emit checked `0 - a` (catching INT64_MIN overflow); remainders emit Zero
  ($_11 (check-eq negone-tq (lower-body ("Divide" ("TruncQuot") ("Number" 9) ("DivNegOne"))) ("Answer" ("Compute" ("Minus") ("Number" ("Zero")) ("Number" 9)))))
  ($_12 (check-eq negone-eq (lower-body ("Divide" ("ExactQuot") ("Number" 9) ("DivNegOne"))) ("Answer" ("Compute" ("Minus") ("Number" ("Zero")) ("Number" 9)))))
  ($_13 (check-eq negone-fq (lower-body ("Divide" ("FloorQuot") ("Number" 9) ("DivNegOne"))) ("Answer" ("Compute" ("Minus") ("Number" ("Zero")) ("Number" 9)))))
  ($_14 (check-eq negone-tr (lower-body ("Divide" ("TruncRem") ("Number" 9) ("DivNegOne"))) ("Answer" ("Number" ("Zero")))))
  ($_15 (check-eq negone-fr (lower-body ("Divide" ("FloorRem") ("Number" 9) ("DivNegOne"))) ("Answer" ("Number" ("Zero")))))

  ; 4. DivPos / DivNeg constant specialization omits zero and overflow guards
  ($pos-tq (lower-body ("Divide" ("TruncQuot") ("Number" -7) ("DivPos" 4))))
  ($_16 (check-eq pos-tq $pos-tq ("Answer" ("Compute" ("SDiv") ("Number" -7) ("Number" 4)))))
  ($pos-tr (lower-body ("Divide" ("TruncRem") ("Number" -7) ("DivPos" 4))))
  ($_17 (check-eq pos-tr $pos-tr ("Answer" ("Compute" ("SRem") ("Number" -7) ("Number" 4)))))
  ($neg-tq (lower-body ("Divide" ("TruncQuot") ("Number" 7) ("DivNeg" -4))))
  ($_18 (check-eq neg-tq $neg-tq ("Answer" ("Compute" ("SDiv") ("Number" 7) ("Number" -4)))))
  ($pos-eq (lower-body ("Divide" ("ExactQuot") ("Number" 7) ("DivPos" 4))))
  ($_19 (check-true pos-eq-has-other (has-head "Other" $pos-eq)))
  ($_20 (check-true pos-eq-no-least (not (has-head "Least" $pos-eq))))
  ($pos-fr (lower-body ("Divide" ("FloorRem") ("Number" -7) ("DivPos" 4))))
  ($_21 (check-true pos-fr-no-other (not (has-head "Other" $pos-fr))))
  ($neg-fr (lower-body ("Divide" ("FloorRem") ("Number" 7) ("DivNeg" -4))))
  ($_22 (check-true neg-fr-no-other (not (has-head "Other" $neg-fr))))
  ($pos-fq (lower-body ("Divide" ("FloorQuot") ("Number" -7) ("DivPos" 4))))
  ($_23 (check-true pos-fq-uses-unit (has-head "Unit" $pos-fq)))
  ($neg-fq (lower-body ("Divide" ("FloorQuot") ("Number" 7) ("DivNeg" -4))))
  ($_24 (check-true neg-fq-uses-unit (has-head "Unit" $neg-fq)))

  ; 5. Dynamic DivWord guards divisor zero and (for quotients) INT64_MIN / -1
  ($dyn-tq (lower-body ("Divide" ("TruncQuot") ("Number" 7) ("DivWord" ("Number" 3)))))
  ($_25 (check-true dyn-tq-has-other (has-head "Other" $dyn-tq)))
  ($_26 (check-true dyn-tq-has-least (has-head "Least" $dyn-tq)))
  ($dyn-tr (lower-body ("Divide" ("TruncRem") ("Number" 7) ("DivWord" ("Number" 3)))))
  ($_27 (check-true dyn-tr-has-other (has-head "Other" $dyn-tr)))
  ($_28 (check-true dyn-tr-no-least (not (has-head "Least" $dyn-tr))))

  ; 6. Compound operand lifting evaluates left then right once before guards
  ($lift-zero (lower-body ("Divide" ("TruncQuot") ("Compute" ("Plus") ("Number" 1) ("Number" 2)) ("DivZero"))))
  ($_29 (check-eq lift-left-before-zero $lift-zero ("Let" ("Answer" ("Compute" ("Plus") ("Number" 1) ("Number" 2))) (binding:scope ("Other")))))
  ($lift-both (lower-body ("Divide" ("TruncRem") ("Compute" ("Plus") ("Number" 1) ("Number" 2)) ("DivWord" ("Compute" ("Minus") ("Number" 5) ("Number" 2))))))
  ($_30 (check-eq lift-both $lift-both
          ("Let" ("Answer" ("Compute" ("Plus") ("Number" 1) ("Number" 2)))
            (binding:scope
              ("Let" ("Answer" ("Compute" ("Minus") ("Number" 5) ("Number" 2)))
                (binding:scope
                  ("Choose" ("Compare" ("Eq") (idx 0) ("Number" ("Zero")))
                    ("Other")
                    ("Answer" ("Compute" ("SRem") (idx 1) (idx 0))))))))))

  ; 7. End-to-end composition through Registers.module: tail-recursive gcd
  ($a (binding:name 0 Word)) ($b (binding:name 1 Word)) ($r (binding:name 2 Word))
  ($gcd-fn ("Takes" (binding:close $a ("Takes" (binding:close $b
             ("Does" ("Choose" ("Compare" ("Eq") $b ("Number" ("Zero")))
                       ("Answer" $a)
                       ("Let" ("Divide" ("FloorRem") $a ("DivWord" $b))
                         (binding:close $r ("Again" ("Some" $b ("Some" $r ("None")))))))))))))
  ($gcd-low (once (RegistersWithDivision:divided $gcd-fn)))
  ($gcd-cmd (once (RegistersWithDivision:program $gcd-low)))
  ($gcd-placed (once (RegistersWithDivision:placed $gcd-cmd ("Free" ("Free" ("Free" ("Free" ("Full"))))) ("Next" ("Next" ("Next" ("First")))))))
  ($_31 (check-true gcd-tail-placed (not (== $gcd-placed ()))))

  ; 8. Stacked non-tail recursion with constant and dynamic division + full spilling
  ($n (binding:name 0 Word)) ($q (binding:name 2 Word)) ($s (binding:name 3 Word))
  ($dsum-fn ("Takes" (binding:close $n
              ("Does" ("Choose" ("Compare" ("Less") $n ("Number" 10))
                        ("Answer" $n)
                        ("Let" ("Divide" ("FloorRem") $n ("DivPos" 10))
                          (binding:close $r
                            ("Let" ("Divide" ("TruncQuot") $n ("DivPos" 10))
                              (binding:close $q
                                ("Let" ("Again" ("Some" $q ("None")))
                                  (binding:close $s ("Answer" ("Compute" ("Plus") $r $s)))))))))))))
  ($dsum-low (once (RegistersWithDivision:divided $dsum-fn)))
  ($dsum-cmd (once (RegistersWithDivision:stacked $dsum-low)))
  ($dsum-placed (once (RegistersWithDivision:placed $dsum-cmd ("Full") ("Next" ("Next" ("Next" ("Next" ("First"))))))))
  ($_32 (check-true stacked-spilled-placed (not (== $dsum-placed ())))))
  (println! (PASS part-a-structural 32)))

; ---- Part B: Pure-MeTTa live differential evaluation of Division.module ----
(= (word-least) -9223372036854775808)
(= (word-most) 9223372036854775807)

(= (word-fits $n) (and (<= (word-least) $n) (<= $n (word-most))))
(= (word-outcome $n) (if (word-fits $n) (Val $n) (Overflow)))

; Exact integer floored & truncated quotient/remainder without float precision loss:
; `(% a b)` is exact floored remainder; `(/ (- a r_f) b)` is exact integer quotient.
(= (exact-fdiv $a $b) (let $rf (% $a $b) (/ (- $a $rf) $b)))
(= (exact-tdiv $a $b)
   (let* (($rf (% $a $b)) ($qf (/ (- $a $rf) $b)))
     (if (== $rf 0) $qf
         (if (or (and (< $a 0) (> $b 0)) (and (> $a 0) (< $b 0))) (+ $qf 1) $qf))))
(= (exact-tmod $a $b) (- $a (* $b (exact-tdiv $a $b))))

; Total 64-bit machine SDiv / SRem matching `tisa_ref.c` and `SignedArithmetic.divide`.
(= (tisa-sdiv $a $b)
   (if (== $b 0) -1
       (if (and (== $a (word-least)) (== $b -1)) (word-least)
           (exact-tdiv $a $b))))
(= (tisa-srem $a $b)
   (if (== $b 0) $a
       (if (and (== $a (word-least)) (== $b -1)) 0
           (exact-tmod $a $b))))

; Direct interpreter for lowered `Division.module` `Body` terms on 64-bit word semantics.
(= (eval-lit $lit)
   (case $lit
     ((("Zero") 0)
      (("Unit") 1)
      (("NegOne") -1)
      (("Least") (word-least))
      ($n $n))))

(= (eval-word $term $env)
   (case $term
     (((idx $i) (Val (index-atom $env $i)))
      (("Number" $lit) (Val (eval-lit $lit)))
      (("Compute" ($op) $x $y)
       (case (eval-word $x $env)
         (((Overflow) (Overflow))
          ((Val $vx)
           (case (eval-word $y $env)
             (((Overflow) (Overflow))
              ((Val $vy) (eval-op $op $vx $vy)))))))))))

(= (eval-op "Plus" $x $y) (word-outcome (+ $x $y)))
(= (eval-op "Minus" $x $y) (word-outcome (- $x $y)))
(= (eval-op "Times" $x $y) (word-outcome (* $x $y)))
(= (eval-op "SDiv" $x $y) (Val (tisa-sdiv $x $y)))
(= (eval-op "SRem" $x $y) (Val (tisa-srem $x $y)))

(= (eval-truth $term $env)
   (case $term
     ((("Compare" ($ord) $x $y)
       (case (eval-word $x $env)
         (((Overflow) (Overflow))
          ((Val $vx)
           (case (eval-word $y $env)
             (((Overflow) (Overflow))
              ((Val $vy) (Val (eval-ord $ord $vx $vy)))))))))
      (("Both" $t $u)
       (case (eval-truth $t $env)
         (((Overflow) (Overflow))
          ((Val $vt)
           (case (eval-truth $u $env)
             (((Overflow) (Overflow))
              ((Val $vu) (Val (and $vt $vu)))))))))
      (("Either" $t $u)
       (case (eval-truth $t $env)
         (((Overflow) (Overflow))
          ((Val $vt)
           (case (eval-truth $u $env)
             (((Overflow) (Overflow))
              ((Val $vu) (Val (or $vt $vu)))))))))
      (("Not" $t)
       (case (eval-truth $t $env)
         (((Overflow) (Overflow))
          ((Val $vt) (Val (not $vt)))))))))

(= (eval-ord "Eq" $x $y) (== $x $y))
(= (eval-ord "Less" $x $y) (< $x $y))
(= (eval-ord "AtMost" $x $y) (<= $x $y))

(= (eval-body $term $env)
   (case $term
     ((("Answer" $w) (eval-word $w $env))
      (("Other") (Elsewhere))
      (("Choose" $t $yes $no)
       (case (eval-truth $t $env)
         (((Overflow) (Overflow))
          ((Val True) (eval-body $yes $env))
          ((Val False) (eval-body $no $env)))))
      (("Let" $rhs (binding:scope $inner))
       (case (eval-body $rhs $env)
         (((Val $v) (eval-body $inner (cons-atom $v $env)))
          ($stop $stop)))))))

(= (classify-div $k)
   (if (== $k 0) ("DivZero")
   (if (== $k 1) ("DivOne")
   (if (== $k -1) ("DivNegOne")
   (if (> $k 0) ("DivPos" $k) ("DivNeg" $k))))))

; Lower a 2-arg dynamic function and a 1-arg constant-divisor function through `Division.module`.
(= (lower-dyn $kind)
   (let* (($a (binding:name 0 Word)) ($b (binding:name 1 Word))
          ($fn ("Takes" (binding:close $a ("Takes" (binding:close $b ("Does" ("Divide" ($kind) $a ("DivWord" $b))))))))
          (("Takes" (binding:scope ("Takes" (binding:scope ("Does" $body))))) (once (RegistersWithDivision:divided $fn))))
     $body))

(= (lower-const $kind $k)
   (let* (($a (binding:name 0 Word))
          ($fn ("Takes" (binding:close $a ("Does" ("Divide" ($kind) $a (classify-div $k))))))
          (("Takes" (binding:scope ("Does" $body))) (once (RegistersWithDivision:divided $fn))))
     $body))

; Live PeTTa `/` and `%` outcomes (exact 64-bit word, Overflow, or Elsewhere for /0 or float).
(= (is-float-repr $s) (not (== (str:split "." $s) ($s))))

(= (live-petta-div $a $b)
   (if (== $b 0)
       (let $err (catch (/ $a 0))
         (if (== (get-metatype $err) Expression) (Elsewhere) (BadZero $err)))
       (let* (($q (/ $a $b)) ($s (repr $q)))
         (if (is-float-repr $s) (Elsewhere) (word-outcome $q)))))

(= (live-petta-mod $a $b)
   (if (== $b 0)
       (let $err (catch (% $a 0))
         (if (== (get-metatype $err) Expression) (Elsewhere) (BadZero $err)))
       (word-outcome (% $a $b))))

(= (want-trunc-quot $a $b) (if (== $b 0) (Elsewhere) (word-outcome (exact-tdiv $a $b))))
(= (want-trunc-rem $a $b) (if (== $b 0) (Elsewhere) (word-outcome (exact-tmod $a $b))))
(= (want-floor-quot $a $b) (if (== $b 0) (Elsewhere) (word-outcome (exact-fdiv $a $b))))

(= (test-dividends) (0 1 -1 6 7 -7 8 -8 17 -17 100 -100 9223372036854775807 9223372036854775806 -9223372036854775808 -9223372036854775807))
(= (test-divisors) (0 1 -1 2 -2 3 -3 4 -4 7 -7 10 -10 9223372036854775807 -9223372036854775808))

(= (check-one-kind $kind $dyn-body $b $dividends)
   (let $const-body (lower-const $kind $b)
     (check-dividends $kind $dyn-body $const-body $b $dividends)))

(= (want-for $kind $a $b)
   (case $kind
     (("TruncQuot" (want-trunc-quot $a $b))
      ("ExactQuot" (live-petta-div $a $b))
      ("TruncRem" (want-trunc-rem $a $b))
      ("FloorRem" (live-petta-mod $a $b))
      ("FloorQuot" (want-floor-quot $a $b)))))

(= (check-dividends $kind $dyn-body $const-body $b $xs)
   (if (== $xs ()) True
       (let* ((($a $rest) (decons-atom $xs))
              ($want (want-for $kind $a $b))
              ($got-dyn (eval-body $dyn-body ($b $a)))
              ($got-const (eval-body $const-body ($a)))
              ($_1 (check-eq (dyn $kind $a $b) $got-dyn $want))
              ($_2 (check-eq (const $kind $a $b) $got-const $want)))
         (check-dividends $kind $dyn-body $const-body $b $rest))))

(= (check-divisors $kind $dyn-body $bs $as)
   (if (== $bs ()) True
       (let* ((($b $rest) (decons-atom $bs))
              ($_ (check-one-kind $kind $dyn-body $b $as)))
         (check-divisors $kind $dyn-body $rest $as))))

(= (check-all-kinds $kinds $bs $as)
   (if (== $kinds ()) True
       (let* ((($kind $rest) (decons-atom $kinds))
              ($dyn-body (lower-dyn $kind))
              ($_ (check-divisors $kind $dyn-body $bs $as)))
         (check-all-kinds $rest $bs $as))))

!(let* (
  ($_all (check-all-kinds ("TruncQuot" "ExactQuot" "TruncRem" "FloorRem" "FloorQuot") (test-divisors) (test-dividends)))
  ; Compound operand overflow strictly precedes DivZero (Elsewhere)
  ($a (binding:name 0 Word))
  ($cmp-fn ("Takes" (binding:close $a ("Does" ("Divide" ("TruncQuot") ("Compute" ("Plus") $a ("Number" 1)) ("DivZero"))))))
  (("Takes" (binding:scope ("Does" $cmp-body))) (once (RegistersWithDivision:divided $cmp-fn)))
  ($_c1 (check-eq compound-ovf-before-zero (eval-body $cmp-body ((word-most))) (Overflow)))
  ($_c2 (check-eq compound-ok-hits-zero (eval-body $cmp-body (5)) (Elsewhere)))
  ($_p1 (println! (PASS part-b-differential 2402)))

  ; ---- Part C: Law 1 (zero-only FloorRem -> TruncRem) & Law 2 (ExactQuot behind rem == 0) ----
  ($n (binding:name 0 Word)) ($b (binding:name 1 Word)) ($r (binding:name 2 Word)) ($r2 (binding:name 3 Word))

  ; C1. Law 1 positive: FloorRem tested only against 0 omits sign correction and inlines directly
  ($c1-fn ("Takes" (binding:close $n ("Does"
            ("Let" ("Divide" ("FloorRem") $n ("DivPos" 2))
              (binding:close $r ("Choose" ("Compare" ("Eq") $r ("Number" ("Zero"))) ("Answer" ("Number" 10)) ("Answer" ("Number" 20)))))))))
  (("Takes" (binding:scope ("Does" $c1-body))) (once (RegistersWithDivision:divided $c1-fn)))
  ($_c1a (check-true law1-pos-no-less (not (has-head "Less" $c1-body))))
  ($_c1b (check-true law1-pos-inlined (not (has-head "Let" $c1-body))))
  ($_c1c (check-eq law1-pos-neg6 (eval-body $c1-body (-6)) (Val 10)))
  ($_c1d (check-eq law1-pos-neg7 (eval-body $c1-body (-7)) (Val 20)))
  ($_c1e (check-eq law1-pos-min (eval-body $c1-body ((word-least))) (Val 10)))

  ; C2. Law 1 positive: reversed 0 == r under Not
  ($c2-fn ("Takes" (binding:close $n ("Does"
            ("Let" ("Divide" ("FloorRem") $n ("DivPos" 4))
              (binding:close $r ("Choose" ("Not" ("Compare" ("Eq") ("Number" ("Zero")) $r)) ("Answer" ("Number" 1)) ("Answer" ("Number" 0)))))))))
  (("Takes" (binding:scope ("Does" $c2-body))) (once (RegistersWithDivision:divided $c2-fn)))
  ($_c2a (check-true law1-not-rev-no-less (not (has-head "Less" $c2-body))))
  ($_c2b (check-eq law1-not-rev-neg8 (eval-body $c2-body (-8)) (Val 0)))
  ($_c2c (check-eq law1-not-rev-neg7 (eval-body $c2-body (-7)) (Val 1)))

  ; C3. Law 1 negative: remainder value returned in else branch keeps FloorRem correction
  ($c3-fn ("Takes" (binding:close $n ("Does"
            ("Let" ("Divide" ("FloorRem") $n ("DivPos" 4))
              (binding:close $r ("Choose" ("Compare" ("Eq") $r ("Number" ("Zero"))) ("Answer" ("Number" ("Zero"))) ("Answer" $r))))))))
  (("Takes" (binding:scope ("Does" $c3-body))) (once (RegistersWithDivision:divided $c3-fn)))
  ($_c3a (check-true law1-neg-val-keeps-less (has-head "Less" $c3-body)))
  ($_c3b (check-eq law1-neg-val-neg7 (eval-body $c3-body (-7)) (Val 1)))

  ; C4. Law 1 negative: compared against 1 (not 0) keeps FloorRem correction
  ($c4-fn ("Takes" (binding:close $n ("Does"
            ("Let" ("Divide" ("FloorRem") $n ("DivPos" 4))
              (binding:close $r ("Choose" ("Compare" ("Eq") $r ("Number" 1)) ("Answer" ("Number" 10)) ("Answer" ("Number" 20)))))))))
  (("Takes" (binding:scope ("Does" $c4-body))) (once (RegistersWithDivision:divided $c4-fn)))
  ($_c4a (check-true law1-neg-one-keeps-less (has-head "Less" $c4-body)))
  ($_c4b (check-eq law1-neg-one-neg7 (eval-body $c4-body (-7)) (Val 10)))

  ; C5. Law 1 negative: compared with < 0 keeps FloorRem correction
  ($c5-fn ("Takes" (binding:close $n ("Does"
            ("Let" ("Divide" ("FloorRem") $n ("DivPos" 4))
              (binding:close $r ("Choose" ("Compare" ("Less") $r ("Number" ("Zero"))) ("Answer" ("Number" 10)) ("Answer" ("Number" 20)))))))))
  (("Takes" (binding:scope ("Does" $c5-body))) (once (RegistersWithDivision:divided $c5-fn)))
  ($_c5a (check-true law1-neg-lt-keeps-less (has-head "Less" $c5-body)))
  ($_c5b (check-eq law1-neg-lt-neg7 (eval-body $c5-body (-7)) (Val 20)))

  ; C6. Law 2 positive (Collatz pattern): ExactQuot behind FloorRem == 0 omits second SRem & Other
  ($c6-fn ("Takes" (binding:close $n ("Does"
            ("Let" ("Divide" ("FloorRem") $n ("DivPos" 2))
              (binding:close $r ("Choose" ("Compare" ("Eq") $r ("Number" ("Zero")))
                                  ("Divide" ("ExactQuot") $n ("DivPos" 2))
                                  ("Answer" ("Number" 99)))))))))
  (("Takes" (binding:scope ("Does" $c6-body))) (once (RegistersWithDivision:divided $c6-fn)))
  ($_c6a (check-true law2-collatz-no-less (not (has-head "Less" $c6-body))))
  ($_c6b (check-true law2-collatz-no-other (not (has-head "Other" $c6-body))))
  ($_c6c (check-eq law2-collatz-neg6 (eval-body $c6-body (-6)) (Val -3)))
  ($_c6d (check-eq law2-collatz-neg7 (eval-body $c6-body (-7)) (Val 99)))
  ($_c6e (check-eq law2-collatz-min (eval-body $c6-body ((word-least))) (Val -4611686018427387904)))

  ; C7. Law 2 positive in else branch behind Not(rem == 0)
  ($c7-fn ("Takes" (binding:close $n ("Does"
            ("Let" ("Divide" ("FloorRem") $n ("DivPos" 2))
              (binding:close $r ("Choose" ("Not" ("Compare" ("Eq") $r ("Number" ("Zero"))))
                                  ("Answer" ("Number" 99))
                                  ("Divide" ("ExactQuot") $n ("DivPos" 2)))))))))
  (("Takes" (binding:scope ("Does" $c7-body))) (once (RegistersWithDivision:divided $c7-fn)))
  ($_c7a (check-true law2-not-no-other (not (has-head "Other" $c7-body))))
  ($_c7b (check-eq law2-not-neg6 (eval-body $c7-body (-6)) (Val -3)))
  ($_c7c (check-eq law2-not-neg7 (eval-body $c7-body (-7)) (Val 99)))

  ; C8. Law 2 positive through Both and two nested remainder bindings
  ($c8-fn ("Takes" (binding:close $n ("Does"
            ("Let" ("Divide" ("FloorRem") $n ("DivPos" 2))
              (binding:close $r
                ("Let" ("Divide" ("FloorRem") $n ("DivPos" 3))
                  (binding:close $r2
                    ("Choose" ("Both" ("Compare" ("Eq") $r ("Number" ("Zero"))) ("Compare" ("Eq") $r2 ("Number" ("Zero"))))
                      ("Divide" ("ExactQuot") $n ("DivPos" 2))
                      ("Answer" ("Number" 99)))))))))))
  (("Takes" (binding:scope ("Does" $c8-body))) (once (RegistersWithDivision:divided $c8-fn)))
  ($_c8a (check-true law2-both-no-less (not (has-head "Less" $c8-body))))
  ($_c8b (check-true law2-both-no-other (not (has-head "Other" $c8-body))))
  ($_c8c (check-eq law2-both-neg12 (eval-body $c8-body (-12)) (Val -6)))
  ($_c8d (check-eq law2-both-neg4 (eval-body $c8-body (-4)) (Val 99)))

  ; C9. Orthogonality: Law 1 off (r returned in else), Law 2 still fires in then
  ($c9-fn ("Takes" (binding:close $n ("Does"
            ("Let" ("Divide" ("FloorRem") $n ("DivPos" 4))
              (binding:close $r ("Choose" ("Compare" ("Eq") $r ("Number" ("Zero")))
                                  ("Divide" ("ExactQuot") $n ("DivPos" 4))
                                  ("Answer" $r))))))))
  (("Takes" (binding:scope ("Does" $c9-body))) (once (RegistersWithDivision:divided $c9-fn)))
  ($_c9a (check-true law1-off-keeps-less (has-head "Less" $c9-body)))
  ($_c9b (check-true law2-on-no-other (not (has-head "Other" $c9-body))))
  ($_c9c (check-eq ortho-neg8 (eval-body $c9-body (-8)) (Val -2)))
  ($_c9d (check-eq ortho-neg7 (eval-body $c9-body (-7)) (Val 1)))

  ; C10. Law 2 with dynamic DivWord b: preserves -2^63 / -1 overflow and b = 0 Elsewhere
  ($c10-fn ("Takes" (binding:close $n ("Takes" (binding:close $b ("Does"
             ("Let" ("Divide" ("FloorRem") $n ("DivWord" $b))
               (binding:close $r ("Choose" ("Compare" ("Eq") $r ("Number" ("Zero")))
                                   ("Divide" ("ExactQuot") $n ("DivWord" $b))
                                   ("Answer" ("Number" 99)))))))))))
  (("Takes" (binding:scope ("Takes" (binding:scope ("Does" $c10-body))))) (once (RegistersWithDivision:divided $c10-fn)))
  ($_c10a (check-true law2-dyn-keeps-least (has-head "Least" $c10-body)))
  ($_c10b (check-eq law2-dyn-min-neg1 (eval-body $c10-body (-1 (word-least))) (Overflow)))
  ($_c10c (check-eq law2-dyn-div0 (eval-body $c10-body (0 17)) (Elsewhere)))
  ($_c10d (check-eq law2-dyn-exact (eval-body $c10-body (4 -8)) (Val -2)))
  ($_c10e (check-eq law2-dyn-inexact (eval-body $c10-body (4 -7)) (Val 99)))

  ; C11. Law 2 negative: Either does NOT imply rem == 0 in then branch
  ($c11-fn ("Takes" (binding:close $n ("Does"
             ("Let" ("Divide" ("FloorRem") $n ("DivPos" 2))
               (binding:close $r ("Choose" ("Either" ("Compare" ("Eq") $r ("Number" ("Zero"))) ("Compare" ("Less") $n ("Number" ("Zero"))))
                                   ("Divide" ("ExactQuot") $n ("DivPos" 2))
                                   ("Answer" ("Number" 99)))))))))
  (("Takes" (binding:scope ("Does" $c11-body))) (once (RegistersWithDivision:divided $c11-fn)))
  ($_c11a (check-true law2-neg-either-keeps-other (has-head "Other" $c11-body)))
  ($_c11b (check-eq law2-neg-either-neg7 (eval-body $c11-body (-7)) (Elsewhere)))

  ; C12. Law 2 negative: mismatched divisor (tested % 2, divides by 4) keeps ExactQuot guard
  ($c12-fn ("Takes" (binding:close $n ("Does"
             ("Let" ("Divide" ("FloorRem") $n ("DivPos" 2))
               (binding:close $r ("Choose" ("Compare" ("Eq") $r ("Number" ("Zero")))
                                   ("Divide" ("ExactQuot") $n ("DivPos" 4))
                                   ("Answer" ("Number" 99)))))))))
  (("Takes" (binding:scope ("Does" $c12-body))) (once (RegistersWithDivision:divided $c12-fn)))
  ($_c12a (check-true law2-neg-div-keeps-other (has-head "Other" $c12-body)))
  ($_c12b (check-eq law2-neg-div-6 (eval-body $c12-body (6)) (Elsewhere)))

  ($_p2 (println! (PASS part-c-laws 39)))
  ($total (get-state &dpass))
  ($_tot (check-eq total-checks $total 2473)))
  (println! (DIVISION_MODULE_PASSED $total)))
