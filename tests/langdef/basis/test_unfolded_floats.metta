; End-to-end unfolding & step-by-step verification of float-enabled `PeTTa`
; (`langdef/basis/PeTTa.module` + `HostWithFloats` in `langdef/basis/Host.module`):
;   - exact 53-bit IEEE 754 binary64 arithmetic (`newtons_method`, `1/3`, `-0.0`,
;     mixed `Int`/`Float` `+`, `-`, `*`, `/`, comparisons around `2^53`,
;     `min`, `max`, `min-atom`, `max-atom`),
;   - rounding & math (`floor-math`, `ceil-math`, `trunc-math`, `round-math`,
;     `sqrt-math`, `abs-math`, `pow-math`, `isnan-math`, `isinf-math`),
;   - numeric equality (`(== 1 1.0) -> true`, `(!= 1 1.0) -> false`,
;     `(== 9007199254740993 9007199254740992.0) -> false`),
;   - mixed `Int`/`Float` `msort` and `sort-atom`.
; Checks exact zero-tax unfolding, unfolded == native PeTTa, step-by-step
; agreement through `PeTTa`, `PeTTaWithIntegers` refusal on float literals,
; and exchanged-module refusal (`ExchangedFloor`).
!(import! &self (library gslt_programs))
!(import! &self (library binding))
!(import! &self system)

!(bind! &flangs (new-space))
!(bind! &fpass (new-state 0))
!(let $pf (gslt:definition-of "langdef/basis/PeTTa.module" "PeTTa" LNil)
   (add-atom &flangs (lang pf $pf)))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &fpass (+ (get-state &fpass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (check-f-unfold $label $prog $call $expected)
   (match &flangs (lang pf $def)
     (let* (($unfolded (gslt:unfolded-program $def $prog))
            ($text (gslt:metta-text $unfolded))
            ($_same (check-eq (unfold-text $label) $text $prog))
            ($reg (gslt:define &self $unfolded))
            ($_reg (check-eq (unfold-define $label) $reg defined))
            ($q (gslt:expression-in-metta $def $prog $call))
            ($ans (collapse (let $v (gslt:answers &self $q) (repr $v))))
            ($_ans (check-eq (unfold-val $label) (sort-atom $ans) (sort-atom $expected))))
       True)))

; ---- Part 1: Real float programs unfold byte-for-byte with zero tax ---------
!(check-f-unfold newtons-step
   "(= (f-newt-step $x) (+ (* 0.5 $x) 0.4))"
   "(f-newt-step 2.0)"
   ("1.4"))
!(check-f-unfold newtons-energy
   "(= (f-newt-en $x) (+ (* $x $x) (* $x $x)))"
   "(f-newt-en 1.4)"
   ("3.9199999999999995"))
!(check-f-unfold div-exact
   "(= (f-div-e $a $b) (/ $a $b))"
   "(f-div-e 6 2)"
   ("3"))
!(check-f-unfold div-half
   "(= (f-div-h $a $b) (/ $a $b))"
   "(f-div-h 7 2)"
   ("3.5"))
!(check-f-unfold div-third
   "(= (f-div-t $a $b) (/ $a $b))"
   "(f-div-t 1 3)"
   ("0.3333333333333333"))
!(check-f-unfold num-eq-int-float
   "(= (f-eq $a $b) (== $a $b))"
   "(f-eq 1 1.0)"
   ("true"))
!(check-f-unfold num-neq-int-float
   "(= (f-neq $a $b) (!= $a $b))"
   "(f-neq 1 1.0)"
   ("false"))
!(check-f-unfold num-eq-large
   "(= (f-eq-big $a $b) (== $a $b))"
   "(f-eq-big 9007199254740993 9007199254740992.0)"
   ("false"))
!(check-f-unfold num-eq-zero-negzero
   "(= (f-eq-z $a $b) (== $a $b))"
   "(f-eq-z 0 -0.0)"
   ("true"))
!(check-f-unfold floor-neg
   "(= (f-fl $x) (floor-math $x))"
   "(f-fl -1.2)"
   ("-2"))
!(check-f-unfold ceil-neg
   "(= (f-cl $x) (ceil-math $x))"
   "(f-cl -1.7)"
   ("-1"))
!(check-f-unfold trunc-neg
   "(= (f-tr $x) (trunc-math $x))"
   "(f-tr -1.7)"
   ("-1"))
!(check-f-unfold round-half-away
   "(= (f-rd $x) (round-math $x))"
   "(f-rd 2.5)"
   ("3"))
!(check-f-unfold sqrt-two
   "(= (f-sq $x) (sqrt-math $x))"
   "(f-sq 2)"
   ("1.4142135623730951"))
!(check-f-unfold abs-neg-float
   "(= (f-ab $x) (abs-math $x))"
   "(f-ab -3.5)"
   ("3.5"))
!(check-f-unfold pow-neg-exp
   "(= (f-pw $a $b) (pow-math $a $b))"
   "(f-pw 2 -1)"
   ("0.5"))
!(check-f-unfold min-atom-mixed
   "(= (f-mn $xs) (min-atom $xs))"
   "(f-mn (2 1.5 3))"
   ("1.5"))
!(check-f-unfold max-atom-mixed
   "(= (f-mx $xs) (max-atom $xs))"
   "(f-mx (2 3.5 3))"
   ("3.5"))
!(check-f-unfold isnan-zero
   "(= (f-nan $x) (isnan-math $x))"
   "(f-nan 0.0)"
   ("false"))
!(check-f-unfold isinf-zero
   "(= (f-inf $x) (isinf-math $x))"
   "(f-inf 0.0)"
   ("false"))
!(check-f-unfold msort-mixed
   "(= (f-ms $xs) (msort $xs))"
   "(f-ms (1 2.0 1.5 0 -0.0 0.0 1.0))"
   ("(-0.0 0.0 0 1.0 1 1.5 2.0)"))
!(check-f-unfold sort-atom-mixed
   "(= (f-sa $xs) (sort-atom $xs))"
   "(f-sa (1 1.0 0.5))"
   ("(0.5 1.0 1)"))
; Mixed 2^53 rounding comparisons (`swi_compare`) and exact `min`/`max` ties:
!(check-f-unfold gt-2p53
   "(= (f-gt-big $a $b) (> $a $b))"
   "(f-gt-big 9007199254740993 9007199254740992.0)"
   ("false"))
!(check-f-unfold le-2p53
   "(= (f-le-big $a $b) (<= $a $b))"
   "(f-le-big 9007199254740993 9007199254740992.0)"
   ("true"))
!(check-f-unfold lt-neg-2p53
   "(= (f-lt-nbig $a $b) (< $a $b))"
   "(f-lt-nbig -9007199254740993 -9007199254740992.0)"
   ("false"))
!(check-f-unfold ge-neg-2p53
   "(= (f-ge-nbig $a $b) (>= $a $b))"
   "(f-ge-nbig -9007199254740993 -9007199254740992.0)"
   ("true"))
!(check-f-unfold gt-2p53-p2
   "(= (f-gt-p2 $a $b) (> $a $b))"
   "(f-gt-p2 9007199254740994 9007199254740992.0)"
   ("true"))
!(check-f-unfold min-tie-1
   "(= (f-min-t $a $b) (min $a $b))"
   "(f-min-t 1 1.0)"
   ("1"))
!(check-f-unfold max-tie-1
   "(= (f-max-t $a $b) (max $a $b))"
   "(f-max-t 1 1.0)"
   ("1.0"))
!(check-f-unfold min-atom-tie-1
   "(= (f-mna-t $xs) (min-atom $xs))"
   "(f-mna-t (1 1.0))"
   ("1.0"))
!(check-f-unfold max-atom-tie-1
   "(= (f-mxa-t $xs) (max-atom $xs))"
   "(f-mxa-t (1 1.0))"
   ("1.0"))
!(println! (PART_1_UNFOLDED_FLOATS_OK))

; ---- Part 2: Step-by-step agreement through `PeTTa` -------------------------
!(let $compiled (gslt:to-metta "language" petta "langdef/basis/PeTTa.module" "PeTTa" LNil)
   (check-eq pf-step-define (gslt:define &self $compiled) defined))

(= (check-f-step $label $prog $call)
   (match &flangs (lang pf $def)
     (let* (($asked-eqs (gslt:asked-program $def $prog))
            ($_reg (check-eq (step-define $label) (gslt:define &self $asked-eqs) defined))
            ($q-step (parse (gslt:question $def $prog $call)))
            ($steps (collapse (let $v (eval $q-step) (gslt:as-host-writes $v))))
            ($unfolded (gslt:unfolded-program $def $prog))
            ($_u (gslt:define &self $unfolded))
            ($q-fast (gslt:expression-in-metta $def $prog $call))
            ($fast (collapse (let $v2 (gslt:answers &self $q-fast) (repr $v2)))))
       (check-eq (step-vs-unfolded $label) (sort-atom $steps) (sort-atom $fast)))))

!(check-f-step step-newt-en     "(= (sf-en $x) (+ (* $x $x) (* $x $x)))" "(sf-en 1.4)")
!(check-f-step step-div-3       "(= (sf-d3 $a $b) (/ $a $b))"            "(sf-d3 1 3)")
!(check-f-step step-eq-10       "(= (sf-eq $a $b) (== $a $b))"           "(sf-eq 1 1.0)")
!(check-f-step step-neq-10      "(= (sf-nq $a $b) (!= $a $b))"           "(sf-nq 1 1.0)")
!(check-f-step step-eq-big      "(= (sf-bg $a $b) (== $a $b))"           "(sf-bg 9007199254740993 9007199254740992.0)")
!(check-f-step step-floor       "(= (sf-fl $x) (floor-math $x))"         "(sf-fl -1.2)")
!(check-f-step step-round       "(= (sf-rd $x) (round-math $x))"         "(sf-rd 2.5)")
!(check-f-step step-sqrt2       "(= (sf-sq $x) (sqrt-math $x))"          "(sf-sq 2)")
!(check-f-step step-pow-neg     "(= (sf-pw $a $b) (pow-math $a $b))"     "(sf-pw 2 -1)")
!(check-f-step step-msort       "(= (sf-ms $xs) (msort $xs))"            "(sf-ms (1 1.0 0.5 0 -0.0))")
!(check-f-step step-gt-2p53     "(= (sf-gt1 $a $b) (> $a $b))"           "(sf-gt1 9007199254740993 9007199254740992.0)")
!(check-f-step step-le-2p53     "(= (sf-le1 $a $b) (<= $a $b))"          "(sf-le1 9007199254740993 9007199254740992.0)")
!(check-f-step step-lt-rev-2p53 "(= (sf-lt2 $a $b) (< $a $b))"           "(sf-lt2 9007199254740992.0 9007199254740993)")
!(check-f-step step-ge-rev-2p53 "(= (sf-ge2 $a $b) (>= $a $b))"          "(sf-ge2 9007199254740992.0 9007199254740993)")
!(check-f-step step-lt-neg-2p53 "(= (sf-ltn $a $b) (< $a $b))"           "(sf-ltn -9007199254740993 -9007199254740992.0)")
!(check-f-step step-ge-neg-2p53 "(= (sf-gen $a $b) (>= $a $b))"          "(sf-gen -9007199254740993 -9007199254740992.0)")
!(check-f-step step-gt-2p53-p2  "(= (sf-gtp $a $b) (> $a $b))"           "(sf-gtp 9007199254740994 9007199254740992.0)")
!(check-f-step step-min-tie-if  "(= (sf-mni $a $b) (min $a $b))"         "(sf-mni 1 1.0)")
!(check-f-step step-max-tie-if  "(= (sf-mxi $a $b) (max $a $b))"         "(sf-mxi 1 1.0)")
!(check-f-step step-min-tie-fi  "(= (sf-mnf $a $b) (min $a $b))"         "(sf-mnf 1.0 1)")
!(check-f-step step-max-tie-fi  "(= (sf-mxf $a $b) (max $a $b))"         "(sf-mxf 1.0 1)")
!(check-f-step step-min-2p53    "(= (sf-mnb $a $b) (min $a $b))"         "(sf-mnb 9007199254740993 9007199254740992.0)")
!(check-f-step step-max-2p53    "(= (sf-mxb $a $b) (max $a $b))"         "(sf-mxb 9007199254740993 9007199254740992.0)")
!(check-f-step step-min-at-tie  "(= (sf-mat $xs) (min-atom $xs))"        "(sf-mat (1 1.0))")
!(check-f-step step-max-at-tie  "(= (sf-xat $xs) (max-atom $xs))"        "(sf-xat (1 1.0))")
!(println! (PART_2_STEP_VS_UNFOLDED_FLOATS_OK))

; ---- Part 3: Exchanged control (`ExchangedFloor`) & `PeTTaWithIntegers` -----
!(let* (($ex-def (gslt:definition-of "tests/langdef/basis/Goal89Phase2Programs.module" "ExchangedFloor" LNil))
        ($prog-var "(= (ex-fl $x) (floor-math $x))")
        ($u-var (gslt:unfolded-program $ex-def $prog-var))
        ($_1 (check-eq exchanged-floor-var-refused
               (case $u-var (((gslt:invalid $_why $_what) True) ($_ False)))
               True))
        ($prog-lit "(= (ex-fl-lit) (floor-math 5.2))")
        ($u-lit (gslt:unfolded-program $ex-def $prog-lit))
        ($text-lit (gslt:metta-text $u-lit))
        ($_2 (check-eq exchanged-floor-lit-unfolds-to-6 $text-lit "(= (ex-fl-lit) 6)"))
        ($_3 (check-eq exchanged-floor-lit-define (gslt:define &self $u-lit) defined))
        ($q (gslt:expression-in-metta $ex-def $prog-lit "(ex-fl-lit)"))
        ($ans (collapse (let $v (gslt:answers &self $q) (repr $v))))
        ($_4 (check-eq exchanged-floor-gives-ceil $ans ("6")))
        ($int-def (gslt:definition-of "langdef/basis/PeTTa.module" "PeTTaWithIntegers" LNil))
        ($u-int (gslt:unfolded-program $int-def "(= (int-only $x) (+ $x 1.5))"))
        ($_5 (check-eq petta-with-integers-refuses-float
               (case $u-int (((gslt:invalid $_why2 $_what2) True) ($_ False)))
               True))
        ; Guard: 31*3 + 1 + 25*2 + 5 = 149 checks!
        ($_6 (check-eq total-float-pass-count (get-state &fpass) 149)))
   (println! (PART_3_EXCHANGED_FLOOR_AND_COUNT_OK)))

!(println! (UNFOLDED_FLOATS_PASSED))
