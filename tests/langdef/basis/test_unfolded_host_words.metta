; Verification of all newly joined Host/PeTTa words unfolded through
; `langdef/basis/PeTTa.module`:
;   `member`, `id`, `is-expr`, `last`, `reverse`, `first`, `first-from-pair`,
;   `second-from-pair`, `map-atom`, `filter-atom`, `foldl-atom`, `maplist`,
;   `foldl`, `msort`, `sort-atom`, `repr`.
; Checks:
;   1. Every program unfolds to its expected handwritten PeTTa equation
;      (preserving computed-head quiet dispatch via `let $f ...` where required).
;   2. Unfolded answers match the original equation run in an isolated space.
;   3. Pure-equation words match step-by-step execution through `PeTTa.module`.
;   4. `HostWithFloats` and `PeTTaWithIntegers` compose cleanly with zero collisions.
!(import! &self (library gslt_programs))
!(import! &self (library binding))
!(import! &self system)

!(bind! &langs (new-space))
!(bind! &pass-count (new-state 0))
!(let $petta (gslt:definition-of "langdef/basis/PeTTa.module" "PeTTa" LNil)
   (add-atom &langs (lang petta $petta)))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &pass-count (+ (get-state &pass-count) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (check-unfolds-to $label $prog $expected-text $call $expected)
   (match &langs (lang petta $def)
     (let* (($unfolded (gslt:unfolded-program $def $prog))
            ($text (gslt:metta-text $unfolded))
            ($_same (check-eq (unfold-text $label) $text $expected-text))
            ($unf (new-space))
            ($reg (gslt:define $unf $unfolded))
            ($_reg (check-eq (unfold-define $label) $reg defined))
            ($q (gslt:expression-in-metta $def $prog $call))
            ($ans (collapse (let $v (gslt:answers $unf $q) (repr $v))))
            ($orig (new-space))
            ($orig-eq (parse $prog))
            ($_add (add-atom $orig $orig-eq))
            ($ref (collapse (let $p (parse $call) (let $v2 (evalc $p $orig) (repr $v2)))))
            ($_ans (check-eq (unfold-val $label) (sort-atom $ans) (sort-atom $expected)))
            ($_nat (check-eq (unfold-vs-native $label) (sort-atom $ans) (sort-atom $ref))))
       True)))

(= (check-unfolds $label $prog $call $expected)
   (check-unfolds-to $label $prog $prog $call $expected))

; ---- Part 1: One real unfolded program for each of the 16 newly joined words ----
!(check-unfolds member-hit
   "(= (has-hit $x $xs) (member $x $xs))"
   "(has-hit 2 (1 2 2 3))"
   ("true" "true"))
!(check-unfolds member-miss
   "(= (has-miss $x $xs) (member $x $xs))"
   "(has-miss 9 (1 2 3))"
   ())
!(check-unfolds id-word
   "(= (keep-it $x) (id $x))"
   "(keep-it (1 2 3))"
   ("(1 2 3)"))
!(check-unfolds-to is-expr-word
   "(= (expr-pair $x $y) ((is-expr $x) (is-expr $y)))"
   "(= (expr-pair $x $y) (let $f (is-expr $x) ($f (is-expr $y))))"
   "(expr-pair (1 2) 5)"
   ("(true false)"))
!(check-unfolds last-word
   "(= (tail-end $xs) (last $xs))"
   "(tail-end (10 20 30))"
   ("30"))
!(check-unfolds reverse-word
   "(= (flip-list $xs) (reverse $xs))"
   "(flip-list (1 2 3))"
   ("(3 2 1)"))
!(check-unfolds first-word
   "(= (fst $p) (first $p))"
   "(fst (10 20))"
   ("10"))
!(check-unfolds first-from-pair-word
   "(= (ffp $p) (first-from-pair $p))"
   "(ffp (10 20))"
   ("10"))
!(check-unfolds second-from-pair-word
   "(= (sfp $p) (second-from-pair $p))"
   "(sfp (10 20))"
   ("20"))
!(check-unfolds map-atom-word
   "(= (inc-all $xs) (map-atom $xs (+ 1)))"
   "(inc-all (1 2 3))"
   ("(2 3 4)"))
!(check-unfolds filter-atom-word
   "(= (above-two $xs) (filter-atom $xs (< 2)))"
   "(above-two (1 2 3 4))"
   ("(3 4)"))
!(check-unfolds foldl-atom-word
   "(= (sub-left $xs) (foldl-atom $xs 10 -))"
   "(sub-left (1 2 3))"
   ("4"))
!(check-unfolds maplist-word
   "(= (inc-maplist $xs) (maplist (+ 1) $xs))"
   "(inc-maplist (1 2 3))"
   ("(2 3 4)"))
!(check-unfolds foldl-word
   "(= (sub-foldl $xs) (foldl - $xs 10))"
   "(sub-foldl (1 2 3))"
   ("-8"))
!(check-unfolds msort-word
   "(= (sorted-m $xs) (msort $xs))"
   "(sorted-m (3 1 2 1))"
   ("(1 1 2 3)"))
!(check-unfolds sort-atom-word
   "(= (sorted-a $xs) (sort-atom $xs))"
   "(sorted-a (3 1 2 1))"
   ("(1 1 2 3)"))
!(check-unfolds sort-atom-nonlist
   "(= (sorted-n $x) (sort-atom $x))"
   "(sorted-n 5)"
   ("()"))
!(check-unfolds repr-word
   "(= (show-it $x) (repr $x))"
   "(show-it (1 2))"
   ("\"(1 2)\""))
!(println! (PART_1_UNFOLDED_HOST_WORDS_OK))

; ---- Part 2: Step-by-step definition agreement through `PeTTa.module` -------
!(let $compiled (gslt:to-metta "language" petta "langdef/basis/PeTTa.module" "PeTTa" LNil)
   (check-eq petta-step-define (gslt:define &self $compiled) defined))

; What a word does with a function that it is handed is a question to the outside.
; Nothing goes wrong in the calls here, so the answer is the call itself.
(= (language:quietly $f $us) (language:apply-normal $f $us))
(= (check-step $label $prog $call)
   (match &langs (lang petta $def)
     (let* (($asked-eqs (gslt:asked-program $def $prog))
            ($_reg (check-eq (step-define $label) (gslt:define &self $asked-eqs) defined))
            ($q-step (parse (gslt:question $def $prog $call)))
            ($steps (collapse (let $v (eval $q-step) (gslt:as-host-writes $v))))
            ($unfolded (gslt:unfolded-program $def $prog))
            ($_u (gslt:define &self $unfolded))
            ($q-fast (gslt:expression-in-metta $def $prog $call))
            ($fast (collapse (let $v2 (gslt:answers &self $q-fast) (repr $v2)))))
       (check-eq (step-vs-unfolded $label) (sort-atom $steps) (sort-atom $fast)))))

!(check-step step-member    "(= (s-mem $x $xs) (member $x $xs))"              "(s-mem 2 (1 2 2 3))")
!(check-step step-id        "(= (s-id $x) (id $x))"                           "(s-id (1 2))")
!(check-step step-is-expr   "(= (s-ie $x) (is-expr $x))"                      "(s-ie (1 2))")
!(check-step step-last      "(= (s-last $xs) (last $xs))"                     "(s-last (10 20 30))")
!(check-step step-reverse   "(= (s-rev $xs) (reverse $xs))"                   "(s-rev (1 2 3))")
!(check-step step-first     "(= (s-fst $p) (first $p))"                       "(s-fst (10 20))")
!(check-step step-ffp       "(= (s-ffp $p) (first-from-pair $p))"             "(s-ffp (10 20))")
!(check-step step-sfp       "(= (s-sfp $p) (second-from-pair $p))"            "(s-sfp (10 20))")
!(check-step step-map-atom  "(= (s-ma $xs) (map-atom $xs (+ 1)))"             "(s-ma (1 2 3))")
!(check-step step-filter    "(= (s-fa $xs) (filter-atom $xs (< 2)))"          "(s-fa (1 2 3 4))")
!(check-step step-foldl-a   "(= (s-fla $xs) (foldl-atom $xs 10 -))"           "(s-fla (1 2 3))")
!(check-step step-maplist   "(= (s-ml $xs) (maplist (+ 1) $xs))"              "(s-ml (1 2 3))")
!(check-step step-foldl     "(= (s-fl $xs) (foldl - $xs 10))"                 "(s-fl (1 2 3))")
!(check-step step-sort-nonl "(= (s-sn $x) (sort-atom $x))"                    "(s-sn 5)")
!(println! (PART_2_STEP_VS_UNFOLDED_OK))

; ---- Part 3: Exchanged control refuses native shortcut & runs its own rule ---
!(let* (($ex-def (gslt:definition-of "tests/langdef/basis/ListHigherOrderPrograms.module" "ExchangedReverse" LNil))
        ($prog "(= (ex-rev $xs) (reverse $xs))")
        ($u (gslt:unfolded-program $ex-def $prog))
        ($text (gslt:metta-text $u))
        ; ExchangedReverse keeps list unchanged: unfolded program MUST differ from `(reverse $xs)`!
        ($_1 (check-eq exchanged-reverse-not-native (binding:same $text $prog) False))
        ($_2 (check-eq exchanged-reverse-define (gslt:define &self $u) defined))
        ($q (gslt:expression-in-metta $ex-def $prog "(ex-rev (a b c))"))
        ($ans (collapse (let $v (gslt:answers &self $q) (repr $v))))
        ($_3 (check-eq exchanged-reverse-runs-own $ans ("(a b c)"))))
   (println! (PART_3_EXCHANGED_REFUSES_NATIVE_OK)))

; ---- Part 4: `HostWithFloats` and `PeTTaWithIntegers` compose cleanly -------
!(let* (($hf (gslt:read-theory-in "langdef/basis/Host.module" "HostWithFloats" LNil))
        ($pi (gslt:read-theory-in "langdef/basis/PeTTa.module" "PeTTaWithIntegers" LNil))
        ($_1 (check-eq host-with-floats-reads
               (case $hf (((gslt:theory-document "HostWithFloats" $_a $_b) True) ($_ False)))
               True))
        ($_2 (check-eq petta-with-integers-reads
               (case $pi (((gslt:theory-document "PeTTaWithIntegers" $_c $_d) True) ($_ False)))
               True))
        ; Guard against silent `(empty)` skipping checks: 18*4 + 1 + 14*2 + 3 + 2 = 106 checks!
        ($_3 (check-eq total-pass-count (get-state &pass-count) 106)))
   (println! (PART_4_FLOAT_THEORIES_AND_COUNT_OK)))

!(println! (UNFOLDED_HOST_WORDS_PASSED))
