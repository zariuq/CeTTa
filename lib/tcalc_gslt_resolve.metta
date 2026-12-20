; Parametric Valuation (V) & Resolver (R) library over Focus (F) engines and
; transactional commitment (tcalc:commit-first).
;
;   !(import! &self "lib/tcalc_gslt_resolve.metta")
;   !(tcalc:resolve-check PROFILE)
;       ; (tcalc:resolve-checked VALUATION RESOLVER EFFECTS BUDGET), or a refusal
;   !(tcalc:resolve PROFILE CANDIDATES)
;       ; (resolved NAME ANSWER GRADE WITNESS)
;       ; | (resolved-sample NAME ANSWER (Prob P) WITNESS)
;       ; | (resolved-join VALUE NAMES)
;       ; | (resolved-dist ((NAME PROB) ...) TOTAL-WEIGHT)
;       ; | (resolved-evidence (Ev POS NEG) (STV S C) NAMES)
;       ; | (resolve-pending NAME REASON)
;       ; | (resolve-unknown budget DECIDED-NAMES)
;       ; | (resolve-exhausted REASON)
;       ; | (resolve-commit-failed NAME)
;       ; | (tcalc:resolve-refused REASON DETAIL)
;
; Profile syntax:
;   (profile
;     (valuation boolean | tropical-min | tropical-max | powerset | stochastic | pln | (pln-scalar expected-utility))
;     (resolver first-commit | argmax | argmin | collect-join | distribution | (sample SEED) | map-mode | collapse-evidence)
;     (effects pure | speculative-commit | immediate-once)   ; optional, default speculative-commit
;     (on-commit-fail stop | retry-next)                     ; optional, default stop
;     (floor EPS)                                            ; optional, non-negative float (stochastic only, default 0.0)
;     (budget N))                                            ; optional, non-negative int (default 1000)
;
; Each candidate in CANDIDATES is:
;   (cand NAME GUARD GRADE PLAN ANSWER)
; where GUARD is one of:
;   (verdict (observed yes|no|unknown))
;   (obs-control OBS PATH THEORY LIB DECL SORT START)
;   (obs-cek OBS PATH THEORY LIB DECL SORT START)
;   (obs-logic PATH THEORY LIB DECL GOALS)

!(import! &self "tcalc_gslt_control.metta")
!(import! &self "tcalc_gslt_cek.metta")
!(import! &self "tcalc_gslt_logic.metta")

(= (res:refused $why $what) (tcalc:resolve-refused $why $what))

; ---- list & set helpers ----
(= (res:append LNil $ys) $ys)
(= (res:append (LCons $x $xs) $ys) (LCons $x (res:append $xs $ys)))
(= (res:reverse-acc LNil $acc) $acc)
(= (res:reverse-acc (LCons $x $xs) $acc) (res:reverse-acc $xs (LCons $x $acc)))
(= (res:reverse $xs) (res:reverse-acc $xs LNil))
(= (res:member $x LNil) False)
(= (res:member $x (LCons $y $ys)) (if (== $x $y) True (res:member $x $ys)))
(= (res:list-to-tuple LNil) ())
(= (res:list-to-tuple (LCons $x $xs)) (cons-atom $x (res:list-to-tuple $xs)))

(= (res:set-add $x LNil) (LCons $x LNil))
(= (res:set-add $x (LCons $y $ys))
   (if (== $x $y) (LCons $y $ys) (LCons $y (res:set-add $x $ys))))
(= (res:set-union $xs LNil) $xs)
(= (res:set-union $xs (LCons $y $ys)) (res:set-union (res:set-add $y $xs) $ys))

; ---- profile parser ----
; Parsed: (Profile VAL RES EFFECTS ONFAIL FLOOR BUDGET)
(= (res:parse-profile $prof)
   (if (and (== (get-metatype $prof) Expression) (not (== $prof ())))
       (let ($h $t) (decons-atom $prof)
         (if (== $h profile)
             (res:parse-entries (gslt:tuple-list $t) none none none none none none)
             (res:refused "a declaration that is not (profile ...)" $prof)))
       (res:refused "a declaration that is not (profile ...)" $prof)))

(= (res:parse-entries LNil $val $res $eff $onfail $flr $bud)
   (case (Pt $val $res)
     (((Pt (some $v) (some $r))
       (let* (($e (case $eff (((some $ev) $ev) (none speculative-commit))))
              ($of (case $onfail (((some $fv) $fv) (none stop))))
              ($fl (case $flr (((some $flv) $flv) (none 0.0))))
              ($b (case $bud (((some $bv) $bv) (none 1000)))))
         (res:validate-profile $v $r $e $of $flr $fl $b)))
      ($other (res:refused "a profile requires (valuation V) and (resolver R)" (Pt $val $res))))))

(= (res:parse-entries (LCons $e $es) $val $res $eff $onfail $flr $bud)
   (if (and (== (get-metatype $e) Expression) (not (== $e ())))
       (let ($h $t) (decons-atom $e)
         (let $args (gslt:tuple-list $t)
           (if (== $h valuation)
               (case $args
                 (((LCons $v LNil)
                   (case $val
                     ((none (if (res:valid-valuation $v)
                                (res:parse-entries $es (some $v) $res $eff $onfail $flr $bud)
                                (res:refused "unknown valuation algebra" $v)))
                      ((some $p) (res:refused "a profile repeats (valuation ...)" $e)))))
                  ($bad (res:refused "malformed (valuation ...) entry" $e))))
           (if (== $h resolver)
               (case $args
                 (((LCons $r LNil)
                   (case $res
                     ((none (if (res:valid-resolver $r)
                                (res:parse-entries $es $val (some $r) $eff $onfail $flr $bud)
                                (res:refused "unknown resolver" $r)))
                      ((some $p) (res:refused "a profile repeats (resolver ...)" $e)))))
                  ($bad (res:refused "malformed (resolver ...) entry" $e))))
           (if (== $h effects)
               (case $args
                 (((LCons $ef LNil)
                   (case $eff
                     ((none (if (or (== $ef pure) (or (== $ef speculative-commit) (== $ef immediate-once)))
                                (res:parse-entries $es $val $res (some $ef) $onfail $flr $bud)
                                (res:refused "effects must be pure, speculative-commit, or immediate-once" $ef)))
                      ((some $p) (res:refused "a profile repeats (effects ...)" $e)))))
                  ($bad (res:refused "malformed (effects ...) entry" $e))))
           (if (== $h on-commit-fail)
               (case $args
                 (((LCons $of LNil)
                   (case $onfail
                     ((none (if (or (== $of stop) (== $of retry-next))
                                (res:parse-entries $es $val $res $eff (some $of) $flr $bud)
                                (res:refused "on-commit-fail must be stop or retry-next" $of)))
                      ((some $p) (res:refused "a profile repeats (on-commit-fail ...)" $e)))))
                  ($bad (res:refused "malformed (on-commit-fail ...) entry" $e))))
           (if (== $h floor)
               (case $args
                 (((LCons $fl LNil)
                   (case $flr
                     ((none (if (and (== (get-metatype $fl) Grounded) (>= $fl 0.0))
                                (res:parse-entries $es $val $res $eff $onfail (some $fl) $bud)
                                (res:refused "floor must be a non-negative number" $fl)))
                      ((some $p) (res:refused "a profile repeats (floor ...)" $e)))))
                  ($bad (res:refused "malformed (floor ...) entry" $e))))
           (if (== $h budget)
               (case $args
                 (((LCons $b LNil)
                   (case $bud
                     ((none (if (and (== (get-metatype $b) Grounded) (>= $b 0))
                                (res:parse-entries $es $val $res $eff $onfail $flr (some $b))
                                (res:refused "budget must be a non-negative integer" $b)))
                      ((some $p) (res:refused "a profile repeats (budget ...)" $e)))))
                  ($bad (res:refused "malformed (budget ...) entry" $e))))
               (res:refused "an unknown or malformed profile entry" $e)))))))))
       (res:refused "an unknown or malformed profile entry" $e)))

(= (res:valid-valuation $v)
   (case $v
     ((boolean True)
      (tropical-min True)
      (tropical-max True)
      (powerset True)
      (stochastic True)
      (pln True)
      ((pln-scalar expected-utility) True)
      ($o False))))

(= (res:valid-resolver $r)
   (case $r
     ((first-commit True)
      (argmax True)
      (argmin True)
      (collect-join True)
      (distribution True)
      ((sample $seed) (and (== (get-metatype $seed) Grounded) (>= $seed 0)))
      (map-mode True)
      (collapse-evidence True)
      ($o False))))

(= (res:is-sample $r) (case $r (((sample $s) True) ($o False))))
(= (res:is-lifted-aggregator $r)
   (or (== $r collect-join) (or (== $r distribution) (== $r collapse-evidence))))

; ---- static attainability & algebraic compatibility check ----
(= (res:validate-profile $v $r $e $of $flrOpt $fl $b)
   (if (and (not (== $flrOpt none)) (not (== $v stochastic)))
       (res:refused "floor is only valid on stochastic valuation" (Pt $v $fl))
       (case $v
         ((boolean
           (if (or (== $r first-commit) (or (== $r argmax) (== $r collect-join)))
               (Ok (Profile $v $r $e $of $fl $b))
               (res:refused "resolver incompatible with boolean valuation" (Pt $v $r))))
          (tropical-min
           (if (or (== $r first-commit) (or (== $r argmin) (== $r collect-join)))
               (Ok (Profile $v $r $e $of $fl $b))
               (if (== $r argmax)
                   (res:refused "tropical-min optimizes minimum cost; use argmin or tropical-max" (Pt $v $r))
                   (res:refused "resolver incompatible with tropical-min valuation" (Pt $v $r)))))
          (tropical-max
           (if (or (== $r first-commit) (or (== $r argmax) (== $r collect-join)))
               (Ok (Profile $v $r $e $of $fl $b))
               (if (== $r argmin)
                   (res:refused "tropical-max optimizes maximum score; use argmax or tropical-min" (Pt $v $r))
                   (res:refused "resolver incompatible with tropical-max valuation" (Pt $v $r)))))
          (powerset
           (if (or (== $r argmax) (== $r argmin))
               (res:refused "point selection requires a totally ordered valuation" (Pt $v $r))
               (if (or (== $r collect-join) (== $r first-commit))
                   (Ok (Profile $v $r $e $of $fl $b))
                   (res:refused "resolver incompatible with powerset valuation" (Pt $v $r)))))
          (stochastic
           (if (or (== $r argmax) (== $r argmin))
               (res:refused "weighted sum on stochastic measure is not point-selectable; use distribution, (sample SEED), or explicit map-mode" (Pt $v $r))
               (if (or (== $r distribution) (or (res:is-sample $r) (or (== $r map-mode) (== $r first-commit))))
                   (Ok (Profile $v $r $e $of $fl $b))
                   (res:refused "resolver incompatible with stochastic valuation" (Pt $v $r)))))
          (pln
           (if (or (== $r argmax) (== $r argmin))
               (res:refused "point selection on raw PLN truth values requires a scalarizing valuation (pln-scalar expected-utility)" (Pt $v $r))
               (if (or (== $r collapse-evidence) (== $r first-commit))
                   (Ok (Profile $v $r $e $of $fl $b))
                   (res:refused "resolver incompatible with raw PLN valuation" (Pt $v $r)))))
          ((pln-scalar expected-utility)
           (if (or (== $r argmax) (or (== $r first-commit) (== $r collect-join)))
               (Ok (Profile $v $r $e $of $fl $b))
               (res:refused "resolver incompatible with pln-scalar valuation" (Pt $v $r))))))))

; ---- grade validation & scoring ----
(= (res:valid-prob $x) (and (== (get-metatype $x) Grounded) (and (>= $x 0.0) (<= $x 1.0))))
(= (res:valid-nonneg $x) (and (== (get-metatype $x) Grounded) (>= $x 0.0)))

; Returns (Ok NORM-GRADE) or refusal
(= (res:check-grade $v $g)
   (case $v
     ((boolean
       (if (or (== $g True) (== $g False))
           (Ok $g)
           (res:refused "boolean grade must be True or False" $g)))
      (tropical-min
       (case $g
         (((Cost $c) (if (== (get-metatype $c) Grounded) (Ok (Adjusted $c raw $c offset 0)) (res:refused "tropical-min Cost must be numeric" $g)))
          ((CostOffset $raw $off)
           (if (and (== (get-metatype $raw) Grounded) (== (get-metatype $off) Grounded))
               (Ok (Adjusted (+ $raw $off) raw $raw offset $off))
               (res:refused "tropical-min CostOffset must be numeric" $g)))
          ($o (res:refused "tropical-min grade must be (Cost N) or (CostOffset RAW OFF)" $g)))))
      (tropical-max
       (case $g
         (((Score $s) (if (== (get-metatype $s) Grounded) (Ok (Adjusted $s raw $s offset 0)) (res:refused "tropical-max Score must be numeric" $g)))
          ((ScoreOffset $raw $off)
           (if (and (== (get-metatype $raw) Grounded) (== (get-metatype $off) Grounded))
               (Ok (Adjusted (+ $raw $off) raw $raw offset $off))
               (res:refused "tropical-max ScoreOffset must be numeric" $g)))
          ($o (res:refused "tropical-max grade must be (Score N) or (ScoreOffset RAW OFF)" $g)))))
      (powerset
       (case $g
         (((Set $elems)
           (if (== (get-metatype $elems) Expression)
               (Ok (Set (res:list-to-tuple (res:set-union LNil (gslt:tuple-list $elems)))))
               (res:refused "powerset grade must be (Set (E ...))" $g)))
          ($o (res:refused "powerset grade must be (Set (E ...))" $g)))))
      (stochastic
       (case $g
         (((Weight $w)
           (if (res:valid-nonneg $w) (Ok (Weight $w)) (res:refused "stochastic weight must be non-negative" $g)))
          ($o (res:refused "stochastic grade must be (Weight W)" $g)))))
      (pln
       (case $g
         (((Ev $p $n)
           (if (and (res:valid-nonneg $p) (res:valid-nonneg $n))
               (Ok (Ev $p $n))
               (res:refused "PLN evidence counts must be non-negative" $g)))
          ((STV $s $c)
           (if (and (res:valid-prob $s) (res:valid-prob $c))
               (Ok (STV $s $c))
               (res:refused "PLN STV strength and confidence must lie in [0, 1]" $g)))
          ($o (res:refused "PLN grade must be (Ev P N) or (STV S C)" $g)))))
      ((pln-scalar expected-utility)
       (case $g
         (((STV $s $c)
           (if (and (res:valid-prob $s) (res:valid-prob $c))
               (Ok (Utility (* $s $c) from (STV $s $c)))
               (res:refused "PLN STV strength and confidence must lie in [0, 1]" $g)))
          ((Ev $p $n)
           (if (and (res:valid-nonneg $p) (res:valid-nonneg $n))
               (let $tot (+ $p $n)
                 (if (<= $tot 0.0)
                     (Ok (Utility 0.0 from (STV 0.5 0.0)))
                     (let* (($s (/ $p $tot)) ($c (/ $tot (+ $tot 1.0))))
                       (Ok (Utility (* $s $c) from (STV $s $c))))))
               (res:refused "PLN evidence counts must be non-negative" $g)))
          ($o (res:refused "pln-scalar grade must be (STV S C) or (Ev P N)" $g))))))))

; Validate candidate list: (LCons (Cand NAME GUARD NORM-GRADE PLAN ANSWER) ...)
(= (res:validate-cands $v $r $e LNil) (Ok LNil))
(= (res:validate-cands $v $r $e (LCons $c $cs))
   (case $c
     (((cand $name $guard $grade $plan $answer)
       (if (and (or (== $e pure) (res:is-lifted-aggregator $r)) (not (== $plan ())))
           (res:refused "non-empty effect plan refused under pure or lifted-aggregator resolver" (Pt $name $r $e))
           (case (res:check-grade $v $grade)
             (((Ok $ng)
               (case (res:validate-cands $v $r $e $cs)
                 (((Ok $rest) (Ok (LCons (Cand $name $guard $ng $plan $answer) $rest))) ($bad $bad))))
              ($bad $bad)))))
      ($other (res:refused "malformed candidate (expected (cand NAME GUARD GRADE PLAN ANSWER))" $c)))))

; ---- unified guard evaluation across all 4 Focus (F) engines ----
; Returns: (GYes WITNESS) | (GNo) | (GPending REASON) | refusal
(= (res:eval-guard $g)
   (case $g
     (((verdict $v) (res:from-obs $v))
      ((obs-control $obs $path $theory $lib $decl $sort $start)
       (res:from-obs (tcalc:control-observe $obs $path $theory $lib $decl $sort $start)))
      ((obs-cek $obs $path $theory $lib $decl $sort $start)
       (res:from-obs (tcalc:cek-observe $obs $path $theory $lib $decl $sort $start)))
      ((obs-logic $path $theory $lib $decl $goals)
       (res:from-logic (tcalc:logic-query $path $theory $lib $decl $goals)))
      ((obs-profile $ready $query)
       (res:from-profile (tcalc:profile-observe $ready $query)))
      ($other (res:refused "unknown candidate guard form" $g)))))

(= (res:from-profile $v)
   (case $v
     (((profile-verdict yes $w) (GYes $w))
      ((profile-verdict no $u) (GNo))
      ((profile-verdict pending $why) (GPending $why))
      ($refused $refused))))

(= (res:from-obs $v)
   (case $v
     (((observed yes) (GYes ()))
      ((observed yes $d) (GYes $d))
      ((observed no) (GNo))
      ((observed no $d) (GNo))
      ((observed unknown) (GPending unknown))
      ((observed unknown $d) (GPending unknown))
      ($refused $refused))))

(= (res:from-logic $v)
   (case $v
     (((logic-proved $w) (GYes $w))
      ((logic-no) (GNo))
      ((logic-floundered $rem) (GPending floundered))
      ((logic-unknown $r) (GPending unknown))
      ($refused $refused))))

; ---- plan execution under effects policy ----
; Returns: (PlanOk VAL) | PlanFail
(= (res:exec-plan pure $plan $answer) (PlanOk $answer))
(= (res:exec-plan speculative-commit $plan $answer)
   (let $got (collapse (once (tcalc:commit-first $plan $answer)))
     (if (== $got ()) PlanFail (let ($first $more) (decons-atom $got) (PlanOk $first)))))
(= (res:exec-plan immediate-once $plan $answer)
   (if (tc-control:valid $plan)
       (let $got (collapse (once (logic:imm-walk $plan $answer)))
         (if (== $got ()) PlanFail (let ($first $more) (decons-atom $got) (PlanOk $first))))
       (Error $plan InvalidTransformPlan)))

; ---- ordered first-commit ----
(= (res:run-first $eff LNil $bud $decided) (resolve-exhausted none))
(= (res:run-first $eff (LCons (Cand $name $guard $ng $plan $answer) $more) $bud $decided)
   (if (<= $bud 0)
       (resolve-unknown budget (res:list-to-tuple (res:reverse $decided)))
       (case (res:eval-guard $guard)
         (((GYes $w)
           (case (res:exec-plan $eff $plan $answer)
             (((PlanOk $val) (resolved $name $val $ng $w))
              (PlanFail (res:run-first $eff $more (- $bud 1) (LCons $name $decided))))))
          ((GNo) (res:run-first $eff $more (- $bud 1) (LCons $name $decided)))
          ((GPending $why) (resolve-pending $name $why))
          ($refused $refused)))))

; ---- global guard evaluation with LEST budget ----
; Returns: (AllEval (LCons (Enabled NAME NG PLAN ANSWER WITNESS) ...))
;        | (EvalPending NAME WHY)
;        | (EvalBudget DECIDED)
;        | refusal
(= (res:eval-all LNil $bud $decided $acc) (AllEval (res:reverse $acc)))
(= (res:eval-all (LCons (Cand $name $guard $ng $plan $answer) $more) $bud $decided $acc)
   (if (<= $bud 0)
       (EvalBudget (res:list-to-tuple (res:reverse $decided)))
       (case (res:eval-guard $guard)
         (((GYes $w)
           (res:eval-all $more (- $bud 1) (LCons $name $decided)
                         (LCons (Enabled $name $ng $plan $answer $w) $acc)))
          ((GNo)
           (res:eval-all $more (- $bud 1) (LCons $name $decided) $acc))
          ((GPending $why) (EvalPending $name $why))
          ($refused $refused)))))

; ---- scalar key extraction & stable insertion sort (preserving declared order on ties!) ----
(= (res:scalar-key $v $ng)
   (case $v
     ((boolean (if (== $ng True) 1 0))
      (tropical-min (case $ng (((Adjusted $adj raw $raw offset $off) $adj))))
      (tropical-max (case $ng (((Adjusted $adj raw $raw offset $off) $adj))))
      (stochastic (case $ng (((Weight $w) $w))))
      ((pln-scalar expected-utility) (case $ng (((Utility $u from $stv) $u)))))))

; dir = max (strictly greater beats) or min (strictly less beats); ties preserve earlier candidate!
(= (res:beats $dir $kNew $kOld)
   (if (== $dir max) (> $kNew $kOld) (< $kNew $kOld)))

(= (res:insert-ranked $dir $v $item LNil) (LCons $item LNil))
(= (res:insert-ranked $dir $v (Enabled $n1 $g1 $p1 $a1 $w1) (LCons (Enabled $n2 $g2 $p2 $a2 $w2) $rest))
   (if (res:beats $dir (res:scalar-key $v $g1) (res:scalar-key $v $g2))
       (LCons (Enabled $n1 $g1 $p1 $a1 $w1) (LCons (Enabled $n2 $g2 $p2 $a2 $w2) $rest))
       (LCons (Enabled $n2 $g2 $p2 $a2 $w2) (res:insert-ranked $dir $v (Enabled $n1 $g1 $p1 $a1 $w1) $rest))))

(= (res:rank-all $dir $v LNil $acc) $acc)
(= (res:rank-all $dir $v (LCons $x $xs) $acc)
   (res:rank-all $dir $v $xs (res:insert-ranked $dir $v $x $acc)))

(= (res:commit-ranked $eff $onfail LNil) (resolve-exhausted none))
(= (res:commit-ranked $eff $onfail (LCons (Enabled $name $ng $plan $answer $w) $more))
   (case (res:exec-plan $eff $plan $answer)
     (((PlanOk $val) (resolved $name $val $ng $w))
      (PlanFail
       (if (== $onfail retry-next)
           (if (== $more LNil) (resolve-commit-failed $name) (res:commit-ranked $eff $onfail $more))
           (resolve-commit-failed $name))))))

; ---- lifted aggregators ----
(= (res:enabled-names LNil) LNil)
(= (res:enabled-names (LCons (Enabled $n $g $p $a $w) $xs)) (LCons $n (res:enabled-names $xs)))

; collect-join
(= (res:join-values boolean $acc LNil) $acc)
(= (res:join-values boolean $acc (LCons (Enabled $n $g $p $a $w) $xs))
   (res:join-values boolean (or $acc $g) $xs))

(= (res:join-values powerset $acc LNil) (Set (res:list-to-tuple $acc)))
(= (res:join-values powerset $acc (LCons (Enabled $n (Set $es) $p $a $w) $xs))
   (res:join-values powerset (res:set-union $acc (gslt:tuple-list $es)) $xs))

(= (res:join-min $cur LNil) $cur)
(= (res:join-min $cur (LCons (Enabled $n (Adjusted $adj raw $r offset $o) $p $a $w) $xs))
   (if (< $adj $cur) (res:join-min $adj $xs) (res:join-min $cur $xs)))

(= (res:join-max $cur LNil) $cur)
(= (res:join-max $cur (LCons (Enabled $n $g $p $a $w) $xs))
   (let $k (case $g (((Adjusted $adj raw $r offset $o) $adj) ((Utility $u from $stv) $u)))
     (if (> $k $cur) (res:join-max $k $xs) (res:join-max $cur $xs))))

(= (res:do-collect-join $v (LCons (Enabled $n0 $g0 $p0 $a0 $w0) $rest))
   (let $names (res:list-to-tuple (res:enabled-names (LCons (Enabled $n0 $g0 $p0 $a0 $w0) $rest)))
     (case $v
       ((boolean (resolved-join (res:join-values boolean False (LCons (Enabled $n0 $g0 $p0 $a0 $w0) $rest)) $names))
        (powerset (resolved-join (res:join-values powerset LNil (LCons (Enabled $n0 $g0 $p0 $a0 $w0) $rest)) $names))
        (tropical-min
         (case $g0
           (((Adjusted $adj0 raw $r0 offset $o0)
             (resolved-join (Cost (res:join-min $adj0 $rest)) $names)))))
        (tropical-max
         (case $g0
           (((Adjusted $adj0 raw $r0 offset $o0)
             (resolved-join (Score (res:join-max $adj0 $rest)) $names)))))
        ((pln-scalar expected-utility)
         (case $g0
           (((Utility $u0 from $stv0)
             (resolved-join (Score (res:join-max $u0 $rest)) $names)))))))))

; stochastic distribution & deterministic Gillespie / inverse-CDF sampler
(= (res:total-weight $fl LNil) 0.0)
(= (res:total-weight $fl (LCons (Enabled $n (Weight $w) $p $a $wt) $xs))
   (+ (+ $w $fl) (res:total-weight $fl $xs)))

(= (res:norm-dist $fl $tot LNil) LNil)
(= (res:norm-dist $fl $tot (LCons (Enabled $n (Weight $w) $p $a $wt) $xs))
   (LCons ($n (/ (+ $w $fl) $tot)) (res:norm-dist $fl $tot $xs)))

(= (res:do-distribution $fl $enabled)
   (let $tot (res:total-weight $fl $enabled)
     (if (<= $tot 0.0)
         (resolve-exhausted zero-weight)
         (resolved-dist (res:list-to-tuple (res:norm-dist $fl $tot $enabled)) $tot))))

; Deterministic LCG in [0.0, 1.0) from integer seed
(= (res:seed-unit $seed)
   (let $h (% (+ (* 1103515245 $seed) 12345) 1000000)
     (/ (+ 0.0 $h) 1000000.0)))

(= (res:pick-cdf $fl $tot $u $cum (LCons (Enabled $n (Weight $w) $p $a $wt) LNil))
   (PickedS (Enabled $n (Weight $w) $p $a $wt) (/ (+ $w $fl) $tot)))
(= (res:pick-cdf $fl $tot $u $cum (LCons (Enabled $n (Weight $w) $p $a $wt) (LCons $next $more)))
   (let* (($prob (/ (+ $w $fl) $tot))
          ($cum1 (+ $cum $prob)))
     (if (and (> $prob 0.0) (< $u $cum1))
         (PickedS (Enabled $n (Weight $w) $p $a $wt) $prob)
         (res:pick-cdf $fl $tot $u $cum1 (LCons $next $more)))))

(= (res:do-sample $eff $fl $seed $enabled)
   (let $tot (res:total-weight $fl $enabled)
     (if (<= $tot 0.0)
         (resolve-exhausted zero-weight)
         (let $u (res:seed-unit $seed)
           (case (res:pick-cdf $fl $tot $u 0.0 $enabled)
             (((PickedS (Enabled $n $g $p $a $w) $prob)
               (case (res:exec-plan $eff $p $a)
                 (((PlanOk $val) (resolved-sample $n $val (Prob $prob) $w))
                  (PlanFail (resolve-commit-failed $n)))))))))))

; PLN evidence pooling / revision (supports (Ev P N) and converts (STV S C) via k=1)
(= (res:to-ev $g)
   (case $g
     (((Ev $p $n) (Ev $p $n))
      ((STV $s $c)
       (if (>= $c 1.0)
           (Ev (* $s 1000.0) (* (- 1.0 $s) 1000.0))
           (let $tot (/ $c (- 1.0 $c))
             (Ev (* $s $tot) (* (- 1.0 $s) $tot))))))))

(= (res:pool-ev LNil $pAcc $nAcc) (Ev $pAcc $nAcc))
(= (res:pool-ev (LCons (Enabled $n $g $p $a $w) $xs) $pAcc $nAcc)
   (case (res:to-ev $g)
     (((Ev $ep $en) (res:pool-ev $xs (+ $pAcc $ep) (+ $nAcc $en))))))

(= (res:do-collapse-evidence $enabled)
   (let $names (res:list-to-tuple (res:enabled-names $enabled))
     (case (res:pool-ev $enabled 0.0 0.0)
       (((Ev $p $n)
         (let $tot (+ $p $n)
           (if (<= $tot 0.0)
               (resolved-evidence (Ev 0.0 0.0) (STV 0.5 0.0) $names)
               (let* (($s (/ $p $tot)) ($c (/ $tot (+ $tot 1.0))))
                 (resolved-evidence (Ev $p $n) (STV $s $c) $names)))))))))

; ---- dispatch global resolver ----
(= (res:run-global (Profile $v $r $e $of $fl $b) $cands)
   (case (res:eval-all $cands $b LNil LNil)
     (((EvalPending $name $why) (resolve-pending $name $why))
      ((EvalBudget $decided) (resolve-unknown budget $decided))
      ((AllEval LNil) (resolve-exhausted none))
      ((AllEval $enabled)
       (if (== $r argmax)
           (res:commit-ranked $e $of (res:rank-all max $v $enabled LNil))
       (if (== $r argmin)
           (res:commit-ranked $e $of (res:rank-all min $v $enabled LNil))
       (if (== $r map-mode)
           (res:commit-ranked $e $of (res:rank-all max $v $enabled LNil))
       (if (== $r collect-join)
           (res:do-collect-join $v $enabled)
       (if (== $r distribution)
           (res:do-distribution $fl $enabled)
       (if (== $r collapse-evidence)
           (res:do-collapse-evidence $enabled)
           (case $r
             (((sample $seed) (res:do-sample $e $fl $seed $enabled))
              ($other (res:refused "unhandled resolver" $r)))))))))))
      ($refused $refused))))

; ---- public entrypoints ----
(= (tcalc:resolve-check $profile)
   (case (res:parse-profile $profile)
     (((Ok (Profile $v $r $e $of $fl $b)) (tcalc:resolve-checked $v $r $e $b))
      ($bad $bad))))

(: tcalc:resolve (-> Atom Atom %Undefined%))
(= (tcalc:resolve $profile $candsTuple)
   (if (not (== (get-metatype $candsTuple) Expression))
       (res:refused "candidates must be an expression tuple" $candsTuple)
       (case (res:parse-profile $profile)
         (((Ok (Profile $v $r $e $of $fl $b))
           (case (res:validate-cands $v $r $e (gslt:tuple-list $candsTuple))
             (((Ok $cands)
               (if (== $r first-commit)
                   (res:run-first $e $cands $b LNil)
                   (res:run-global (Profile $v $r $e $of $fl $b) $cands)))
              ($bad $bad))))
          ($bad $bad)))))
