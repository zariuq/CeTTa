; ---- list & set helpers ----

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
             (tcalc:resolve-invalid "a declaration that is not (profile ...)" $prof)))
       (tcalc:resolve-invalid "a declaration that is not (profile ...)" $prof)))

(= (res:parse-entries LNil $val $res $eff $onfail $flr $bud)
   (case (Pt $val $res)
     (((Pt (some $v) (some $r))
       (let* (($e (case $eff (((some $ev) $ev) (none speculative-commit))))
              ($of (case $onfail (((some $fv) $fv) (none stop))))
              ($fl (case $flr (((some $flv) $flv) (none 0.0))))
              ($b (case $bud (((some $bv) $bv) (none 1000)))))
         (res:validate-profile $v $r $e $of $flr $fl $b)))
      ($other (tcalc:resolve-invalid "a profile requires (valuation V) and (resolver R)" (Pt $val $res))))))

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
                                (gslt:no-reading ("unknown valuation algebra" $v))))
                      ((some $p) (tcalc:resolve-invalid "a profile repeats (valuation ...)" $e)))))
                  ($bad (tcalc:resolve-invalid "malformed (valuation ...) entry" $e))))
           (if (== $h resolver)
               (case $args
                 (((LCons $r LNil)
                   (case $res
                     ((none (if (res:valid-resolver $r)
                                (res:parse-entries $es $val (some $r) $eff $onfail $flr $bud)
                                (case $r
                                  (((sample $seed) (tcalc:resolve-invalid "sample seed must be non-negative" $seed))
                                   ($_ (gslt:no-reading (resolver $r)))))))
                      ((some $p) (tcalc:resolve-invalid "a profile repeats (resolver ...)" $e)))))
                  ($bad (tcalc:resolve-invalid "malformed (resolver ...) entry" $e))))
           (if (== $h effects)
               (case $args
                 (((LCons $ef LNil)
                   (case $eff
                     ((none (if (or (== $ef pure) (or (== $ef speculative-commit) (== $ef immediate-once)))
                                (res:parse-entries $es $val $res (some $ef) $onfail $flr $bud)
                                (tcalc:resolve-invalid "effects must be pure, speculative-commit, or immediate-once" $ef)))
                      ((some $p) (tcalc:resolve-invalid "a profile repeats (effects ...)" $e)))))
                  ($bad (tcalc:resolve-invalid "malformed (effects ...) entry" $e))))
           (if (== $h on-commit-fail)
               (case $args
                 (((LCons $of LNil)
                   (case $onfail
                     ((none (if (or (== $of stop) (== $of retry-next))
                                (res:parse-entries $es $val $res $eff (some $of) $flr $bud)
                                (tcalc:resolve-invalid "on-commit-fail must be stop or retry-next" $of)))
                      ((some $p) (tcalc:resolve-invalid "a profile repeats (on-commit-fail ...)" $e)))))
                  ($bad (tcalc:resolve-invalid "malformed (on-commit-fail ...) entry" $e))))
           (if (== $h floor)
               (case $args
                 (((LCons $fl LNil)
                   (case $flr
                     ((none (if (res:valid-nonneg $fl)
                                (res:parse-entries $es $val $res $eff $onfail (some $fl) $bud)
                                (tcalc:resolve-invalid "floor must be a non-negative number" $fl)))
                      ((some $p) (tcalc:resolve-invalid "a profile repeats (floor ...)" $e)))))
                  ($bad (tcalc:resolve-invalid "malformed (floor ...) entry" $e))))
           (if (== $h budget)
               (case $args
                 (((LCons $b LNil)
                   (case $bud
                     ((none (if (res:valid-nonneg $b)
                                (res:parse-entries $es $val $res $eff $onfail $flr (some $b))
                                (tcalc:resolve-invalid "budget must be a non-negative integer" $b)))
                      ((some $p) (tcalc:resolve-invalid "a profile repeats (budget ...)" $e)))))
                  ($bad (tcalc:resolve-invalid "malformed (budget ...) entry" $e))))
               (tcalc:resolve-invalid "an unknown or malformed profile entry" $e)))))))))
       (tcalc:resolve-invalid "an unknown or malformed profile entry" $e)))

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
      ((sample $seed) (res:valid-nonneg $seed))
      (map-mode True)
      (collapse-evidence True)
      ($o False))))

(= (res:is-sample $r) (case $r (((sample $s) True) ($o False))))
(= (res:is-lifted-aggregator $r)
   (or (== $r collect-join) (or (== $r distribution) (== $r collapse-evidence))))

; ---- static attainability & algebraic compatibility check ----
(= (res:validate-profile $v $r $e $of $flrOpt $fl $b)
   (if (and (not (== $flrOpt none)) (not (== $v stochastic)))
       (tcalc:resolve-invalid "floor is only valid on stochastic valuation" (Pt $v $fl))
       (case $v
         ((boolean
           (if (or (== $r first-commit) (or (== $r argmax) (== $r collect-join)))
               (Ok (Profile $v $r $e $of $fl $b))
               (tcalc:resolve-invalid "resolver incompatible with boolean valuation" (Pt $v $r))))
          (tropical-min
           (if (or (== $r first-commit) (or (== $r argmin) (== $r collect-join)))
               (Ok (Profile $v $r $e $of $fl $b))
               (if (== $r argmax)
                   (tcalc:resolve-invalid "tropical-min optimizes minimum cost; use argmin or tropical-max" (Pt $v $r))
                   (tcalc:resolve-invalid "resolver incompatible with tropical-min valuation" (Pt $v $r)))))
          (tropical-max
           (if (or (== $r first-commit) (or (== $r argmax) (== $r collect-join)))
               (Ok (Profile $v $r $e $of $fl $b))
               (if (== $r argmin)
                   (tcalc:resolve-invalid "tropical-max optimizes maximum score; use argmax or tropical-min" (Pt $v $r))
                   (tcalc:resolve-invalid "resolver incompatible with tropical-max valuation" (Pt $v $r)))))
          (powerset
           (if (or (== $r argmax) (== $r argmin))
               (tcalc:resolve-invalid "point selection requires a totally ordered valuation" (Pt $v $r))
               (if (or (== $r collect-join) (== $r first-commit))
                   (Ok (Profile $v $r $e $of $fl $b))
                   (tcalc:resolve-invalid "resolver incompatible with powerset valuation" (Pt $v $r)))))
          (stochastic
           (if (or (== $r argmax) (== $r argmin))
               (tcalc:resolve-invalid "weighted sum on stochastic measure is not point-selectable; use distribution, (sample SEED), or explicit map-mode" (Pt $v $r))
               (if (or (== $r distribution) (or (res:is-sample $r) (or (== $r map-mode) (== $r first-commit))))
                   (Ok (Profile $v $r $e $of $fl $b))
                   (tcalc:resolve-invalid "resolver incompatible with stochastic valuation" (Pt $v $r)))))
          (pln
           (if (or (== $r argmax) (== $r argmin))
               (tcalc:resolve-invalid "point selection on raw PLN truth values requires a scalarizing valuation (pln-scalar expected-utility)" (Pt $v $r))
               (if (or (== $r collapse-evidence) (== $r first-commit))
                   (Ok (Profile $v $r $e $of $fl $b))
                   (tcalc:resolve-invalid "resolver incompatible with raw PLN valuation" (Pt $v $r)))))
          ((pln-scalar expected-utility)
           (if (or (== $r argmax) (or (== $r first-commit) (== $r collect-join)))
               (Ok (Profile $v $r $e $of $fl $b))
               (tcalc:resolve-invalid "resolver incompatible with pln-scalar valuation" (Pt $v $r))))))))

; ---- grade validation & scoring ----
; `and` evaluates both operands, so the comparisons stand inside the test.
(= (res:valid-prob $x) (if (== (get-type $x) Number) (and (>= $x 0.0) (<= $x 1.0)) False))
(= (res:valid-nonneg $x) (if (== (get-type $x) Number) (>= $x 0.0) False))

; Returns (Ok NORM-GRADE) or a diagnostic
(= (res:check-grade $v $g)
   (case $v
     ((boolean
       (if (or (gslt:same $g True) (gslt:same $g False))
           (Ok $g)
           (tcalc:resolve-invalid "boolean grade must be True or False" $g)))
      (tropical-min
       (case $g
         (((Cost $c) (if (== (get-metatype $c) Grounded) (Ok (Adjusted $c raw $c offset 0)) (tcalc:resolve-invalid "tropical-min Cost must be numeric" $g)))
          ((CostOffset $raw $off)
           (if (and (== (get-metatype $raw) Grounded) (== (get-metatype $off) Grounded))
               (Ok (Adjusted (+ $raw $off) raw $raw offset $off))
               (tcalc:resolve-invalid "tropical-min CostOffset must be numeric" $g)))
          ($o (tcalc:resolve-invalid "tropical-min grade must be (Cost N) or (CostOffset RAW OFF)" $g)))))
      (tropical-max
       (case $g
         (((Score $s) (if (== (get-metatype $s) Grounded) (Ok (Adjusted $s raw $s offset 0)) (tcalc:resolve-invalid "tropical-max Score must be numeric" $g)))
          ((ScoreOffset $raw $off)
           (if (and (== (get-metatype $raw) Grounded) (== (get-metatype $off) Grounded))
               (Ok (Adjusted (+ $raw $off) raw $raw offset $off))
               (tcalc:resolve-invalid "tropical-max ScoreOffset must be numeric" $g)))
          ($o (tcalc:resolve-invalid "tropical-max grade must be (Score N) or (ScoreOffset RAW OFF)" $g)))))
      (powerset
       (case $g
         (((Set $elems)
           (if (== (get-metatype $elems) Expression)
               (Ok (Set (gslt:list-to-tuple (res:set-union LNil (gslt:tuple-list $elems)))))
               (tcalc:resolve-invalid "powerset grade must be (Set (E ...))" $g)))
          ($o (tcalc:resolve-invalid "powerset grade must be (Set (E ...))" $g)))))
      (stochastic
       (case $g
         (((Weight $w)
           (if (res:valid-nonneg $w) (Ok (Weight $w)) (tcalc:resolve-invalid "stochastic weight must be non-negative" $g)))
          ($o (tcalc:resolve-invalid "stochastic grade must be (Weight W)" $g)))))
      (pln
       (case $g
         (((Ev $p $n)
           (if (and (res:valid-nonneg $p) (res:valid-nonneg $n))
               (Ok (Ev $p $n))
               (tcalc:resolve-invalid "PLN evidence counts must be non-negative" $g)))
          ((STV $s $c)
           (if (and (res:valid-prob $s) (res:valid-prob $c))
               (Ok (STV $s $c))
               (tcalc:resolve-invalid "PLN STV strength and confidence must lie in [0, 1]" $g)))
          ($o (tcalc:resolve-invalid "PLN grade must be (Ev P N) or (STV S C)" $g)))))
      ((pln-scalar expected-utility)
       (case $g
         (((STV $s $c)
           (if (and (res:valid-prob $s) (res:valid-prob $c))
               (Ok (Utility (* $s $c) from (STV $s $c)))
               (tcalc:resolve-invalid "PLN STV strength and confidence must lie in [0, 1]" $g)))
          ((Ev $p $n)
           (if (and (res:valid-nonneg $p) (res:valid-nonneg $n))
               (let $tot (+ $p $n)
                 (if (<= $tot 0.0)
                     (Ok (Utility 0.0 from (STV 0.5 0.0)))
                     (let* (($s (/ (+ 0.0 $p) $tot)) ($c (/ $tot (+ $tot 1.0))))
                       (Ok (Utility (* $s $c) from (STV $s $c))))))
               (tcalc:resolve-invalid "PLN evidence counts must be non-negative" $g)))
          ($o (tcalc:resolve-invalid "pln-scalar grade must be (STV S C) or (Ev P N)" $g))))))))

; Validate candidate list: (LCons (Cand NAME GUARD NORM-GRADE PLAN ANSWER) ...)
(= (res:validate-cands $v $r $e LNil) (Ok LNil))
(= (res:validate-cands $v $r $e (LCons $c $cs))
   (case $c
     (((cand $name $guard $grade $plan $answer)
       (if (and (or (== $e pure) (res:is-lifted-aggregator $r)) (not (== $plan ())))
           (tcalc:resolve-invalid "non-empty effect plan conflicts with a pure or lifted-aggregator resolver" (Pt $name $r $e))
           (case (res:check-grade $v $grade)
             (((Ok $ng)
               (case (res:validate-cands $v $r $e $cs)
                 (((Ok $rest) (Ok (LCons (Cand $name $guard $ng $plan $answer) $rest))) ($bad $bad))))
              ($bad $bad)))))
      ($other (tcalc:resolve-invalid "malformed candidate (expected (cand NAME GUARD GRADE PLAN ANSWER))" $c)))))

; ---- unified guard evaluation across all 4 Focus (F) engines ----
; Returns: (GYes WITNESS) | (GNo) | (GPending REASON) | diagnostic
(= (res:eval-guard $g)
   (case $g
     (((verdict $v) (res:from-obs $v))
      ((obs-control $obs $path $theory $lib $decl $sort $start)
       (res:from-obs (execution:control-observe $obs $path $theory $lib $decl $sort $start)))
      ((obs-cek $obs $path $theory $lib $decl $sort $start)
       (res:from-obs (execution:cek-observe $obs $path $theory $lib $decl $sort $start)))
      ((obs-logic $path $theory $lib $decl $goals)
       (res:from-logic (execution:logic-query $path $theory $lib $decl $goals)))
      ((obs-profile $ready $query)
       (res:from-profile (execution:profile-observe $ready $query)))
      ($other (tcalc:resolve-invalid "unknown candidate guard form" $g)))))

(= (res:from-profile $v)
   (case $v
     (((profile-verdict yes $w) (GYes $w))
      ((profile-verdict no $u) (GNo))
      ((profile-verdict pending $why) (GPending $why))
      ($otherResult $otherResult))))

(= (res:from-obs $v)
   (case $v
     (((observed yes) (GYes ()))
      ((observed yes $d) (GYes $d))
      ((observed no) (GNo))
      ((observed no $d) (GNo))
      ((observed unknown) (GPending unknown))
      ((observed unknown $d) (GPending unknown))
      ($otherResult $otherResult))))

(= (res:from-logic $v)
   (case $v
     (((logic-proved $w) (GYes $w))
      ((logic-no) (GNo))
      ((logic-floundered $rem) (GPending floundered))
      ((logic-unknown $r) (GPending unknown))
      ($otherResult $otherResult))))

; ---- plan execution under effects policy ----
; Pure mode handles (effects pure) directly and leaves live effect
; policies open unless resolve_plans.metta (PeTTa lib_tcalc_control) is loaded.
; Returns: (PlanOk VAL) | PlanFail | (gslt:no-reading (effects EFF))
(= (res:exec-live-plan pure $plan $answer) (PlanOk $answer))
(= (res:exec-plan $eff $plan $answer)
   (if (== $eff pure)
       (PlanOk $answer)
       (let $got (collapse (res:exec-live-plan $eff $plan $answer))
         (if (== $got ())
             (gslt:no-reading (effects $eff))
             (let ($first $more) (decons-atom $got)
               (case $first
                 (((PlanOk $v) (PlanOk $v))
                  (PlanFail PlanFail)
                  ($unreduced (gslt:no-reading (effects $eff))))))))))

; ---- ordered first-commit ----
(= (res:run-first $eff LNil $bud $decided) (resolve-exhausted none))
(= (res:run-first $eff (LCons (Cand $name $guard $ng $plan $answer) $more) $bud $decided)
   (if (<= $bud 0)
       (resolve-unknown budget (gslt:list-to-tuple (gslt:reverse $decided)))
       (case (res:eval-guard $guard)
         (((GYes $w)
           (case (res:exec-plan $eff $plan $answer)
             (((PlanOk $val) (resolved $name $val $ng $w))
              (PlanFail (res:run-first $eff $more (- $bud 1) (LCons $name $decided)))
              ($otherPlan $otherPlan))))
          ((GNo) (res:run-first $eff $more (- $bud 1) (LCons $name $decided)))
          ((GPending $why) (resolve-pending $name $why))
          ($otherResult $otherResult)))))

; ---- global guard evaluation with LEST budget ----
; Returns: (AllEval (LCons (Enabled NAME NG PLAN ANSWER WITNESS) ...))
;        | (EvalPending NAME WHY)
;        | (EvalBudget DECIDED)
;        | diagnostic
(= (res:eval-all LNil $bud $decided $acc) (AllEval (gslt:reverse $acc)))
(= (res:eval-all (LCons (Cand $name $guard $ng $plan $answer) $more) $bud $decided $acc)
   (if (<= $bud 0)
       (EvalBudget (gslt:list-to-tuple (gslt:reverse $decided)))
       (case (res:eval-guard $guard)
         (((GYes $w)
           (res:eval-all $more (- $bud 1) (LCons $name $decided)
                         (LCons (Enabled $name $ng $plan $answer $w) $acc)))
          ((GNo)
           (res:eval-all $more (- $bud 1) (LCons $name $decided) $acc))
          ((GPending $why) (EvalPending $name $why))
          ($otherResult $otherResult)))))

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
           (resolve-commit-failed $name)))
      ($otherPlan $otherPlan))))

; ---- lifted aggregators ----
(= (res:enabled-names LNil) LNil)
(= (res:enabled-names (LCons (Enabled $n $g $p $a $w) $xs)) (LCons $n (res:enabled-names $xs)))

; collect-join
(= (res:join-values boolean $acc LNil) $acc)
(= (res:join-values boolean $acc (LCons (Enabled $n $g $p $a $w) $xs))
   (res:join-values boolean (or $acc $g) $xs))

(= (res:join-values powerset $acc LNil) (Set (gslt:list-to-tuple $acc)))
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
   (let $names (gslt:list-to-tuple (res:enabled-names (LCons (Enabled $n0 $g0 $p0 $a0 $w0) $rest)))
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
         (resolved-dist (gslt:list-to-tuple (res:norm-dist $fl $tot $enabled)) $tot))))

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
                  (PlanFail (resolve-commit-failed $n))
                  ($otherPlan $otherPlan))))))))))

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
   (let $names (gslt:list-to-tuple (res:enabled-names $enabled))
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
              ($other (gslt:no-reading ("unhandled resolver" $r))))))))))))
      ($otherResult $otherResult))))

; ---- public entrypoints ----
(= (tcalc:resolve-check $profile)
   (gslt:reply-or-hold (execution:resolve-check $profile)
     tcalc:resolve-check ($profile)))
(= (execution:resolve-check $profile)
   (case (res:parse-profile $profile)
     (((Ok (Profile $v $r $e $of $fl $b)) (tcalc:resolve-checked $v $r $e $b))
      ($bad $bad))))

(: tcalc:resolve (-> Atom Atom %Undefined%))
(: execution:resolve (-> Atom Atom %Undefined%))
(= (tcalc:resolve $profile $candsTuple)
   (gslt:reply-or-hold (execution:resolve $profile $candsTuple)
     tcalc:resolve ($profile $candsTuple)))
(= (execution:resolve $profile $candsTuple)
   (if (not (== (get-metatype $candsTuple) Expression))
       (tcalc:resolve-invalid "candidates must be an expression tuple" $candsTuple)
       (case (res:parse-profile $profile)
         (((Ok (Profile $v $r $e $of $fl $b))
           (case (res:validate-cands $v $r $e (gslt:tuple-list $candsTuple))
             (((Ok $cands)
               (if (== $r first-commit)
                   (res:run-first $e $cands $b LNil)
                   (res:run-global (Profile $v $r $e $of $fl $b) $cands)))
              ($bad $bad))))
          ($bad $bad)))))
