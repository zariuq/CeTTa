; Declared dispatch and guarded ordered-otherwise resolution over GSLT modules and live CeTTa spaces.
;
;   !(import! &self "lib/tcalc_gslt_dispatch.metta")
;   !(tcalc:dispatch-generate PATH THEORY LIBRARY DECLARATION)
;       ; (tcalc:dispatch-generated LANGUAGE CONTROL RULES CLAUSES), or a refusal
;   !(tcalc:dispatch-observe OBSERVATION PATH THEORY LIBRARY DECLARATION SORT START)
;       ; (observed VERDICT ...), or a refusal
;   !(tcalc:dispatch-resolve POLICY ARMS)
;       ; (dispatched NAME ANSWER) | (dispatch-pending NAME unknown) | (dispatch-exhausted NAME) | refusal
;
; ---- Part 1: Structural dispatch lowering to positive TER rules ----
;   (dispatch (head J) (mode first-match | exclusive | all)
;             (order L1 L2 ...)        ; required for first-match; forbidden for all/exclusive
;             (otherwise L_default)    ; optional for first-match; forbidden for all/exclusive
;             (exhaustive true | false)) ; optional; default true for first-match, false otherwise
;
; In mode first-match, each arm L_i in order fires only on inputs matching lhs(L_i) that no earlier
; arm matched.  The generator maintains the residual set of uncovered linear patterns over the
; sorted finite constructor signature (Maranget-style pattern complement), emitting pairwise-disjoint
; positive TER rewrite rules with no negation:
;   - Reachability: every declared arm must intersect the residual (shadowed arms are refused).
;   - Exhaustiveness: when exhaustive=true, the final residual must be empty (otherwise refused with
;     a concrete uncovered constructor witness pattern).
;   - Purity of complement: structural first-match/exclusive requires equation-free linear
;     constructor+variable left sides over closed simple-parameter sorts, and no premises on any arm
;     followed by a later arm (premised guards belong to Part 2, where unknown stays pending).
;
; ---- Part 2: Guarded ordered otherwise & effect isolation ----
;   (tcalc:dispatch-resolve speculative-commit|immediate-once ARMS)
; Each arm is (guarded NAME GUARD PLAN ANSWER) or a final (otherwise NAME PLAN ANSWER), where GUARD
; evaluates to an observation verdict (observed yes|no|unknown ...).  Crucially, an earlier arm
; whose guard returns (observed unknown) NEVER falls through to otherwise: it returns
; (dispatch-pending NAME unknown).  Under speculative-commit, each arm's plan runs via
; tcalc:commit-first (private transaction; failed/pending candidates roll back); under
; immediate-once, plan steps execute directly on live spaces without rollback (matching HE/PeTTa
; once semantics in docs/stream-control.txt).

!(import! &self "tcalc_gslt_control.metta")
!(import! &self (library lib_tcalc_control))

(= (disp:refused $why $what) (tcalc:dispatch-refused $why $what))

; ---- helpers ----
(= (disp:append LNil $ys) $ys)
(= (disp:append (LCons $x $xs) $ys) (LCons $x (disp:append $xs $ys)))
(= (disp:member $x LNil) False)
(= (disp:member $x (LCons $y $ys)) (if (== $x $y) True (disp:member $x $ys)))
(= (disp:length LNil) 0)
(= (disp:length (LCons $x $xs)) (+ 1 (disp:length $xs)))

(= (disp:find-rule $name LNil) none)
(= (disp:find-rule $name (LCons $r $rs))
   (case $r
     (((rewrite $l $c $p $lhs $rhs $b) (if (== $l $name) (some $r) (disp:find-rule $name $rs)))
      ($o (disp:find-rule $name $rs)))))

(= (disp:ctors-of-sort $sort LNil) LNil)
(= (disp:ctors-of-sort $sort (LCons $g $gs))
   (case $g
     (((grule $l $c $ps $b $r)
       (if (== $c $sort) (LCons $g (disp:ctors-of-sort $sort $gs)) (disp:ctors-of-sort $sort $gs)))
      ($o (disp:ctors-of-sort $sort $gs)))))

(= (disp:simple-param-sorts LNil) (Ok LNil))
(= (disp:simple-param-sorts (LCons $p $ps))
   (case $p
     (((psimple $n (tbase $s))
       (case (disp:simple-param-sorts $ps) (((Ok $rest) (Ok (LCons $s $rest))) ($bad $bad))))
      ($o (disp:refused "a constructor with non-simple parameters in pattern complement" $p)))))

; fresh variable names using a prefix avoided against all authored names in the module
(= (disp:all-module-names LNil) LNil)
(= (disp:all-module-names (LCons $r $rs))
   (case $r
     (((rewrite $l $c $p $lhs $rhs $b)
       (disp:append (control:all-rule-names $c $p $lhs $rhs) (disp:all-module-names $rs)))
      ($o (disp:all-module-names $rs)))))

(= (disp:safe-prefix $base $used)
   (if (disp:any-starts-with $base $used)
       (disp:safe-prefix (format-args "{}_" ($base)) $used)
       $base))
(= (disp:any-starts-with $pre LNil) False)
(= (disp:any-starts-with $pre (LCons $x $xs))
   (if (str:starts-with $x $pre) True (disp:any-starts-with $pre $xs)))
(= (disp:fresh-prefix $rules) (disp:safe-prefix "dv" (disp:all-module-names $rules)))
(= (disp:fresh-var $pre $id) (format-args "{}{}" ($pre $id)))

; ---- strict declaration parsing ----
; (DispSpec HEAD MODE ORDER OTHERWISE EXHAUSTIVE)
(= (disp:parse-decl $decl)
   (if (and (== (get-metatype $decl) Expression) (not (== $decl ())))
       (let ($head $tail) (decons-atom $decl)
         (if (== $head dispatch)
             (disp:parse-entries (gslt:tuple-list $tail) none none none none none)
             (disp:refused "a declaration that is not (dispatch ...)" $decl)))
       (disp:refused "a declaration that is not (dispatch ...)" $decl)))

(= (disp:parse-entries LNil $head $mode $order $oth $exh)
   (case (Pt $head $mode)
     (((Pt (some $h) (some $m))
       (let $exhaustive (case $exh (((some $b) $b) (none (if (== $m first-match) True False))))
         (if (== $m all)
             (if (not (== $order none)) (disp:refused "mode all does not accept (order ...)" $order)
             (if (not (== $oth none)) (disp:refused "mode all does not accept (otherwise ...)" $oth)
                 (Ok (DispSpec $h all LNil none $exhaustive))))
         (if (== $m exclusive)
             (if (not (== $order none)) (disp:refused "mode exclusive does not accept (order ...)" $order)
             (if (not (== $oth none)) (disp:refused "mode exclusive does not accept (otherwise ...)" $oth)
                 (Ok (DispSpec $h exclusive LNil none $exhaustive))))
         (if (== $m first-match)
             (case $order
               (((some $ord) (Ok (DispSpec $h first-match $ord $oth $exhaustive)))
                (none (disp:refused "mode first-match requires (order L1 ...)" $h))))
             (disp:refused "dispatch mode must be all, exclusive, or first-match" $m))))))
      ($o (disp:refused "a dispatch declaration requires (head J) and (mode M)" (Pt $head $mode))))))

(= (disp:parse-entries (LCons $e $es) $head $mode $order $oth $exh)
   (if (and (== (get-metatype $e) Expression) (not (== $e ())))
       (let ($k $t) (decons-atom $e)
         (let $args (gslt:tuple-list $t)
           (if (== $k head)
               (case $args
                 (((LCons $v LNil)
                   (case $head
                     ((none (disp:parse-entries $es (some $v) $mode $order $oth $exh))
                      ((some $p) (disp:refused "a dispatch declaration repeats (head ...)" $e)))))
                  ($bad (disp:refused "an unknown or malformed dispatch entry" $e))))
           (if (== $k mode)
               (case $args
                 (((LCons $v LNil)
                   (case $mode
                     ((none (disp:parse-entries $es $head (some $v) $order $oth $exh))
                      ((some $p) (disp:refused "a dispatch declaration repeats (mode ...)" $e)))))
                  ($bad (disp:refused "an unknown or malformed dispatch entry" $e))))
           (if (== $k order)
               (case $order
                 ((none (disp:parse-entries $es $head $mode (some $args) $oth $exh))
                  ((some $p) (disp:refused "a dispatch declaration repeats (order ...)" $e))))
           (if (== $k otherwise)
               (case $args
                 (((LCons $v LNil)
                   (case $oth
                     ((none (disp:parse-entries $es $head $mode $order (some $v) $exh))
                      ((some $p) (disp:refused "a dispatch declaration repeats (otherwise ...)" $e)))))
                  ($bad (disp:refused "an unknown or malformed dispatch entry" $e))))
           (if (== $k exhaustive)
               (case $args
                 (((LCons $v LNil)
                   (if (or (== $v true) (== $v false))
                       (case $exh
                         ((none (disp:parse-entries $es $head $mode $order $oth (some (if (== $v true) True False))))
                          ((some $p) (disp:refused "a dispatch declaration repeats (exhaustive ...)" $e))))
                       (disp:refused "exhaustive must be true or false" $e)))
                  ($bad (disp:refused "an unknown or malformed dispatch entry" $e))))
               (disp:refused "an unknown or malformed dispatch entry" $e))))))))
       (disp:refused "an unknown or malformed dispatch entry" $e)))

; ---- pattern checks (linear, binder-free, constructor+fvar) ----
(= (disp:check-linear $p $seen)
   (case $p
     (((fvar $x)
       (if (disp:member $x $seen)
           (disp:refused "a non-linear pattern in structural dispatch" $x)
           (Ok (LCons $x $seen))))
      ((apply $c $args) (disp:check-linear-list $args $seen))
      ($other (disp:refused "a non-structural pattern in dispatch (only constructors and variables)" $p)))))
(= (disp:check-linear-list LNil $seen) (Ok $seen))
(= (disp:check-linear-list (LCons $p $ps) $seen)
   (case (disp:check-linear $p $seen)
     (((Ok $seen2) (disp:check-linear-list $ps $seen2))
      ($bad $bad))))

; infer type context of a pattern from grules given its expected base sort
(= (disp:infer-ctx $p $sort $grules)
   (case $p
     (((fvar $x) (LCons ($x (tbase $sort)) LNil))
      ((apply $c $args)
       (case (control:find-grule $c $grules)
         (((some (grule $l $cat $ps $b $r)) (disp:infer-ctx-list $args $ps $grules))
          (none LNil))))
      ($o LNil))))
(= (disp:infer-ctx-list LNil $ps $grules) LNil)
(= (disp:infer-ctx-list (LCons $a $as) (LCons $p $ps) $grules)
   (disp:append (disp:infer-ctx $a (control:param-sort $p) $grules) (disp:infer-ctx-list $as $ps $grules)))

; ---- substitution on rules ----
(= (disp:apply-subst-pat LNil $p) $p)
(= (disp:apply-subst-pat (LCons ($x $by) $rest) $p)
   (disp:apply-subst-pat $rest (control:subst-var $x $by $p)))
(= (disp:apply-subst-prems LNil $ps) $ps)
(= (disp:apply-subst-prems (LCons ($x $by) $rest) $ps)
   (disp:apply-subst-prems $rest (control:subst-premises $x $by $ps)))

; ---- fresh args for a constructor ----
(= (disp:fresh-args $pre $n $id)
   (if (<= $n 0) (FreshArgs LNil $id)
       (case (disp:fresh-args $pre (- $n 1) (+ $id 1))
         (((FreshArgs $rest $id2) (FreshArgs (LCons (fvar (disp:fresh-var $pre $id)) $rest) $id2))))))

; rename every fvar in a linear pattern to a fresh dispV var: (Renamed PAT NEXT_ID)
(= (disp:rename-fresh $pre $p $id)
   (case $p
     (((fvar $x) (Renamed (fvar (disp:fresh-var $pre $id)) (+ $id 1)))
      ((apply $c $args)
       (case (disp:rename-fresh-list $pre $args $id)
         (((RenamedList $as $id2) (Renamed (apply $c $as) $id2)))))
      ($o (Renamed $p $id)))))
(= (disp:rename-fresh-list $pre LNil $id) (RenamedList LNil $id))
(= (disp:rename-fresh-list $pre (LCons $p $ps) $id)
   (case (disp:rename-fresh $pre $p $id)
     (((Renamed $p2 $id1)
       (case (disp:rename-fresh-list $pre $ps $id1)
         (((RenamedList $ps2 $id2) (RenamedList (LCons $p2 $ps2) $id2))))))))

; ---- linear intersection (p from Res using dv*, q from authored rule) ----
; returns (SomeU SPECIALIZED_PAT SUBST_FOR_Q) or NoneU
(= (disp:unify-linear $p $q)
   (case (Pt $p $q)
     (((Pt (fvar $a) $qpat) (SomeU $qpat LNil))
      ((Pt (apply $d $pargs) (fvar $x)) (SomeU (apply $d $pargs) (LCons ($x (apply $d $pargs)) LNil)))
      ((Pt (apply $d $pargs) (apply $c $qargs))
       (if (== $d $c)
           (case (disp:unify-linear-list $pargs $qargs)
             (((SomeUL $args $sub) (SomeU (apply $d $args) $sub))
              (NoneUL NoneU)))
           NoneU))
      ($o NoneU))))
(= (disp:unify-linear-list LNil LNil) (SomeUL LNil LNil))
(= (disp:unify-linear-list (LCons $p $ps) (LCons $q $qs))
   (case (disp:unify-linear $p $q)
     (((SomeU $h $s1)
       (case (disp:unify-linear-list $ps $qs)
         (((SomeUL $t $s2) (SomeUL (LCons $h $t) (disp:append $s1 $s2)))
          (NoneUL NoneUL))))
      (NoneU NoneUL))))

; linear intersection returning fresh dv* pattern only (for residual subtraction): (SomeF PAT NEXT_ID) or (NoneF NEXT_ID)
(= (disp:intersect-fresh $pre $p $q $id)
   (case (disp:unify-linear $p $q)
     (((SomeU $spec $sub)
       (case (disp:rename-fresh $pre $spec $id)
         (((Renamed $fp $id2) (SomeF $fp $id2)))))
      (NoneU (NoneF $id)))))

; ---- Maranget sorted pattern complement: subtract(p, q, sort, grules, pre, id) ----
; returns (Ok (SubRes LIST_OF_PATTERNS NEXT_ID)) or refusal
(= (disp:subtract $p $q $sort $grules $pre $id)
   (case $q
     (((fvar $x) (Ok (SubRes LNil $id)))
      ((apply $c $qargs)
       (case $p
         (((fvar $a)
           (let $ctors (disp:ctors-of-sort $sort $grules)
             (if (== $ctors LNil)
                 (disp:refused "a sort with no constructors in pattern complement" $sort)
                 (disp:subtract-ctors $ctors $c $qargs $grules $pre $id))))
          ((apply $d $pargs)
           (if (== $d $c)
               (case (control:find-grule $d $grules)
                 (((some (grule $l $cat $params $b $r))
                   (case (disp:simple-param-sorts $params)
                     (((Ok $sorts)
                       (case (disp:subtract-list $pargs $qargs $sorts $grules $pre $id)
                         (((Ok (SubResL $arglists $id2)) (Ok (SubRes (disp:wrap-apply $d $arglists) $id2)))
                          ($bad $bad))))
                      ($bad $bad))))
                  (none (disp:refused "an undeclared constructor in pattern complement" $d))))
               (Ok (SubRes (LCons $p LNil) $id))))
          ($other (disp:refused "a non-structural pattern in complement" $p)))))
      ($other (disp:refused "a non-structural pattern in complement" $q)))))

(= (disp:wrap-apply $c LNil) LNil)
(= (disp:wrap-apply $c (LCons $as $rest)) (LCons (apply $c $as) (disp:wrap-apply $c $rest)))

(= (disp:subtract-ctors LNil $c $qargs $grules $pre $id) (Ok (SubRes LNil $id)))
(= (disp:subtract-ctors (LCons (grule $d $cat $params $b $r) $more) $c $qargs $grules $pre $id)
   (case (disp:simple-param-sorts $params)
     (((Ok $sorts)
       (case (disp:fresh-args $pre (disp:length $sorts) $id)
         (((FreshArgs $fargs $id1)
           (if (== $d $c)
               (case (disp:subtract-list $fargs $qargs $sorts $grules $pre $id1)
                 (((Ok (SubResL $arglists $id2))
                   (case (disp:subtract-ctors $more $c $qargs $grules $pre $id2)
                     (((Ok (SubRes $rest $id3)) (Ok (SubRes (disp:append (disp:wrap-apply $d $arglists) $rest) $id3)))
                      ($bad $bad))))
                  ($bad $bad)))
               (case (disp:subtract-ctors $more $c $qargs $grules $pre $id1)
                 (((Ok (SubRes $rest $id2)) (Ok (SubRes (LCons (apply $d $fargs) $rest) $id2)))
                  ($bad $bad))))))))
      ($bad $bad))))

(= (disp:subtract-list LNil LNil LNil $grules $pre $id) (Ok (SubResL LNil $id)))
(= (disp:subtract-list (LCons $p $ps) (LCons $q $qs) (LCons $s $ss) $grules $pre $id)
   (case (disp:subtract $p $q $s $grules $pre $id)
     (((Ok (SubRes $hmisses $id1))
       (let $part1 (disp:cons-each $hmisses $ps)
         (case (disp:intersect-fresh $pre $p $q $id1)
           (((NoneF $id2) (Ok (SubResL $part1 $id2)))
            ((SomeF $hit $id2)
             (case (disp:subtract-list $ps $qs $ss $grules $pre $id2)
               (((Ok (SubResL $tmisses $id3))
                 (Ok (SubResL (disp:append $part1 (disp:cons-onto $hit $tmisses)) $id3)))
                ($bad $bad))))))))
      ($bad $bad))))

(= (disp:cons-each LNil $tail) LNil)
(= (disp:cons-each (LCons $h $hs) $tail) (LCons (LCons $h $tail) (disp:cons-each $hs $tail)))
(= (disp:cons-onto $h LNil) LNil)
(= (disp:cons-onto $h (LCons $t $ts)) (LCons (LCons $h $t) (disp:cons-onto $h $ts)))

(= (disp:subtract-from-res LNil $q $sort $grules $pre $id) (Ok (SubRes LNil $id)))
(= (disp:subtract-from-res (LCons $p $ps) $q $sort $grules $pre $id)
   (case (disp:subtract $p $q $sort $grules $pre $id)
     (((Ok (SubRes $here $id1))
       (case (disp:subtract-from-res $ps $q $sort $grules $pre $id1)
         (((Ok (SubRes $rest $id2)) (Ok (SubRes (disp:append $here $rest) $id2)))
          ($bad $bad))))
      ($bad $bad))))

; ---- specializing one arm against the current residual set ----
; returns (ArmOut EMITTED_RULES COUNT)
(= (disp:specialize-arm $res $rule $jsort $grules $k)
   (case $res
     ((LNil LNil)
      ((LCons $p $ps)
       (case $rule
         (((rewrite $l $ctx $prems $lhs $rhs $bind)
           (case (disp:unify-linear $p $lhs)
             ((NoneU (disp:specialize-arm $ps $rule $jsort $grules $k))
              ((SomeU $specLhs $sub)
               (let* (($specPrems (disp:apply-subst-prems $sub $prems))
                      ($specRhs (disp:apply-subst-pat $sub $rhs))
                      ($specCtx (disp:infer-ctx $specLhs $jsort $grules))
                      ($name (if (== $k 0) $l (format-args "{}/{}" ($l $k)))))
                 (LCons (rewrite $name $specCtx $specPrems $specLhs $specRhs none)
                        (disp:specialize-arm $ps $rule $jsort $grules (+ $k 1))))))))))))))

; ---- pairwise overlap check for exclusive mode ----
(= (disp:check-exclusive LNil $pre $id) (Ok ok))
(= (disp:check-exclusive (LCons $r $rs) $pre $id)
   (case (disp:check-exclusive-against $r $rs $pre $id)
     (((Ok ok) (disp:check-exclusive $rs $pre $id))
      ($bad $bad))))
(= (disp:check-exclusive-against $r LNil $pre $id) (Ok ok))
(= (disp:check-exclusive-against $r1 (LCons $r2 $rs) $pre $id)
   (case (Pt $r1 $r2)
     (((Pt (rewrite $l1 $c1 $p1 $lhs1 $rhs1 $b1) (rewrite $l2 $c2 $p2 $lhs2 $rhs2 $b2))
       (case (disp:rename-fresh $pre $lhs1 $id)
         (((Renamed $fresh1 $id1)
           (case (disp:unify-linear $fresh1 $lhs2)
             ((NoneU (disp:check-exclusive-against $r1 $rs $pre $id1))
              ((SomeU $overlap $sub)
               (disp:refused "overlapping rules in an exclusive dispatch group" (Pt $l1 $l2))))))))))))

; ---- partition module rules into J-rules and non-J rules ----
(= (disp:partition-rules $j LNil) (Ok (Part LNil LNil)))
(= (disp:partition-rules $j (LCons $r $rs))
   (case $r
     (((rewrite $l $c $p (apply $h $args) $rhs $b)
       (case (disp:partition-rules $j $rs)
         (((Ok (Part $jr $or))
           (if (== $h $j) (Ok (Part (LCons $r $jr) $or)) (Ok (Part $jr (LCons $r $or)))))
          ($bad $bad))))
      ((rewrite $l $c $p (fvar $x) $rhs $b)
       (disp:refused "a bare-variable rule could interfere with dispatch" $l))
      ((rewrite $l $c $p $lhs $rhs $b)
       (disp:refused "a non-constructor rule could interfere with dispatch" $l)))))

; validate linear binder-free patterns on all J-rules
(= (disp:validate-jrules LNil) (Ok ok))
(= (disp:validate-jrules (LCons (rewrite $l $c $p $lhs $rhs $b) $rs))
   (if (not (== $b none)) (disp:refused "a dispatch rule with a binding declaration" $l)
       (case (disp:check-linear $lhs LNil)
         (((Ok $vars) (disp:validate-jrules $rs))
          ($bad $bad)))))

; resolve ordered rule names (order + optional otherwise) to a list of RewriteRules partitioning J-rules
(= (disp:ordered-list $order none) $order)
(= (disp:ordered-list $order (some $oth)) (disp:append $order (LCons $oth LNil)))

(= (disp:resolve-order LNil $jrules) (Ok LNil))
(= (disp:resolve-order (LCons $name $rest) $jrules)
   (case (disp:find-rule $name $jrules)
     ((none (disp:refused "a dispatch order names a rule not heading the dispatch constructor" $name))
      ((some $r)
       (case (disp:resolve-order $rest $jrules)
         (((Ok $more) (Ok (LCons $r $more)))
          ($bad $bad)))))))

(= (disp:missing-from-order LNil $names) none)
(= (disp:missing-from-order (LCons (rewrite $l $c $p $lhs $rhs $b) $rs) $names)
   (if (disp:member $l $names) (disp:missing-from-order $rs $names) (some $l)))

; lower ordered arms: (Ok (Lowered EMITTED FINAL_RES))
(= (disp:lower-ordered LNil $res $jsort $grules $pre $id) (Ok (Lowered LNil $res)))
(= (disp:lower-ordered (LCons $rule $rest) $res $jsort $grules $pre $id)
   (case $rule
     (((rewrite $l $c $ps $lhs $rhs $b)
       (if (and (not (== $ps LNil)) (not (== $rest LNil)))
           (disp:refused "a premised rule before a later arm in pure structural first-match" $l)
           (let $emitted (disp:specialize-arm $res $rule $jsort $grules 0)
             (if (== $emitted LNil)
                 (disp:refused "an unreachable (shadowed) rule in first-match dispatch" $l)
                 (case (disp:subtract-from-res $res $lhs $jsort $grules $pre $id)
                   (((Ok (SubRes $res2 $id2))
                     (case (disp:lower-ordered $rest $res2 $jsort $grules $pre $id2)
                       (((Ok (Lowered $more $finalRes)) (Ok (Lowered (disp:append $emitted $more) $finalRes)))
                        ($bad $bad))))
                    ($bad $bad))))))))))

; subtract all rules of a list from Res (for exhaustiveness in exclusive mode)
(= (disp:subtract-all LNil $res $jsort $grules $pre $id) (Ok (SubRes $res $id)))
(= (disp:subtract-all (LCons (rewrite $l $c $ps $lhs $rhs $b) $rs) $res $jsort $grules $pre $id)
   (case (disp:subtract-from-res $res $lhs $jsort $grules $pre $id)
     (((Ok (SubRes $res1 $id1)) (disp:subtract-all $rs $res1 $jsort $grules $pre $id1))
      ($bad $bad))))

; ---- top-level Part 1 operations ----
(= (tcalc:dispatch-generate $path $theory $library $decl)
   (case (gslt:read-module-in $path $theory $library)
     (((gslt:language $lang) (disp:install (disp:generate $lang $decl)))
      ((gslt:refused $why $what) (tcalc:gslt-refused $why $what)))))

(= (disp:install $generated)
   (case $generated
     (((Generated $lang $control)
       (case (gslt:compile-language LNil $lang LNil)
         (((Ok $clauses)
           (case $lang
             (((language $n $s $g $e $rules)
               (tcalc:dispatch-generated $lang $control (control:rule-names $rules) (control:length $clauses))))))
          ($refused $refused))))
      ($refused $refused))))

(= (disp:generate $lang $decl)
   (case (disp:parse-decl $decl)
     (((Ok (DispSpec $j $mode $order $oth $exh))
       (case $lang
         (((language $name $sorts $grules $eqs $rules)
           (case (control:find-grule $j $grules)
             ((none (disp:refused "a dispatch head the module does not declare" $j))
              ((some (grule $jl $jsort $jparams $jb $jr))
               (case (control:first-dup (control:rule-names $rules) LNil)
                 (((some $dup) (disp:refused "duplicate rule name in module" $dup))
                  (none
                   (case (disp:partition-rules $j $rules)
                     (((Ok (Part $jrules $others))
                       (if (== $jrules LNil)
                           (disp:refused "a dispatch head has no rules" $j)
                           (if (== $mode all)
                               (Generated $lang (dispatch-control $j all))
                               (if (not (== $eqs LNil))
                                   (disp:refused "equations beside structural pattern-complement dispatch" $j)
                                   (case (disp:simple-param-sorts $jparams)
                                     (((Ok $jsorts)
                                       (case (disp:validate-jrules $jrules)
                                         (((Ok ok)
                                           (let $pre (disp:fresh-prefix $rules)
                                             (case (disp:fresh-args $pre (disp:length $jsorts) 0)
                                               (((FreshArgs $initArgs $id0)
                                                 (let $initRes (LCons (apply $j $initArgs) LNil)
                                                   (if (== $mode exclusive)
                                                       (disp:finish-exclusive $name $sorts $grules $eqs $j $jsort $jrules $others $exh $initRes $pre $id0)
                                                       (disp:finish-first-match $name $sorts $grules $eqs $j $jsort $jrules $others $order $oth $exh $initRes $pre $id0))))))))
                                          ($bad $bad))))
                                      ($bad $bad)))))))
                      ($bad $bad)))))))))))))
      ($bad $bad))))

(= (disp:finish-exclusive $name $sorts $grules $eqs $j $jsort $jrules $others $exh $initRes $pre $id0)
   (case (disp:check-exclusive $jrules $pre $id0)
     (((Ok ok)
       (if $exh
           (case (disp:subtract-all $jrules $initRes $jsort $grules $pre $id0)
             (((Ok (SubRes LNil $id1))
               (Generated (language $name $sorts $grules $eqs (disp:append $jrules $others)) (dispatch-control $j exclusive)))
              ((Ok (SubRes (LCons $uncovered $more) $id1))
               (disp:refused "a non-exhaustive dispatch group (uncovered pattern)" $uncovered))
              ($bad $bad)))
           (Generated (language $name $sorts $grules $eqs (disp:append $jrules $others)) (dispatch-control $j exclusive))))
      ($bad $bad))))

(= (disp:finish-first-match $name $sorts $grules $eqs $j $jsort $jrules $others $order $oth $exh $initRes $pre $id0)
   (let $all-names (disp:ordered-list $order $oth)
     (case (control:first-dup $all-names LNil)
       (((some $dup) (disp:refused "a dispatch order repeats a rule" $dup))
        (none
         (case (disp:resolve-order $all-names $jrules)
           (((Ok $ordered)
             (case (disp:missing-from-order $jrules $all-names)
               (((some $miss) (disp:refused "a rule for the dispatch head is omitted from (order ...)" $miss))
                (none
                 (case (disp:lower-ordered $ordered $initRes $jsort $grules $pre $id0)
                   (((Ok (Lowered $emitted $finalRes))
                     (if (and $exh (not (== $finalRes LNil)))
                         (case $finalRes
                           (((LCons $uncovered $more)
                             (disp:refused "a non-exhaustive dispatch group (uncovered pattern)" $uncovered))))
                         (let $final-rules (disp:append $emitted $others)
                           (case (control:first-dup (control:rule-names $final-rules) LNil)
                             (((some $dupRule) (disp:refused "a generated dispatch rule name collides with another rule" $dupRule))
                              (none (Generated (language $name $sorts $grules $eqs $final-rules) (dispatch-control $j first-match))))))))
                    ($bad $bad)))))))
            ($bad $bad))))))))

(= (tcalc:dispatch-observe $obs $path $theory $library $decl $sort $start)
   (case (tcalc:dispatch-generate $path $theory $library $decl)
     (((tcalc:dispatch-generated $lang $control $names $count)
       (case (control:prepare-language $obs $lang $sort $start)
         (((Prepared $read $text) (gslt:obs-answer $read (gslt:obs-run $text)))
          ($refused $refused))))
      ($refused $refused))))

; ---- Part 2: Guarded ordered otherwise & effect isolation (speculative-commit vs immediate-once) ----
; ARMS is a PeTTa expression list of:
;   (guarded NAME GUARD-VERDICT PLAN ANSWER)
;   (otherwise NAME PLAN ANSWER)  ; optional, only allowed as the final arm
; Note: GUARD-VERDICT is evaluated by the caller or passed as an already-computed observation verdict
;       (observed yes | no | unknown ...) — or a lazy thunk via (disp:run-plan ...)
; Passing a list of arms where GUARD is evaluated ONLY when reached (short-circuit!), we represent
; each guarded arm's guard as a 0-ary observation spec:
;   (guarded NAME (obs-control OBS PATH THEORY LIB DECL SORT START) PLAN ANSWER)
;   or (guarded NAME (verdict V) PLAN ANSWER)
; so later arms' guards are NOT even evaluated if an earlier arm commits or stays pending!

(: tcalc:dispatch-resolve (-> Symbol Atom %Undefined%))
(= (tcalc:dispatch-resolve $policy $arms)
   (if (or (== $policy speculative-commit) (== $policy immediate-once))
       (if (disp:valid-arms $arms)
           (disp:walk-arms $policy $arms)
           (disp:refused "malformed dispatch arms (expected guarded arms and optional final otherwise)" $arms))
       (disp:refused "dispatch policy must be speculative-commit or immediate-once" $policy)))

(= (disp:valid-arms $arms)
   (if (== (get-metatype $arms) Expression)
       (if (== $arms ()) True
           (let ($arm $rest) (decons-atom $arms)
             (if (and (== (get-metatype $arm) Expression) (not (== $arm ())))
                 (let ($tag $body) (decons-atom $arm)
                   (if (== $tag guarded)
                       (if (== (size-atom $arm) 5) (disp:valid-arms $rest) False)
                   (if (== $tag otherwise)
                       (and (== (size-atom $arm) 4) (== $rest ()))
                       False)))
                 False)))
       False))

(= (disp:eval-guard $g)
   (case $g
     (((verdict $v) $v)
      ((obs-control $obs $path $theory $lib $decl $sort $start)
       (tcalc:control-observe $obs $path $theory $lib $decl $sort $start))
      ($other (disp:refused "unknown guard form" $g)))))

(= (disp:walk-arms $policy $arms)
   (if (== $arms ()) (dispatch-exhausted none)
       (let ($arm $rest) (decons-atom $arms)
         (case $arm
           (((guarded $name $guard $plan $answer)
             (let $verdict (disp:eval-guard $guard)
               (case $verdict
                 (((observed yes) (disp:try-plan $policy $name $plan $answer $rest))
                  ((observed yes $detail) (disp:try-plan $policy $name $plan $answer $rest))
                  ((observed no) (disp:walk-arms $policy $rest))
                  ((observed no $detail) (disp:walk-arms $policy $rest))
                  ((observed unknown) (dispatch-pending $name unknown))
                  ((observed unknown $detail) (dispatch-pending $name unknown))
                  ($refused $refused)))))
            ((otherwise $name $plan $answer)
             (disp:try-plan $policy $name $plan $answer ())))))))

(= (disp:try-plan $policy $name $plan $answer $rest)
   (let $got (collapse (disp:run-plan $policy $plan $answer))
     (if (== $got ())
         (if (== $rest ()) (dispatch-exhausted $name) (disp:walk-arms $policy $rest))
         (let ($first $more) (decons-atom $got) (dispatched $name $first)))))

; speculative-commit delegates directly to tcalc:commit-first (private transaction, rolls back on fail)
(= (disp:run-plan speculative-commit $plan $answer)
   (once (tcalc:commit-first $plan $answer)))

; immediate-once runs the exact same plan spine directly on live spaces without transaction rollback,
; wrapped in PeTTa's once (matching docs/stream-control.txt: answerless branch writes persist!)
(= (disp:run-plan immediate-once $plan $answer)
   (if (tc-control:valid $plan)
       (once (disp:imm-walk $plan $answer))
       (Error $plan InvalidTransformPlan)))

(= (disp:imm-walk $plan $answer)
   (if (== $plan ()) $answer
       (let ($first $rest) (decons-atom $plan) (disp:imm-step $first $rest $answer))))

(= (disp:imm-step (fail) $rest $answer) (empty))
(= (disp:imm-step (make $space $term) $rest $answer)
   (let $_m (add-atom $space $term) (disp:imm-walk $rest $answer)))
(= (disp:imm-step (choose $left $right) $rest $answer)
   (let $path (superpose ($left $right))
     (let $full (tc-control:append $path $rest) (disp:imm-walk $full $answer))))
(= (disp:imm-step (read $space $pattern) $rest $answer)
   (disp:imm-match read $space $pattern $rest $answer))
(= (disp:imm-step (take $space $pattern) $rest $answer)
   (disp:imm-match take $space $pattern $rest $answer))
(= (disp:imm-match $mode $space $pattern $rest $answer)
   (let $candidates (tf:propose $space (($mode $pattern)) (tc-control:next $rest $answer))
     (let (tf:cand (($use $where $atom))) (superpose $candidates)
       (let (tf:fired ((tc-control:next $tail $value)))
            (tf:fire $space (($use $where $atom) (tf:as $pattern $atom))
              (tc-control:next $rest $answer))
         (disp:imm-walk $tail $value)))))
(= (disp:imm-step (absent $space $pattern) $rest $answer)
   (let (tf:fired ((tc-control:continue))) (tf:fire $space ((absent $pattern)) (tc-control:continue))
     (disp:imm-walk $rest $answer)))
