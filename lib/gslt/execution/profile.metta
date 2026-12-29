; ==============================================================================
; Part 1: Linear Value-judgment congruence lowering (zero Cartesian blowup)
; ==============================================================================
; For (evaluation (values V ...) (strict C I ...) ...):
;   - 1 verdict sort EvalValVerdict + nullary ctor EvalIsVal : EvalValVerdict
;   - 1 predicate ctor EvalVal_<S>(x:S) : EvalValVerdict per active sort S
;   - |values| rules:  V/isVal : EvalVal_<S>(V(...)) ~> EvalIsVal
;   - |rules| rules:   each rule heading strict C adds EvalVal_<Si>(xi) ~> EvalIsVal
;                      premises for each fvar strict operand xi (no Cartesian expansion!)
;   - sum |strict(C)| rules: 1 congruence per strict position I of C, guarded by
;                      EvalVal_<Sj>(evalArg_j) ~> EvalIsVal premises for earlier strict j.

(= (evlin:verdict-sort) "EvalValVerdict")
(= (evlin:verdict-ctor) "EvalIsVal")
(= (evlin:pred-ctor $s) (format-args "EvalVal_{}" ($s)))

(= (evlin:demanded-sorts LNil $sorts) $sorts)
(= (evlin:demanded-sorts (LCons (Strict $c $resSort $params $positions) $more) $sorts)
   (evlin:demanded-sorts $more (cek:add-unique-list (cek:pos-sorts $params $positions) $sorts)))

(= (evlin:pred-grules LNil) LNil)
(= (evlin:pred-grules (LCons $s $ss))
   (LCons (grule (evlin:pred-ctor $s) (evlin:verdict-sort)
                 (LCons (psimple "val" (tbase $s)) LNil) none bare)
          (evlin:pred-grules $ss)))

(= (evlin:value-premises $params $pats LNil) LNil)
(= (evlin:value-premises $params $pats (LCons $i $is))
   (let $s (cek:param-sort (gslt:at $params $i))
     (LCons (step (apply (evlin:pred-ctor $s) (LCons (gslt:at $pats $i) LNil)) (apply (evlin:verdict-ctor) LNil))
            (evlin:value-premises $params $pats $is))))

(= (evlin:value-rules LNil $tests) LNil)
(= (evlin:value-rules (LCons (Value $vl $vc $vps) $vs) $tests)
   (case (cek:param-pats $vps "evV" 0)
     (((Pats $pats $ctx)
       (LCons (rewrite (format-args "{}/isVal" ($vl))
                       $ctx (evlin:value-premises $vps $pats (cek:required $vl $tests))
                       (apply (evlin:pred-ctor $vc) (LCons (apply $vl $pats) LNil))
                       (apply (evlin:verdict-ctor) LNil)
                       none)
              (evlin:value-rules $vs $tests))))))

; strict fvar operands of a rule -> EvalVal premises, checking non-value non-fvar strict operands
(= (evlin:strict-fvars $l $args $params LNil $vals $tests $seen) (Ok LNil))
(= (evlin:strict-fvars $l $args $params (LCons $i $is) $vals $tests $seen)
   (let* (($arg (gslt:at $args $i)) ($sort (cek:param-sort (gslt:at $params $i))))
     (case $arg
       (((fvar $x)
         (if (gslt:member $x $seen)
             (evlin:strict-fvars $l $args $params $is $vals $tests $seen)
             (case (evlin:strict-fvars $l $args $params $is $vals $tests (LCons $x $seen))
               (((Ok $rest)
                 (Ok (LCons (step (apply (evlin:pred-ctor $sort) (LCons (fvar $x) LNil))
                                  (apply (evlin:verdict-ctor) LNil))
                            $rest)))
                ($bad $bad)))))
        ((apply $h $subargs)
         (if (cek:is-value-of-sort $h $sort $vals)
             (case (evlin:strict-fvars $l $args $params $is $vals $tests $seen)
               (((Ok $rest) (Ok (if (== (cek:required $h $tests) LNil) $rest
                   (LCons (step (apply (evlin:pred-ctor $sort) (LCons $arg LNil)) (apply (evlin:verdict-ctor) LNil)) $rest))))
                ($bad $bad)))
             (tcalc:eval-linear-invalid "a strict operand whose pattern head is not a declared value" (Pt $l $h))))
        ($other (tcalc:eval-linear-invalid "a strict operand whose pattern head is not a declared value" (Pt $l $other)))))))

(= (evlin:guard-rules LNil $lang $strs $vals $values $tests) (Ok LNil))
(= (evlin:guard-rules (LCons $r $rs) $lang $strs $vals $values $tests)
   (case (evlin:guard-rule $r $lang $strs $vals $values $tests)
     (((Ok $here)
       (case (evlin:guard-rules $rs $lang $strs $vals $values $tests)
         (((Ok $rest) (Ok (LCons $here $rest))) ($bad $bad))))
      ($bad $bad))))

(= (evlin:guard-rule $r $lang $strs $vals $values $tests)
   (case $r
     (((rewrite $l $ctx $ps (apply $c $args) $rhs $b)
       (if (gslt:member $c $values)
           (tcalc:eval-linear-invalid "a value constructor has a root rewrite rule" (Pt $l $c))
           (case (cek:strict-of $c $strs)
             (((some (Strict $c2 $s2 $params $positions))
               (case (case (gslt:unreturning-slot $params $positions $vals)
                       ((none (evlin:strict-fvars $l $args $params $positions $vals $tests LNil))
                        ((some (Pt $i $sort))
                         (case (gslt:check-unused-rule $lang $r)
                           (((Ok ok) (Ok (LCons (step (apply (evlin:pred-ctor $sort) (LCons (gslt:at $args $i) LNil))
                                                     (apply (evlin:verdict-ctor) LNil)) LNil)))
                            ($bad $bad))))))
                 (((Ok $vprems)
                   (Ok (rewrite $l $ctx (gslt:append $vprems $ps) (apply $c $args) $rhs $b)))
                  ($bad $bad))))
              (none (Ok $r))))))
      ((rewrite $l $ctx $ps (fvar $x) $rhs $b)
       (tcalc:eval-linear-invalid "a bare-variable rule bypasses strict evaluation" $l))
      ($o (Ok $r)))))

; linear congruence rules: 1 rule per strict position, guarded by EvalVal premises on earlier strict positions
(= (evlin:cong-args LNil $k $i) (CArgs LNil LNil LNil))
(= (evlin:cong-args (LCons $p $ps) $k $i)
   (case (evlin:cong-args $ps (+ $k 1) $i)
     (((CArgs $ls $rs $ctx)
       (if (== $k $i)
           (CArgs (LCons (fvar "evalFrom") $ls) (LCons (fvar "evalTo") $rs) $ctx)
           (let $x (format-args "evalArg{}" ($k))
             (case $p
               (((psimple $n (tbase $s))
                 (CArgs (LCons (fvar $x) $ls) (LCons (fvar $x) $rs) (LCons ($x (tbase $s)) $ctx)))
                ((pabs $b $n (tbase $s))
                 (CArgs (LCons (lambda none (fvar $x)) $ls) (LCons (lambda none (fvar $x)) $rs) (LCons ($x (tbase $s)) $ctx)))))))))))

(= (evlin:earlier-val-prems $params LNil) LNil)
(= (evlin:earlier-val-prems $params (LCons $p $ps))
   (let* (($sort (cek:param-sort (gslt:at $params $p)))
          ($x (format-args "evalArg{}" ($p))))
     (LCons (step (apply (evlin:pred-ctor $sort) (LCons (fvar $x) LNil))
                  (apply (evlin:verdict-ctor) LNil))
            (evlin:earlier-val-prems $params $ps))))

(= (evlin:congruences-of $c $params $before LNil) LNil)
(= (evlin:congruences-of $c $params $before (LCons $i $is))
   (case (evlin:cong-args $params 0 $i)
     (((CArgs $ls $rs $ctx)
       (let* (($isort (cek:param-sort (gslt:at $params $i)))
              ($valPrems (evlin:earlier-val-prems $params $before))
              ($stepPrem (step (fvar "evalFrom") (fvar "evalTo")))
              ($rule (rewrite (format-args "{}/eval{}" ($c $i))
                              (gslt:append $ctx (LCons ("evalFrom" (tbase $isort)) (LCons ("evalTo" (tbase $isort)) LNil)))
                              (gslt:append $valPrems (LCons $stepPrem LNil))
                              (apply $c $ls) (apply $c $rs) none)))
         (LCons $rule (evlin:congruences-of $c $params (gslt:append $before (LCons $i LNil)) $is)))))))

(= (evlin:congruences LNil) LNil)
(= (evlin:congruences (LCons (Strict $c $cat $params $positions) $ss))
   (gslt:append (evlin:congruences-of $c $params LNil $positions) (evlin:congruences $ss)))

; check equations do not touch values, bare vars, or generated EvalVal constructors
(= (evlin:check-equations LNil $values $genCtors) (Ok ok))
(= (evlin:check-equations (LCons $eq $eqs) $values $genCtors)
   (case $eq
     (((equation $n $c $ps $l $r $b)
       (case (Pt $l $r)
         (((Pt (fvar $x) $o1) (tcalc:eval-linear-invalid "a bare-variable equation bypasses strict evaluation" $n))
          ((Pt $o2 (fvar $y)) (tcalc:eval-linear-invalid "a bare-variable equation bypasses strict evaluation" $n))
          ((Pt (apply $hl $al) (apply $hr $ar))
           (if (or (gslt:member $hl $values) (gslt:member $hr $values))
               (tcalc:eval-linear-invalid "an equation rewrites a declared value constructor" $n)
           (if (or (gslt:member $hl $genCtors) (gslt:member $hr $genCtors))
               (gslt:no-reading ("an equation mentions a generated evaluation constructor" $n))
               (evlin:check-equations $eqs $values $genCtors))))
          ($other (evlin:check-equations $eqs $values $genCtors)))))
      ($other (evlin:check-equations $eqs $values $genCtors)))))

(= (evlin:generate $lang $decl)
   (if (and (== (get-metatype $decl) Expression) (not (== $decl ())))
       (let ($h $t) (decons-atom $decl)
         (if (or (== $h evaluation) (== $h evaluation-linear))
             (evlin:evaluation $lang (gslt:tuple-list $t))
             (tcalc:eval-linear-invalid "linear evaluation lowering expects (evaluation ...) or (evaluation-linear ...)" $decl)))
       (tcalc:eval-linear-invalid "linear evaluation lowering expects (evaluation ...) or (evaluation-linear ...)" $decl)))

(= (evlin:evaluation $lang $entries)
   (case $lang
     (((language $name $sorts $grules $eqs $rules)
       (case (cek:read-fields tcalc:eval-linear-invalid $entries $grules)
         (((Ok (ValuePlan $values $vals $strs $tests))
           (case (cek:no-step-premises $rules)
             (((Ok ok)
               (let* (($valSorts (evlin:demanded-sorts $strs (cek:value-sorts $vals)))
                      ($genSorts (LCons (evlin:verdict-sort) LNil))
                      ($genGrules (LCons (grule (evlin:verdict-ctor) (evlin:verdict-sort) LNil none bare)
                                         (evlin:pred-grules $valSorts)))
                      ($genCtors (cek:labels $genGrules)))
                 (if (gslt:any-member (gslt:base-types $genSorts) (gslt:base-types $sorts))
                     (gslt:no-reading ("a generated evaluation sort the module already declares" $genSorts))
                 (if (gslt:any-member $genCtors (cek:labels $grules))
                     (gslt:no-reading ("a generated evaluation constructor the module already declares" $genCtors))
                   (case (evlin:check-equations $eqs $values $genCtors)
                     (((Ok ok)
                       (case (evlin:guard-rules $rules $lang $strs $vals $values $tests)
                         (((Ok $guarded)
                           (let $all-rules (gslt:append $guarded
                                             (gslt:append (evlin:congruences $strs)
                                                         (evlin:value-rules $vals $tests)))
                             (case (cek:first-dup (cek:rule-names $all-rules) LNil)
                               (((some $dupR) (gslt:no-reading ("a generated rule name collides with another rule" $dupR)))
                                (none
                                 (Generated
                                   (language $name
                                     (gslt:extend-sorts $sorts $genSorts)
                                     (gslt:append $grules $genGrules)
                                     $eqs
                                     $all-rules)))))))
                          ($bad $bad))))
                      ($bad $bad)))))))
              ($bad $bad))))
          ($bad $bad)))))))

(= (evlin:install $generated)
   (case $generated
     (((Generated $lang)
       (case (gslt:compile-language LNil $lang LNil)
         (((Ok $clauses)
           (case $lang
             (((language $n $s $g $e $rules)
               (tcalc:eval-linear-generated $lang (cek:rule-names $rules) (gslt:length $clauses))))))
          ((NoProjection $class $name) (gslt:reading-diagnostic $class $name))
          ($otherResult $otherResult))))
      ($otherResult $otherResult))))

(= (tcalc:eval-linear-generate $path $theory $library $decl)
   (gslt:reply-or-hold (execution:eval-linear-generate $path $theory $library $decl)
     tcalc:eval-linear-generate ($path $theory $library $decl)))
(= (execution:eval-linear-generate $path $theory $library $decl)
   (let $form (case $decl
         (((evaluation-linear (strategy $name)) (strategy $name))
          ((evaluation (strategy $name)) (strategy $name)) ($other $other)))
     (case (strategy:read-execution $path $theory $library $form)
       (((execution $lang $selected)
         (if (== (get-type $selected) String)
             (case (strategy:elaborate $lang $selected)
               (((Ok $resolved) (evlin:install (evlin:generate $lang $resolved)))
                ((strategy:error $why $where) (tcalc:eval-linear-invalid "invalid Strategy block" ($why $where)))))
             (evlin:install (evlin:generate $lang $selected))))
        ((gslt:invalid $why $what) (tcalc:gslt-invalid $why $what))
      ((gslt:no-reading $missing) (gslt:no-reading $missing))
        ((strategy:error $why $where) (tcalc:eval-linear-invalid "invalid Strategy selection" ($why $where)))))))

(= (tcalc:eval-linear-observe $obs $path $theory $library $decl $sort $start)
   (gslt:reply-or-hold (execution:eval-linear-observe $obs $path $theory $library $decl $sort $start)
     tcalc:eval-linear-observe ($obs $path $theory $library $decl $sort $start)))
(= (execution:eval-linear-observe $obs $path $theory $library $decl $sort $start)
   (case (execution:eval-linear-generate $path $theory $library $decl)
     (((tcalc:eval-linear-generated $lang $names $count)
       (case (control:prepare-language $obs $lang $sort $start)
         (((Prepared $read $text) (gslt:obs-answer $read (gslt:obs-run $text)))
          ($otherResult $otherResult))))
      ($otherResult $otherResult))))

; ==============================================================================
; Part 2: Inert Theories & Unified SER-style Execution Profiles
; ==============================================================================

; Load a bare .module theory WITHOUT attaching any execution semantics (stays inert!)
(= (tcalc:theory-def $path $theory $library)
   (gslt:reply-or-hold (execution:theory-def $path $theory $library)
     tcalc:theory-def ($path $theory $library)))
(= (execution:theory-def $path $theory $library)
   (case (gslt:read-module-in $path $theory $library)
     (((gslt:language $lang) (tcalc:inert-theory $path $theory $library $lang))
      ((gslt:invalid $why $what) (tcalc:gslt-invalid $why $what))
      ((gslt:no-reading $missing) (gslt:no-reading $missing)))))

; Parse (exec-profile (focus F) [(valuation V) (resolver R) (effects E) (on-commit-fail F) (floor EPS) (budget N)])
; Returns (Ok (ExecSpec FOCUS-SPEC VR-PROFILE-EXPR)) or a diagnostic
(= (prof:parse-exec $spec)
   (if (and (== (get-metatype $spec) Expression) (not (== $spec ())))
       (let ($h $t) (decons-atom $spec)
         (if (== $h exec-profile)
             (prof:split-entries (gslt:tuple-list $t) none LNil)
             (tcalc:profile-invalid "expected (exec-profile (focus ...) ...)" $spec)))
       (tcalc:profile-invalid "expected (exec-profile (focus ...) ...)" $spec)))

(= (prof:split-entries LNil $focus $vrAcc)
   (case $focus
     ((none (tcalc:profile-invalid "an exec-profile requires (focus ...)" (gslt:list-to-tuple (gslt:reverse $vrAcc))))
      ((some $f)
       (let* (($vrList (gslt:reverse $vrAcc))
              ($hasVal (prof:has-key valuation $vrList))
              ($hasRes (prof:has-key resolver $vrList))
              ($withVal (if $hasVal $vrList (LCons (valuation boolean) $vrList)))
              ($withRes (if $hasRes $withVal (LCons (resolver first-commit) $withVal)))
              ($vrExpr (gslt:tagged profile $withRes)))
         (Ok (ExecSpec $f $vrExpr)))))))

(= (prof:split-entries (LCons $e $es) $focus $vrAcc)
   (if (and (== (get-metatype $e) Expression) (not (== $e ())))
       (let ($h $t) (decons-atom $e)
         (if (== $h focus)
             (let $args (gslt:tuple-list $t)
               (case $args
                 (((LCons $f LNil)
                   (case $focus
                     ((none (prof:split-entries $es (some $f) $vrAcc))
                      ((some $prev) (tcalc:profile-invalid "an exec-profile repeats (focus ...)" $e)))))
                  ($bad (tcalc:profile-invalid "malformed (focus ...) entry" $e)))))
             (prof:split-entries $es $focus (LCons $e $vrAcc))))
       (tcalc:profile-invalid "malformed exec-profile entry" $e)))

(= (prof:has-key $k LNil) False)
(= (prof:has-key $k (LCons $e $es))
   (if (and (== (get-metatype $e) Expression) (not (== $e ())))
       (let ($h $t) (decons-atom $e) (if (== $h $k) True (prof:has-key $k $es)))
       (prof:has-key $k $es)))

(= (prof:cek-declaration $entries)
   (case $entries ((((strategy $name)) (strategy $name)) ($other (cons-atom evaluation $entries)))))

; Identify focus kind & validate statically against the theory
; Focus kinds: agenda | evaluation-linear | cek | dispatch | logic
(= (prof:check-focus $path $theory $library $focus)
   (if (and (== (get-metatype $focus) Expression) (not (== $focus ())))
       (let ($h $t) (decons-atom $focus)
         (if (== $h agenda)
             (case (execution:control-generate $path $theory $library $focus)
               (((tcalc:control-generated $lang $ctrl $names $cnt) (Ok (FocusOk agenda (gslt:length $names) $cnt)))
                ($otherResult $otherResult)))
         (if (or (== $h evaluation-linear) (== $h evaluation))
             (case (execution:eval-linear-generate $path $theory $library $focus)
               (((tcalc:eval-linear-generated $lang $names $cnt) (Ok (FocusOk evaluation-linear (gslt:length $names) $cnt)))
                ($otherResult $otherResult)))
         (if (== $h cek)
             (let $evalDecl (prof:cek-declaration $t)
               (case (execution:cek-generate $path $theory $library $evalDecl)
                 (((tcalc:cek-generated $lang $ctrl $names $cnt) (Ok (FocusOk cek (gslt:length $names) $cnt)))
                  ($otherResult $otherResult))))
         (if (== $h dispatch)
             (case (execution:dispatch-generate $path $theory $library $focus)
               (((tcalc:dispatch-generated $lang $ctrl $names $cnt) (Ok (FocusOk dispatch (gslt:length $names) $cnt)))
                ($otherResult $otherResult)))
         (if (== $h logic)
             (case (execution:logic-check $path $theory $library $focus)
               (((tcalc:logic-checked $clauses $modes) (Ok (FocusOk logic $clauses $modes)))
                ($otherResult $otherResult)))
             (gslt:no-reading (focus $focus))))))))
       (tcalc:profile-invalid "malformed focus schema" $focus)))

; Pair an inert theory with a declarative (exec-profile ...)
(= (tcalc:profile-def $theoryVal $execProfile)
   (gslt:reply-or-hold (execution:profile-def $theoryVal $execProfile)
     tcalc:profile-def ($theoryVal $execProfile)))
(= (execution:profile-def $theoryVal $execProfile)
   (case $theoryVal
     (((tcalc:inert-theory $path $theory $library $lang)
       (case (prof:parse-exec $execProfile)
         (((Ok (ExecSpec $focus $vrProfile))
           (case (execution:resolve-check $vrProfile)
             (((tcalc:resolve-checked $v $r $e $b)
               (case (prof:check-focus $path $theory $library $focus)
                 (((Ok (FocusOk $kind $n1 $n2))
                   (tcalc:profile-ready $path $theory $library $kind $focus $vrProfile (summary $kind $n1 $n2 $v $r $e $b)))
                  ($otherResult $otherResult))))
              ($otherResult $otherResult))))
          ($otherResult $otherResult))))
      ($other (tcalc:profile-invalid "expected an inert theory from (execution:theory-def ...)" $theoryVal)))))

; Normalize observation / logic result into one uniform envelope:
;   (profile-verdict yes WITNESS) | (profile-verdict no ()) | (profile-verdict pending REASON)
(= (prof:norm-obs $v)
   (case $v
     (((observed yes) (profile-verdict yes ()))
      ((observed yes $d) (profile-verdict yes $d))
      ((observed no) (profile-verdict no ()))
      ((observed no $d) (profile-verdict no ()))
      ((observed unknown) (profile-verdict pending unknown))
      ((observed unknown $d) (profile-verdict pending unknown))
      ($otherResult $otherResult))))

(= (prof:norm-logic $v)
   (case $v
     (((logic-proved $w) (profile-verdict yes $w))
      ((logic-no) (profile-verdict no ()))
      ((logic-floundered $rem) (profile-verdict pending floundered))
      ((logic-unknown $r) (profile-verdict pending unknown))
      ($otherResult $otherResult))))

; Observe/query a ready profile — an inert theory waits for a profile
; Queries:
;   for agenda / evaluation-linear / cek / dispatch: (query-obs OBS SORT START)
;   for logic:                                       (query-logic GOALS)
(= (tcalc:profile-observe $target $query)
   (gslt:reply-or-hold (execution:profile-observe $target $query)
     tcalc:profile-observe ($target $query)))
(= (execution:profile-observe $target $query)
   (case $target
     (((tcalc:inert-theory $p $th $lib $lang)
       (gslt:no-reading (execution-profile $p)))
      ((tcalc:profile-ready $path $theory $library $kind $focus $vr $sum)
       (case $kind
         ((agenda
           (case $query
             (((query-obs $obs $sort $start)
               (prof:norm-obs (execution:control-observe $obs $path $theory $library $focus $sort $start)))
              ($bad (tcalc:profile-invalid "agenda profile expects (query-obs OBS SORT START)" $query)))))
          (evaluation-linear
           (case $query
             (((query-obs $obs $sort $start)
               (prof:norm-obs (execution:eval-linear-observe $obs $path $theory $library $focus $sort $start)))
              ($bad (tcalc:profile-invalid "evaluation-linear profile expects (query-obs OBS SORT START)" $query)))))
          (cek
           (case $query
             (((query-obs $obs $sort $start)
               (let ($h $t) (decons-atom $focus)
                 (prof:norm-obs (execution:cek-observe $obs $path $theory $library (prof:cek-declaration $t) $sort $start))))
              ($bad (tcalc:profile-invalid "cek profile expects (query-obs OBS SORT START)" $query)))))
          (dispatch
           (case $query
             (((query-obs $obs $sort $start)
               (prof:norm-obs (execution:dispatch-observe $obs $path $theory $library $focus $sort $start)))
              ($bad (tcalc:profile-invalid "dispatch profile expects (query-obs OBS SORT START)" $query)))))
          (logic
           (case $query
             (((query-logic $goals)
               (prof:norm-logic (execution:logic-query $path $theory $library $focus $goals)))
              ($bad (tcalc:profile-invalid "logic profile expects (query-logic GOALS)" $query))))))))
      ($other (tcalc:profile-invalid "expected a ready profile from (execution:profile-def ...)" $target)))))

; Translate (pcand NAME READY-PROFILE QUERY GRADE PLAN ANSWER) into lazy (obs-profile ...) guards,
; statically checking bare inert theories before evaluation begins!
(= (prof:lower-guard $ready $query)
   (case $ready
     (((tcalc:inert-theory $p $th $lib $lang)
       (gslt:no-reading (execution-profile $p)))
      ((tcalc:profile-ready $path $theory $library $kind $focus $vr $sum)
       (Ok (obs-profile (tcalc:profile-ready $path $theory $library $kind $focus $vr $sum) $query)))
      ($other (tcalc:profile-invalid "expected a ready profile in candidate guard" $ready)))))

(= (prof:lower-pcands LNil) (Ok LNil))
(= (prof:lower-pcands (LCons $pc $pcs))
   (case $pc
     (((pcand $name $ready $query $grade $plan $answer)
       (case (prof:lower-guard $ready $query)
         (((Ok $guard)
           (case (prof:lower-pcands $pcs)
             (((Ok $rest) (Ok (LCons (cand $name $guard $grade $plan $answer) $rest))) ($bad $bad))))
          ($bad $bad))))
      ($other (tcalc:profile-invalid "malformed profile candidate (expected (pcand NAME PROFILE QUERY GRADE PLAN ANSWER))" $pc)))))

; Resolve across profile-guarded candidates using a governing ready profile (or raw (profile ...))
(: tcalc:profile-resolve (-> Atom Atom %Undefined%))
(: execution:profile-resolve (-> Atom Atom %Undefined%))
(= (tcalc:profile-resolve $governor $pcandsTuple)
   (gslt:reply-or-hold (execution:profile-resolve $governor $pcandsTuple)
     tcalc:profile-resolve ($governor $pcandsTuple)))
(= (execution:profile-resolve $governor $pcandsTuple)
   (if (not (== (get-metatype $pcandsTuple) Expression))
       (tcalc:profile-invalid "candidates must be an expression tuple" $pcandsTuple)
       (let $vrProf (case $governor
                      (((tcalc:profile-ready $p $th $lib $k $f $vr $sum) (Ok $vr))
                       ((tcalc:inert-theory $p $th $lib $lang)
                        (gslt:no-reading (execution-profile $p)))
                       ($other (Ok $governor))))
         (case $vrProf
           (((Ok $vr)
             (case (prof:lower-pcands (gslt:tuple-list $pcandsTuple))
               (((Ok $cands) (let $candsExpr (gslt:list-to-tuple $cands) (execution:resolve $vr $candsExpr)))
                ($bad $bad))))
            ($bad $bad))))))
