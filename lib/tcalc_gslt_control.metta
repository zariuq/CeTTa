; Control generated from declarations.  A GSLT module states its logic; a declaration says how it
; is run; the generator lowers the two to rules of an ordinary language, which the module compiler
; installs (lib/tcalc_gslt.metta, docs/tcalc.md section 11) and an observation runs
; (lib/tcalc_gslt_observe.metta).
;
;   !(import! &self "lib/tcalc_gslt_control.metta")
;   !(tcalc:control-generate PATH THEORY LIBRARY DECLARATION)
;       ; (tcalc:control-generated LANGUAGE CONTROL RULES CLAUSES), or a refusal
;   !(tcalc:control-observe OBSERVATION PATH THEORY LIBRARY DECLARATION SORT START)
;       ; (observed VERDICT ...), or a refusal
;   !(tcalc:control-observe-write OBSERVATION PATH THEORY LIBRARY DECLARATION SORT START OUT)
;       ; (tcalc:gslt-written OUT), or a refusal
;
; LANGUAGE is the generated language, CONTROL how its runs start and halt, RULES the names of its
; rules and CLAUSES the number of clauses the compiler installs for it.  A refusal is
; (tcalc:control-refused REASON DETAIL) for the declaration, or the reader's or compiler's own
; refusal, unchanged.
;
; ---- (agenda (judgment J) (holds Y)) ----
; The rules whose left side applies J are inference clauses: each rewrites J(c) to the nullary Y,
; Y of J's sort, and its premises, in order, are J(p) ~> Y.  A premise's arguments may extend the
; conclusion's (a context "Assume"(a, g) in place of g); the extension is the premise's own, since
; every goal carries its arguments.  The clauses are lowered to an agenda machine over two new
; sorts, JGoals and JState, with constructors JEnd and JAgenda(goal, rest) of JGoals and JRun(goals)
; and JDone of JState:
;     clause L:  JRun(JAgenda(J(c), rest)) ~> JRun(JAgenda(J(p1), ... JAgenda(J(pn), rest)))
;     JFinish:   JRun(JEnd) ~> JDone
; The agenda-tail variable is chosen fresh against all names (free variables, rests, context and
; binder names) in each clause.  A run starts at JRun(JAgenda(GOAL, JEnd)) and halts at JDone,
; which no rule reads.  Refused: unknown or repeated declaration keys; undeclared J or Y; J equal
; to Y; non-nullary or differently sorted Y; no inference clauses for J; a clause whose right side
; is not Y; a premise that is not J(p) ~> Y; a premise mentioning a variable the conclusion does
; not bind; a clause with a binding declaration; or any colliding generated sort, constructor or
; rule name.
;
; ---- (evaluation (values V ...) (strict C I ...) ...) ----
; The module's rules are its redexes, at the root.  A strict declaration lists the positions of C's
; arguments that are evaluated, in order: position I is evaluated once each position before it in
; the list holds a value, a term headed by a constructor among the values.  Lowered:
;     each strict position I of C, for each choice of values at the positions before it:
;         if x ~> y then C(.., v.., x, ..) ~> C(.., v.., y, ..)
;     each rule whose left side applies C with a variable at a strict position: the variable
;         instantiated by each value of its sort, with fresh generated variable names
; If a demanded operand's sort has no declared values, the root rule cannot fire. Check its
; original clause before discarding it. The contextual rules can still evaluate the operand.
; On a potentially returning head, a concrete strict pattern must be headed by a value.
; Refused: unknown or repeated declaration keys; undeclared
; or duplicated value/strict constructors; a constructor declared both value and strict;
; repeated, out-of-range or binder-holding strict positions; a strict operand whose pattern head is
; not a declared value on a possibly returning head; a bare-variable rule bypassing strict
; evaluation; a value/strict constructor whose
; arguments are not terms or single binders; a module rule with a step premise; or any rule-name
; collision.

!(import! &self "tcalc_gslt_observe.metta")
!(import! &self "tcalc_gslt_strategy.metta")

(= (control:refused $why $what) (tcalc:control-refused $why $what))

; ---- lists ----
(= (control:append LNil $ys) $ys)
(= (control:append (LCons $x $xs) $ys) (LCons $x (control:append $xs $ys)))
(= (control:member $x LNil) False)
(= (control:member $x (LCons $y $ys)) (if (== $x $y) True (control:member $x $ys)))
(= (control:length LNil) 0)
(= (control:length (LCons $x $xs)) (+ 1 (control:length $xs)))
(= (control:nth (LCons $x $xs) $i) (if (== $i 0) $x (control:nth $xs (- $i 1))))
(= (control:remove-var $x LNil) LNil)
(= (control:remove-var $x (LCons ($y $s) $rest))
   (if (== $x $y) (control:remove-var $x $rest) (LCons ($y $s) (control:remove-var $x $rest))))
(= (control:unbound LNil $bound) LNil)
(= (control:unbound (LCons $x $xs) $bound)
   (if (control:member $x $bound) (control:unbound $xs $bound) (LCons $x (control:unbound $xs $bound))))
(= (control:any-member LNil $ys) False)
(= (control:any-member (LCons $x $xs) $ys) (if (control:member $x $ys) True (control:any-member $xs $ys)))
(= (control:first-dup LNil $seen) none)
(= (control:first-dup (LCons $x $xs) $seen)
   (if (control:member $x $seen) (some $x) (control:first-dup $xs (LCons $x $seen))))
(= (control:fresh-name $base $used)
   (if (control:member $base $used)
       (control:fresh-name (format-args "{}_" ($base)) $used)
       $base))

; ---- all names in a rule (free vars, rests, context vars, binder display names) ----
(= (control:all-pattern-names $p)
   (case $p
     (((fvar $n) (LCons $n LNil))
      ((bvar $i) LNil)
      ((apply $l $args) (control:all-pattern-names-list $args))
      ((coll $k $elems none) (control:all-pattern-names-list $elems))
      ((coll $k $elems (some $r)) (control:append (control:all-pattern-names-list $elems) (LCons $r LNil)))
      ((lambda none $b) (control:all-pattern-names $b))
      ((lambda (some $bn) $b) (LCons $bn (control:all-pattern-names $b)))
      ((mlambda $k $bns $b) (control:append $bns (control:all-pattern-names $b)))
      ((subst $b $v) (control:append (control:all-pattern-names $b) (control:all-pattern-names $v)))
      ($o LNil))))
(= (control:all-pattern-names-list LNil) LNil)
(= (control:all-pattern-names-list (LCons $p $ps))
   (control:append (control:all-pattern-names $p) (control:all-pattern-names-list $ps)))
(= (control:all-premise-names $pr)
   (case $pr
     (((query $r $args) (control:all-pattern-names-list $args))
      ((fresh $x $t) (LCons $x (control:all-pattern-names $t)))
      ((step $s $t) (control:append (control:all-pattern-names $s) (control:all-pattern-names $t)))
      ((scoped $bs $ty $s $t) (control:append (control:all-pattern-names $s) (control:all-pattern-names $t)))
      ((allof $c $x $b) (LCons $c (LCons $x (control:all-premise-names $b))))
      ($o LNil))))
(= (control:all-premises-names LNil) LNil)
(= (control:all-premises-names (LCons $p $ps))
   (control:append (control:all-premise-names $p) (control:all-premises-names $ps)))
(= (control:ctx-names LNil) LNil)
(= (control:ctx-names (LCons ($x $t) $rest)) (LCons $x (control:ctx-names $rest)))
(= (control:all-rule-names $ctx $ps $lhs $rhs)
   (control:append (control:ctx-names $ctx)
     (control:append (control:all-premises-names $ps)
       (control:append (control:all-pattern-names $lhs) (control:all-pattern-names $rhs)))))

; ---- the language ----
(= (control:find-grule $label LNil) none)
(= (control:find-grule $label (LCons $g $gs))
   (case $g
     (((grule $l $c $ps $b $r) (if (== $l $label) (some $g) (control:find-grule $label $gs)))
      ($o (control:find-grule $label $gs)))))
(= (control:labels LNil) LNil)
(= (control:labels (LCons $g $gs))
   (case $g (((grule $l $c $ps $b $r) (LCons $l (control:labels $gs))) ($o (control:labels $gs)))))
(= (control:rule-names LNil) LNil)
(= (control:rule-names (LCons $r $rs))
   (case $r (((rewrite $l $c $p $lhs $rhs $b) (LCons $l (control:rule-names $rs))) ($o (control:rule-names $rs)))))
(= (control:has-head $j LNil) False)
(= (control:has-head $j (LCons $r $rs))
   (case $r
     (((rewrite $l $c $p (apply $h $args) $rhs $b) (if (== $h $j) True (control:has-head $j $rs)))
      ($o (control:has-head $j $rs)))))

; ---- strict declaration parsing (no unknown or duplicate keys) ----
(= (control:parse-agenda-entries LNil $j $y)
   (case (Pt $j $y)
     (((Pt (some $jv) (some $yv)) (Ok (AgendaSpec $jv $yv)))
      ($o (control:refused "an agenda declaration names (judgment J) and (holds Y)" (Pt $j $y))))))
(= (control:parse-agenda-entries (LCons $e $es) $j $y)
   (if (and (== (get-metatype $e) Expression) (not (== $e ())))
       (let ($h $t) (decons-atom $e)
         (let $args (gslt:tuple-list $t)
           (if (== $h judgment)
               (case $args
                 (((LCons $v LNil)
                   (case $j
                     ((none (control:parse-agenda-entries $es (some $v) $y))
                      ((some $prev) (control:refused "an agenda declaration repeats (judgment ...)" $e)))))
                  ($bad (control:refused "an unknown or malformed agenda declaration entry" $e))))
           (if (== $h holds)
               (case $args
                 (((LCons $v LNil)
                   (case $y
                     ((none (control:parse-agenda-entries $es $j (some $v)))
                      ((some $prev) (control:refused "an agenda declaration repeats (holds ...)" $e)))))
                  ($bad (control:refused "an unknown or malformed agenda declaration entry" $e))))
               (control:refused "an unknown or malformed agenda declaration entry" $e)))))
       (control:refused "an unknown or malformed agenda declaration entry" $e)))

(= (control:parse-eval-entries LNil $vals $stricts)
   (case $vals
     ((none (control:refused "an evaluation declaration names (values V ...)" $stricts))
      ((some $vs) (Ok (EvalSpec $vs $stricts))))))
(= (control:parse-eval-entries (LCons $e $es) $vals $stricts)
   (if (and (== (get-metatype $e) Expression) (not (== $e ())))
       (let ($h $t) (decons-atom $e)
         (let $args (gslt:tuple-list $t)
           (if (== $h values)
               (case $vals
                 ((none (control:parse-eval-entries $es (some $args) $stricts))
                  ((some $prev) (control:refused "an evaluation declaration repeats (values ...)" $e))))
           (if (== $h strict)
               (control:parse-eval-entries $es $vals (control:append $stricts (LCons $args LNil)))
               (control:refused "an unknown or malformed evaluation declaration entry" $e)))))
       (control:refused "an unknown or malformed evaluation declaration entry" $e)))

; ---- the operations ----
(= (tcalc:control-generate $path $theory $library $decl)
   (case (strategy:read-execution $path $theory $library $decl)
     (((execution $lang $selected) (control:install (control:generate $lang $selected)))
      ((gslt:refused $why $what) (tcalc:gslt-refused $why $what))
      ((strategy:error $why $where) (control:refused "invalid Strategy selection" ($why $where))))))

; the generated language is installed by the module compiler: its refusal is the generation's
(= (control:install $generated)
   (case $generated
     (((Generated $lang $control)
       (case (gslt:compile-language LNil $lang LNil)
         (((Ok $clauses)
           (case $lang
             (((language $n $s $g $e $rules)
               (tcalc:control-generated $lang $control (control:rule-names $rules) (control:length $clauses))))))
          ($refused $refused))))
      ($refused $refused))))

(= (control:generate $lang $decl)
   (if (== (get-type $decl) String)
       (case (strategy:elaborate $lang $decl)
         (((Ok $resolved) (control:generate-declaration $lang $resolved))
          ((strategy:error $why $where) (control:refused "invalid Strategy block" ($why $where)))))
       (control:generate-declaration $lang $decl)))

(= (control:generate-declaration $lang $decl)
   (if (and (== (get-metatype $decl) Expression) (not (== $decl ())))
       (let ($head $tail) (decons-atom $decl)
         (if (== $head agenda) (control:agenda-entries $lang (gslt:tuple-list $tail))
         (if (== $head evaluation) (control:evaluation $lang (gslt:tuple-list $tail))
             (control:refused "a declaration that is neither (agenda ...) nor (evaluation ...)" $decl))))
       (control:refused "a declaration that is neither (agenda ...) nor (evaluation ...)" $decl)))

(= (tcalc:control-observe $obs $path $theory $library $decl $sort $start)
   (case (control:prepare $obs $path $theory $library $decl $sort $start)
     (((Prepared $read $text) (gslt:obs-answer $read (gslt:obs-run $text)))
      ($refused $refused))))

(= (tcalc:control-observe-write $obs $path $theory $library $decl $sort $start $out)
   (case (control:prepare $obs $path $theory $library $decl $sort $start)
     (((Prepared $read $text) (let $w (fs:write $out $text) (tcalc:gslt-written $out)))
      ($refused $refused))))

(= (control:prepare $obs $path $theory $library $decl $sort $start)
   (case (tcalc:control-generate $path $theory $library $decl)
     (((tcalc:control-generated $lang $control $names $count) (control:prepare-control $obs $lang $control $sort $start))
      ($refused $refused))))

(= (control:prepare-control $obs $lang $control $sort $start)
   (case $control
     (((control agenda $jsort $state $run $cons $end $done)
       (if (== $sort $jsort)
           (control:prepare-language (control:with-halt $obs $done) $lang $state
             (format-args "\"{}\"(\"{}\"({}, \"{}\"))" ($run $cons $start $end)))
           (control:refused "an agenda's start is a goal of the judgment's sort" (Pt $sort $jsort))))
      ((control evaluation) (control:prepare-language $obs $lang $sort $start)))))

; an observation with no target observes the halting state
(= (control:with-halt $obs $done)
   (case (gslt:obs-entries $obs)
     (((some $entries)
       (if (control:has-target $entries)
           $obs
           (let ($head $rest) (decons-atom $obs)
             (cons-atom $head (cons-atom (target (term (format-args "\"{}\"" ($done)))) $rest)))))
      (none $obs))))
(= (control:has-target LNil) False)
(= (control:has-target (LCons $e $es))
   (case $e (((target $t) True) ((ltl $f) True) ($o (control:has-target $es)))))

(= (control:prepare-language $obs $lang $sort $start)
   (case (gslt:obs-entries $obs)
     (((some $entries)
       (let $read (gslt:obs-read $entries)
         (case (gslt:obs-text $read (gslt:obs-read-count $read) $lang LNil $sort $start LNil)
           (((Text $text $search) (Prepared (gslt:obs-with-search $read $search) $text))
            ($refused $refused)))))
      (none (control:refused "an observation that is not (observe ENTRY ...)" $obs)))))

; ---- agenda ----
(= (control:agenda-entries $lang $entries)
   (case (control:parse-agenda-entries $entries none none)
     (((Ok (AgendaSpec $j $y)) (control:agenda $lang $j $y))
      ($bad $bad))))

(= (control:agenda $lang $j $y)
   (case $lang
     (((language $name $sorts $grules $eqs $rules)
       (case (Pt (control:find-grule $j $grules) (control:find-grule $y $grules))
         (((Pt (some (grule $jl $jsort $jps $jb $jr)) (some (grule $yl $ysort $yps $yb $yr)))
           (if (== $j $y) (control:refused "the judgment and verdict are the same constructor" $j)
           (if (not (== $yps LNil)) (control:refused "the verdict is a nullary constructor" $y)
           (if (not (== $ysort $jsort)) (control:refused "the verdict has the judgment's sort" (Pt $y $ysort $jsort))
           (if (not (control:has-head $j $rules)) (control:refused "an agenda's judgment has no inference clauses" $j)
             (let* (($goals (format-args "{}Goals" ($j))) ($state (format-args "{}State" ($j)))
                    ($end (format-args "{}End" ($j))) ($cons (format-args "{}Agenda" ($j)))
                    ($run (format-args "{}Run" ($j))) ($done (format-args "{}Done" ($j)))
                    ($finish (format-args "{}Finish" ($j))) ($names (Names $j $y $goals $cons $run)))
               (if (control:any-member (gslt:base-types (LCons $goals (LCons $state LNil))) (gslt:base-types $sorts))
                   (control:refused "a generated sort the module already declares" (Pt $goals $state))
               (if (control:any-member (LCons $end (LCons $cons (LCons $run (LCons $done LNil)))) (control:labels $grules))
                   (control:refused "a generated constructor the module already declares" (Pt $end $cons $run $done))
               (if (control:member $finish (control:rule-names $rules))
                   (control:refused "a generated rule name the module already uses" $finish)
                 (case (control:check-agenda-equations $eqs (LCons $end (LCons $cons (LCons $run (LCons $done LNil)))))
                   (((Ok ok)
                     (case (control:lower-rules $names (LCons $end (LCons $cons (LCons $run (LCons $done LNil)))) $rules)
                       (((Ok $lowered)
                         (let $all-rules (control:append $lowered
                                           (LCons (rewrite $finish LNil LNil (apply $run (LCons (apply $end LNil) LNil)) (apply $done LNil) none) LNil))
                           (case (control:first-dup (control:rule-names $all-rules) LNil)
                             (((some $dup) (control:refused "a generated rule name collides with another rule" $dup))
                              (none
                               (Generated
                                 (language $name (gslt:extend-sorts $sorts (LCons $goals (LCons $state LNil)))
                                   (control:append $grules
                                     (LCons (grule $end $goals LNil none bare)
                                     (LCons (grule $cons $goals (LCons (psimple "goal" (tbase $jsort)) (LCons (psimple "rest" (tbase $goals)) LNil)) none bare)
                                     (LCons (grule $run $state (LCons (psimple "goals" (tbase $goals)) LNil) none bare)
                                     (LCons (grule $done $state LNil none bare) LNil)))))
                                   $eqs $all-rules)
                                 (control agenda $jsort $state $run $cons $end $done)))))))
                        ($bad $bad))))
                    ($bad $bad))))))))))))
          ((Pt none $o1) (control:refused "an agenda's judgment the module does not declare" $j))
          ((Pt $o2 none) (control:refused "an agenda's verdict the module does not declare" $y))))))))

(= (control:check-agenda-equations LNil $gen) (Ok ok))
(= (control:check-agenda-equations (LCons $eq $eqs) $gen)
   (case $eq
     (((equation $n $c $ps $l $r $b)
       (case (Pt $l $r)
         (((Pt (fvar $x) $o1) (control:refused "a bare-variable equation could equate the agenda's states" $n))
          ((Pt $o2 (fvar $y)) (control:refused "a bare-variable equation could equate the agenda's states" $n))
          ((Pt (apply $hl $al) (apply $hr $ar))
           (if (or (control:member $hl $gen) (control:member $hr $gen))
               (control:refused "an equation mentions a generated agenda constructor" $n)
               (control:check-agenda-equations $eqs $gen)))
          ($other (control:check-agenda-equations $eqs $gen)))))
      ($other (control:check-agenda-equations $eqs $gen)))))

(= (control:lower-rules $names $gen LNil) (Ok LNil))
(= (control:lower-rules $names $gen (LCons $r $rs))
   (case (control:lower-rule $names $gen $r)
     (((Ok $lowered)
       (case (control:lower-rules $names $gen $rs) (((Ok $rest) (Ok (LCons $lowered $rest))) ($bad $bad))))
      ($bad $bad))))

(= (control:lower-rule $names $gen $rule)
   (case $names
     (((Names $j $y $goals $cons $run)
       (case $rule
         (((rewrite $l $ctx $ps (apply $h $args) $rhs $bind)
           (if (== $h $j) (control:lower-clause $names $l $ctx $ps (apply $h $args) $rhs $bind)
           (if (control:member $h $gen) (control:refused "a rule mentions a generated agenda constructor" (Pt $l $h))
               (Ok $rule))))
          ((rewrite $l $ctx $ps (fvar $x) $rhs $bind)
           (control:refused "a bare-variable rule could rewrite the agenda's states" $l))
          ((rewrite $l $ctx $ps $lhs $rhs $bind)
           (control:refused "a non-constructor rule could interfere with the agenda" $l))
          ($other (Ok $rule))))))))

(= (control:lower-clause (Names $j $y $goals $cons $run) $l $ctx $ps $conc $rhs $bind)
   (if (not (== $bind none)) (control:refused "a clause with a binding declaration" $l)
   (if (not (== $rhs (apply $y LNil))) (control:refused "a clause whose right side is not the verdict" $l)
     (case (control:premise-goals $j $y $ps)
       (((Ok $subgoals)
         (let $unbound (control:unbound (gslt:names-list $subgoals) (gslt:names $conc))
           (if (== $unbound LNil)
               (let $restVar (control:fresh-name "agendaRest" (control:all-rule-names $ctx $ps $conc $rhs))
                 (Ok (rewrite $l (control:append $ctx (LCons ($restVar (tbase $goals)) LNil)) LNil
                       (apply $run (LCons (apply $cons (LCons $conc (LCons (fvar $restVar) LNil))) LNil))
                       (apply $run (LCons (control:push $cons $subgoals (fvar $restVar)) LNil))
                       none)))
               (control:refused "a premise variable the conclusion does not bind" (Pt $l $unbound)))))
        ($bad $bad))))))

(= (control:premise-goals $j $y LNil) (Ok LNil))
(= (control:premise-goals $j $y (LCons $p $ps))
   (case $p
     (((step (apply $h $args) $t)
       (if (== (Pt $h $t) (Pt $j (apply $y LNil)))
           (case (control:premise-goals $j $y $ps) (((Ok $gs) (Ok (LCons (apply $h $args) $gs))) ($bad $bad)))
           (control:refused "a premise that is not the judgment holding" $p)))
      ($other (control:refused "a premise that is not the judgment holding" $p)))))

(= (control:push $cons LNil $tail) $tail)
(= (control:push $cons (LCons $g $gs) $tail) (apply $cons (LCons $g (LCons (control:push $cons $gs $tail) LNil))))

; ---- evaluation ----
(= (control:evaluation $lang $entries)
   (case $lang
     (((language $name $sorts $grules $eqs $rules)
       (case (control:parse-eval-entries $entries none LNil)
         (((Ok (EvalSpec $values $stricts))
           (case (control:first-dup $values LNil)
             (((some $dup) (control:refused "a value constructor listed twice" $dup))
              (none
               (case (control:check-values $values $grules)
                 (((Ok $vals)
                   (case (control:check-stricts $stricts $grules $values LNil)
                     (((Ok $strs)
                       (case (control:no-step-premises $rules)
                         (((Ok ok)
                           (case (control:check-eval-equations $eqs $values)
                             (((Ok ok)
                               (case (control:guard-rules $rules $lang $strs $vals $values)
                                 (((Ok $guarded)
                                   (control:finish-evaluation $name $sorts $grules $eqs $guarded $strs $vals))
                                  ($bad $bad))))
                              ($bad $bad))))
                          ($bad $bad))))
                      ($bad $bad))))
                  ($bad $bad)))))))
          ($bad $bad)))))))

; each value: (Value LABEL SORT PARAMS)
(= (control:check-values LNil $grules) (Ok LNil))
(= (control:check-values (LCons $v $vs) $grules)
   (case (control:find-grule $v $grules)
     ((none (if (and (== (get-metatype $v) Expression) (not (== $v ())))
                (case (gslt:tuple-list $v)
                  (((LCons value-at $fields) (control:refused "recursive value fields require the linear or CEK lowering" $v))
                   ($other (control:refused "a value constructor the module does not declare" $v))))
                (control:refused "a value constructor the module does not declare" $v)))
      ((some (grule $l $c $ps $b $r))
       (if (gslt:eval-parameters $ps)
           (case (control:check-values $vs $grules) (((Ok $rest) (Ok (LCons (Value $l $c $ps) $rest))) ($bad $bad)))
           (control:refused "a value constructor whose arguments are not terms or single binders" $v))))))

; each strict declaration: (Strict LABEL PARAMS POSITIONS)
(= (control:check-stricts LNil $grules $values $seen) (Ok LNil))
(= (control:check-stricts (LCons $s $ss) $grules $values $seen)
   (case $s
     (((LCons $c $positions)
       (if (control:member $c $seen) (control:refused "a strict constructor declared twice" $c)
       (if (control:member $c $values) (control:refused "a constructor declared both value and strict" $c)
         (case (control:find-grule $c $grules)
           ((none (control:refused "a strict constructor the module does not declare" $c))
            ((some (grule $l $cat $ps $b $r))
             (if (== $positions LNil)
                 (control:check-stricts $ss $grules $values (LCons $c $seen))
             (if (not (gslt:eval-parameters $ps))
                 (control:refused "a strict constructor whose arguments are not terms or single binders" $c)
             (case (control:first-dup $positions LNil)
               (((some $dup) (control:refused "a strict declaration repeats a position" (Pt $c $dup)))
                (none
                 (case (gslt:check-eval-positions tcalc:control-refused $c $positions $ps)
                   (((Ok ok)
                     (case (control:check-stricts $ss $grules $values (LCons $c $seen))
                       (((Ok $rest) (Ok (LCons (Strict $c $ps $positions) $rest))) ($bad $bad))))
                    ($bad $bad))))))))))))))
      ($o (control:refused "a strict declaration is (strict C I ...)" $s)))))

(= (control:no-step-premises LNil) (Ok ok))
(= (control:no-step-premises (LCons $r $rs))
   (case $r
     (((rewrite $l $ctx $ps $lhs $rhs $b)
       (if (control:has-step $ps) (control:refused "a module rule with a step premise beside an evaluation declaration" $l)
           (control:no-step-premises $rs)))
      ($o (control:no-step-premises $rs)))))
(= (control:has-step LNil) False)
(= (control:has-step (LCons $p $ps))
   (case $p
     (((step $a $b) True)
      ((scoped $bs $t $a $b) True)
      ((allof $c $x $body) (if (control:has-step (LCons $body LNil)) True (control:has-step $ps)))
      ($o (control:has-step $ps)))))

(= (control:strict-of $c LNil) none)
(= (control:strict-of $c (LCons (Strict $l $ps $positions) $ss))
   (if (== $l $c) (some (Strict $l $ps $positions)) (control:strict-of $c $ss)))

(= (control:param-sort $p) (case $p (((psimple $n (tbase $s)) $s) ((pabs $b $n (tbase $s)) $s))))
(= (control:values-of-sort $sort LNil) LNil)
(= (control:values-of-sort $sort (LCons (Value $l $c $ps) $vs))
   (if (== $c $sort) (LCons (Value $l $c $ps) (control:values-of-sort $sort $vs)) (control:values-of-sort $sort $vs)))
(= (control:is-value-of-sort $head $sort LNil) False)
(= (control:is-value-of-sort $head $sort (LCons (Value $l $c $ps) $vs))
   (if (and (== $l $head) (== $c $sort)) True (control:is-value-of-sort $head $sort $vs)))

; a value's pattern with fresh variables avoiding USED: (Filled PATTERN CONTEXT USED')
(= (control:value-pattern-fresh (Value $l $c $ps) $prefix $used)
   (case (control:fill-list-fresh $ps $prefix 0 $used)
     (((ArgsU $args $ctx $used2) (Filled (apply $l $args) $ctx $used2)))))
(= (control:fill-list-fresh LNil $prefix $k $used) (ArgsU LNil LNil $used))
(= (control:fill-list-fresh (LCons $p $ps) $prefix $k $used)
   (let* (($x (control:fresh-name (format-args "{}{}" ($prefix $k)) $used))
          ($used1 (LCons $x $used))
          ($rest (control:fill-list-fresh $ps $prefix (+ $k 1) $used1)))
     (case $rest
       (((ArgsU $args $ctx $used2)
         (let (some (Arg $pattern $type)) (gslt:eval-argument $p $x)
           (ArgsU (LCons $pattern $args) (LCons ($x $type) $ctx) $used2)))))))

; substitution of a pattern for a variable
(= (control:subst-var $x $by $p)
   (case $p
     (((fvar $y) (if (== $y $x) $by $p))
      ((apply $c $args) (apply $c (control:subst-list $x $by $args)))
      ((lambda $n $b) (lambda $n (control:subst-var $x $by $b)))
      ((mlambda $k $ns $b) (mlambda $k $ns (control:subst-var $x $by $b)))
      ((subst $b $r) (subst (control:subst-var $x $by $b) (control:subst-var $x $by $r)))
      ((coll $k $elems $rest) (coll $k (control:subst-list $x $by $elems) $rest))
      ($o $p))))
(= (control:subst-list $x $by LNil) LNil)
(= (control:subst-list $x $by (LCons $p $ps)) (LCons (control:subst-var $x $by $p) (control:subst-list $x $by $ps)))
(= (control:subst-premises $x $by LNil) LNil)
(= (control:subst-premises $x $by (LCons $p $ps))
   (LCons (control:subst-premise $x $by $p) (control:subst-premises $x $by $ps)))
(= (control:subst-premise $x $by $p)
   (case $p
     (((step $a $b) (step (control:subst-var $x $by $a) (control:subst-var $x $by $b)))
      ((scoped $bs $t $a $b) (scoped $bs $t (control:subst-var $x $by $a) (control:subst-var $x $by $b)))
      ((query $r $args) (query $r (control:subst-list $x $by $args)))
      ((fresh $y $t) (fresh $y (control:subst-var $x $by $t)))
      ((allof $c $y $body) (if (== $y $x) $p (allof $c $y (control:subst-premise $x $by $body))))
      ($o $p))))

; -- equations beside evaluation: no bare-variable equation and no equation rewriting a declared value
(= (control:check-eval-equations LNil $values) (Ok ok))
(= (control:check-eval-equations (LCons $eq $eqs) $values)
   (case $eq
     (((equation $n $c $ps $l $r $b)
       (case (Pt $l $r)
         (((Pt (fvar $x) $o1) (control:refused "a bare-variable equation bypasses strict evaluation" $n))
          ((Pt $o2 (fvar $y)) (control:refused "a bare-variable equation bypasses strict evaluation" $n))
          ((Pt (apply $hl $al) (apply $hr $ar))
           (if (control:member $hl $values)
               (control:refused "an equation rewrites a declared value constructor" (Pt $n $hl))
           (if (control:member $hr $values)
               (control:refused "an equation rewrites a declared value constructor" (Pt $n $hr))
               (control:check-eval-equations $eqs $values))))
          ($other (control:check-eval-equations $eqs $values)))))
      ($other (control:check-eval-equations $eqs $values)))))

; -- redexes guarded: declared value heads must be irreducible; strict operands must be fvars or values
(= (control:guard-rules LNil $lang $strs $vals $values) (Ok LNil))
(= (control:guard-rules (LCons $r $rs) $lang $strs $vals $values)
   (case (control:guard-rule $r $lang $strs $vals $values)
     (((Ok $here)
       (case (control:guard-rules $rs $lang $strs $vals $values)
         (((Ok $rest) (Ok (control:append $here $rest))) ($bad $bad))))
      ($bad $bad))))
(= (control:guard-rule $r $lang $strs $vals $values)
   (case $r
     (((rewrite $l $ctx $ps (apply $c $args) $rhs $b)
       (if (control:member $c $values)
           (control:refused "a value constructor has a root rewrite rule" (Pt $l $c))
           (case (control:strict-of $c $strs)
             (((some (Strict $c2 $params $positions))
               (case (gslt:unreturning-slot $params $positions $vals)
                 (((some $blocked)
                   (case (gslt:check-unused-rule $lang $r) (((Ok ok) (Ok LNil)) ($bad $bad))))
                  (none (case (control:guarded-vars $l $args $params $positions $vals)
                          (((Ok $gvars) (control:instantiate (LCons $r LNil) $gvars $vals))
                           ($bad $bad)))))))
              (none (Ok (LCons $r LNil)))))))
      ((rewrite $l $ctx $ps (fvar $x) $rhs $b)
       (control:refused "a bare-variable rule bypasses strict evaluation" $l))
      ($o (Ok (LCons $r LNil))))))
; distinct fvar strict operands, refusing any non-value non-fvar strict operand
(= (control:guarded-vars $l $args $params LNil $vals) (Ok LNil))
(= (control:guarded-vars $l $args $params (LCons $i $is) $vals)
   (let* (($arg (control:nth $args $i)) ($sort (control:param-sort (control:nth $params $i))))
     (case $arg
       (((fvar $x)
         (case (control:guarded-vars $l $args $params $is $vals)
           (((Ok $rest)
             (if (control:gvar-known $x $rest) (Ok $rest) (Ok (LCons (GVar $x $sort $i) $rest))))
            ($bad $bad))))
        ((apply $h $subargs)
         (if (control:is-value-of-sort $h $sort $vals)
             (control:guarded-vars $l $args $params $is $vals)
             (control:refused "a strict operand whose pattern head is not a declared value" (Pt $l $h))))
        ($other (control:refused "a strict operand whose pattern head is not a declared value" (Pt $l $other)))))))
(= (control:gvar-known $x LNil) False)
(= (control:gvar-known $x (LCons (GVar $y $s $i) $gs)) (if (== $x $y) True (control:gvar-known $x $gs)))
; every rule of RULES with each guarded variable instantiated by each value of its sort
(= (control:instantiate $rules LNil $vals) (Ok $rules))
(= (control:instantiate $rules (LCons (GVar $x $sort $i) $gs) $vals)
   (control:instantiate (control:instantiate-var $rules $x $i (control:values-of-sort $sort $vals)) $gs $vals))
(= (control:instantiate-var LNil $x $i $values) LNil)
(= (control:instantiate-var (LCons $r $rs) $x $i $values)
   (control:append (control:instantiate-rule $r $x $i $values) (control:instantiate-var $rs $x $i $values)))
(= (control:instantiate-rule $r $x $i LNil) LNil)
(= (control:instantiate-rule $r $x $i (LCons (Value $vl $vc $vps) $vs))
   (case $r
     (((rewrite $l $ctx $ps $lhs $rhs $b)
       (let $used (control:all-rule-names $ctx $ps $lhs $rhs)
         (case (control:value-pattern-fresh (Value $vl $vc $vps) (format-args "{}At{}V" ($x $i)) $used)
           (((Filled $pat $vctx $used2)
             (LCons (rewrite (format-args "{}/{}" ($l $vl))
                             (control:append (control:remove-var $x $ctx) $vctx)
                             (control:subst-premises $x $pat $ps)
                             (control:subst-var $x $pat $lhs)
                             (control:subst-var $x $pat $rhs)
                             $b)
                    (control:instantiate-rule $r $x $i $vs))))))))))

; ---- one typed value judgment per argument sort used by a preceding-position guard ----
(= (control:include-sort $s $ss)
   (if (control:member $s $ss) $ss (LCons $s $ss)))
(= (control:guard-sorts LNil $ss) $ss)
(= (control:guard-sorts (LCons (Strict $c $params $pos) $more) $ss)
   (control:guard-sorts $more (control:earlier-sorts $params $pos $ss)))
(= (control:earlier-sorts $params LNil $ss) $ss)
(= (control:earlier-sorts $params (LCons $p LNil) $ss) $ss)
(= (control:earlier-sorts $params (LCons $p (LCons $q $qs)) $ss)
   (control:earlier-sorts $params (LCons $q $qs)
     (control:include-sort (control:param-sort (control:nth $params $p)) $ss)))

; Allocate against the guest and earlier allocations, even when sort names end in underscores.
(= (control:value-heads LNil $used) LNil)
(= (control:value-heads (LCons $s $ss) $used)
   (let $head (control:fresh-name (format-args "ValueOf_{}" ($s)) $used)
     (LCons (Head $s $head) (control:value-heads $ss (LCons $head $used)))))
(= (control:guard-grammar LNil $judgment) LNil)
(= (control:guard-grammar (LCons (Head $s $h) $more) $judgment)
   (LCons (grule $h $judgment (LCons (psimple "term" (tbase $s)) LNil) none bare)
          (control:guard-grammar $more $judgment)))
(= (control:guard-facts LNil $heads $holds $used) LNil)
(= (control:guard-facts (LCons (Value $c $s $params) $vs) $heads $holds $used)
   (case (control:find-value-head $s $heads)
     ((none (control:guard-facts $vs $heads $holds $used))
      ((some $head)
       (let* (($label (control:fresh-name (format-args "Value/{}" ($c)) $used))
              ((Filled $pat $ctx $_) (control:value-pattern-fresh (Value $c $s $params) "valueArg" LNil)))
         (LCons (rewrite $label $ctx LNil (apply $head (LCons $pat LNil)) (apply $holds LNil) none)
                (control:guard-facts $vs $heads $holds (LCons $label $used))))))))
(= (control:find-value-head $sort LNil) none)
(= (control:find-value-head $sort (LCons (Head $s $h) $more))
   (if (== $s $sort) (some $h) (control:find-value-head $sort $more)))

(= (control:finish-evaluation $name $sorts $grules $eqs $guarded $strs $vals)
   (let* (($needed (control:guard-sorts $strs LNil))
          ($judgment (control:fresh-name "ValueJudgment" $sorts))
          ($used (control:labels $grules)) ($holds (control:fresh-name "ValueHolds" $used))
          ($heads (control:value-heads $needed (LCons $holds $used)))
          ($cong (control:congruences $strs $heads $holds))
          ($main (control:append $guarded $cong))
          ($facts (control:guard-facts $vals $heads $holds (control:rule-names $main)))
          ($extra (if (== $needed LNil) LNil
                      (LCons (grule $holds $judgment LNil none bare) (control:guard-grammar $heads $judgment))))
          ($rules (control:append $main $facts)))
     (case (control:first-dup (control:rule-names $rules) LNil)
       (((some $label) (control:refused "a generated rule name collides with another rule" $label))
        (none (Generated (language $name (if (== $needed LNil) $sorts (LCons $judgment $sorts))
                           (control:append $grules $extra) $eqs $rules) (control evaluation)))))))

(= (control:congruences LNil $heads $holds) LNil)
(= (control:congruences (LCons (Strict $c $params $positions) $more) $heads $holds)
   (control:append (control:congruences-of $c $params $positions LNil $heads $holds)
                   (control:congruences $more $heads $holds)))
(= (control:congruences-of $c $params LNil $before $heads $holds) LNil)
(= (control:congruences-of $c $params (LCons $i $is) $before $heads $holds)
   (let* (((Args $left $right $ctx) (control:cong-args $params 0 $i))
          ($type (tbase (control:param-sort (control:nth $params $i))))
          ($vars (control:append $ctx (LCons ("evalFrom" $type) (LCons ("evalTo" $type) LNil))))
          ($premises (control:value-premises $params $before $heads $holds)))
     (LCons (rewrite (format-args "{}/eval{}" ($c $i)) $vars
              (control:append $premises (LCons (step (fvar "evalFrom") (fvar "evalTo")) LNil))
              (apply $c $left) (apply $c $right) none)
            (control:congruences-of $c $params $is (control:append $before (LCons $i LNil)) $heads $holds))))
(= (control:value-premises $params LNil $heads $holds) LNil)
(= (control:value-premises $params (LCons $p $ps) $heads $holds)
   (let* (($s (control:param-sort (control:nth $params $p)))
          ((some $h) (control:find-value-head $s $heads))
          ($x (fvar (format-args "evalArg{}" ($p)))))
     (LCons (step (apply $h (LCons $x LNil)) (apply $holds LNil))
            (control:value-premises $params $ps $heads $holds))))
(= (control:cong-args LNil $k $i) (Args LNil LNil LNil))
(= (control:cong-args (LCons $p $ps) $k $i)
   (let (Args $ls $rs $ctx) (control:cong-args $ps (+ $k 1) $i)
     (if (== $k $i)
         (Args (LCons (fvar "evalFrom") $ls) (LCons (fvar "evalTo") $rs) $ctx)
         (let* (($x (format-args "evalArg{}" ($k)))
                ((some (Arg $term $type)) (gslt:eval-argument $p $x)))
           (Args (LCons $term $ls) (LCons $term $rs) (LCons ($x $type) $ctx))))))
