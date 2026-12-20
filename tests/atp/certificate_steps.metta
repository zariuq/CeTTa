; Laws of the independent certificate checker
; (examples/atp/tptp_resolution/trace_check.metta) on the five kinds of step of
; a superposition prover: each recorded step that is right is accepted, and a
; forged one of each kind is rejected, for the reason that makes it wrong.
; Each law prints one (pass NAME) or (fail NAME); the gate counts passes.

!(import! &self ../../examples/atp/tptp_resolution/trace_check.metta)

(= (law $name $holds)
   (if $holds (println! (pass $name)) (println! (fail $name))))

(= (source) (fo-resolution:source-digest "s"))
(= (occurrence $i) (fo-resolution:occurrence (source) $i))
(= (input $i) (fo-proof:input-clause (occurrence $i)))
(= (derived $i) (fo-proof:derived-clause $i))
(= (symbol $t) (fo-resolution:symbol-name (fo-resolution:symbol-lower) $t))
(= (constant $t) (fo-resolution:term-function (symbol $t) (fo-resolution:terms-nil)))
(= (app $f $x) (fo-resolution:term-function (symbol $f) (fo-resolution:terms-cons $x (fo-resolution:terms-nil))))
(= (identity $scope $name) (fo-resolution:variable-id $scope (fo-resolution:variable-name $name)))
(= (variable $scope $name) (fo-resolution:term-variable (identity $scope $name)))
(= (atom $p $x) (fo-resolution:atom-predicate (symbol $p) (fo-resolution:terms-cons $x (fo-resolution:terms-nil))))
(= (equation $l $r) (fo-resolution:atom-equality $l $r))
(= (positive $a) (fo-resolution:literal-positive $a))
(= (negative $a) (fo-resolution:literal-negative $a))
(= (one $l) (fo-resolution:literals-cons $l (fo-resolution:literals-nil)))
(= (two $l $m) (fo-resolution:literals-cons $l (one $m)))
(= (none) (fo-resolution:literals-nil))
(= (keep) (fo-proof:substitution (fo-proof:bindings-nil)))
(= (bind $v $t) (fo-proof:substitution (fo-proof:bindings-cons (fo-proof:binding $v $t) (fo-proof:bindings-nil))))
(= (bind2 $v $t $w $u)
   (fo-proof:substitution
     (fo-proof:bindings-cons (fo-proof:binding $v $t)
       (fo-proof:bindings-cons (fo-proof:binding $w $u) (fo-proof:bindings-nil)))))
(= (parent $clause $index $substitution) (fo-proof:parent $clause $index $substitution))
(= (left) (fo-proof:left-to-right))
(= (right) (fo-proof:right-to-left))
(= (at $i) (fo-proof:position-cons $i (fo-proof:position-nil)))
(= (at2 $i $j) (fo-proof:position-cons $i (fo-proof:position-cons $j (fo-proof:position-nil))))

(= (x) (variable (occurrence 0) "X"))
(= (y) (variable (occurrence 0) "Y"))
(= (z) (variable (fo-proof:derived-scope 0) "Z"))
(= (a) (constant "a"))
(= (b) (constant "b"))
(= (c) (constant "c"))
(= (d) (constant "d"))
(= (e) (constant "e"))

; The inputs, by occurrence:
;   0: p(X) | p(Y)        1: f(a) != f(a)        2: f(a) = b
;   3: q(g(f(a)))         4: c = d | c = e       5: ~p(a)
;   6: p(a) | p(b)        7: f(a) != f(b)        8: c = d | b = e
(= (clause $i $literals) (fo-resolution:clause (occurrence $i) (fo-resolution:formula-name-integer "1") (fo-resolution:role "axiom") $literals))
(= (clauses)
     (fo-resolution:clauses-cons (clause 0 (two (positive (atom "p" (x))) (positive (atom "p" (y)))))
     (fo-resolution:clauses-cons (clause 1 (one (negative (equation (app "f" (a)) (app "f" (a))))))
     (fo-resolution:clauses-cons (clause 2 (one (positive (equation (app "f" (a)) (b)))))
     (fo-resolution:clauses-cons (clause 3 (one (positive (atom "q" (app "g" (app "f" (a)))))))
     (fo-resolution:clauses-cons (clause 4 (two (positive (equation (c) (d))) (positive (equation (c) (e)))))
     (fo-resolution:clauses-cons (clause 5 (one (negative (atom "p" (a)))))
     (fo-resolution:clauses-cons (clause 6 (two (positive (atom "p" (a))) (positive (atom "p" (b)))))
     (fo-resolution:clauses-cons (clause 7 (one (negative (equation (app "f" (a)) (app "f" (b))))))
     (fo-resolution:clauses-cons (clause 8 (two (positive (equation (c) (d))) (positive (equation (b) (e)))))
     (fo-resolution:clauses-cons (clause 9 (one (positive (equation (app "f" (variable (occurrence 9) "U")) (b)))))
     (fo-resolution:clauses-cons (clause 10 (two (positive (equation (variable (occurrence 10) "U") (d)))
                                                (positive (equation (c) (e)))))
       (fo-resolution:clauses-nil)))))))))))))
(= (inputs) (tptp-resolution-example:check:inputs (clauses) ()))

(= (run $steps) (tptp-resolution-example:check:steps (inputs) $steps 0))
(= (accepted $steps)
   (case (run $steps) (((FOCheck.StepsVerified $environment) True) ($other False))))
(= (rejected $steps $reason)
   (case (run $steps) (((FOCheck.Rejected $why) (== $why $reason)) ($other False))))
(= (single $step) (fo-proof:steps-cons $step (fo-proof:steps-nil)))
(= (then $first $second) (fo-proof:steps-cons $first (single $second)))

; ------------------------------------------------------------ factoring --
; p(X) | p(Y) with X and Y both the derived clause's own Z gives p(Z).
(= (factor-0) (fo-proof:factoring (derived 0)
                (parent (input 0) 0
                  (bind2 (identity (occurrence 0) "X") (z) (identity (occurrence 0) "Y") (z)))
                1 (one (positive (atom "p" (z))))))
!(law factoring-accepted (accepted (single (factor-0))))
!(law factoring-literals-differ
   (rejected (single (fo-proof:factoring (derived 0) (parent (input 6) 0 (keep)) 1
                       (one (positive (atom "p" (a))))))
             FactoredLiteralsDiffer))
!(law factoring-needs-two
   (rejected (single (fo-proof:factoring (derived 0) (parent (input 6) 0 (keep)) 0
                       (one (positive (atom "p" (a))))))
             FactoringNeedsTwoLiterals))
!(law factoring-conclusion-forged
   (rejected (single (fo-proof:factoring (derived 0)
                       (parent (input 0) 0
                         (bind2 (identity (occurrence 0) "X") (z) (identity (occurrence 0) "Y") (z)))
                       1 (one (positive (atom "p" (a))))))
             ConclusionDoesNotMatch))

!(law factoring-instance-missing
   (rejected (single (fo-proof:factoring (derived 0) (parent (input 0) 0 (keep))
                       1 (one (positive (atom "p" (z))))))
             FactoredLiteralsDiffer))

; ------------------------------------------------- equality resolution --
!(law equality-resolution-accepted
   (accepted (single (fo-proof:equality-resolution (derived 0) (parent (input 1) 0 (keep)) (none)))))
!(law equality-resolution-sides-differ
   (rejected (single (fo-proof:equality-resolution (derived 0) (parent (input 7) 0 (keep)) (none)))
             EquationSidesDiffer))
!(law equality-resolution-not-negative
   (rejected (single (fo-proof:equality-resolution (derived 0) (parent (input 2) 0 (keep)) (none)))
             NotANegativeEquation))

; ------------------------------------------------------- superposition --
; f(a) = b rewrites the f(a) inside q(g(f(a))): q(g(b)).
(= (rewrite $orientation $position $literals)
   (fo-proof:superposition (derived 0) (parent (input 2) 0 (keep)) $orientation
     (parent (input 3) 0 (keep)) $position $literals))
!(law superposition-accepted
   (accepted (single (rewrite (left) (at2 0 0) (one (positive (atom "q" (app "g" (b)))))))))
!(law superposition-orientation-forged
   (rejected (single (rewrite (right) (at2 0 0) (one (positive (atom "q" (app "g" (b)))))))
             RewrittenSubtermDiffers))
!(law superposition-position-forged
   (rejected (single (rewrite (left) (at 0) (one (positive (atom "q" (b))))))
             RewrittenSubtermDiffers))
!(law superposition-position-outside
   (rejected (single (rewrite (left) (at2 1 0) (one (positive (atom "q" (b))))))
             PositionOutOfRange))
!(law superposition-conclusion-forged
   (rejected (single (rewrite (left) (at2 0 0) (one (positive (atom "q" (app "g" (a)))))))
             ConclusionDoesNotMatch))
!(law superposition-from-not-an-equation
   (rejected (single (fo-proof:superposition (derived 0) (parent (input 5) 0 (keep)) (left)
                       (parent (input 3) 0 (keep)) (at2 0 0) (none)))
             NotAPositiveEquation))

; A deeper position selects a rather than f(a). The other pair changes
; only the substitution on the equation f(U) = b.
!(law superposition-position-deeper
   (rejected (single (rewrite (left) (fo-proof:position-cons 0 (at2 0 0))
                              (one (positive (atom "q" (app "g" (b)))))))
             RewrittenSubtermDiffers))
(= (rewrite-instance $sub)
   (fo-proof:superposition (derived 0) (parent (input 9) 0 $sub) (left)
     (parent (input 3) 0 (keep)) (at2 0 0) (one (positive (atom "q" (app "g" (b)))))))
!(law superposition-instance
   (accepted (single (rewrite-instance (bind (identity (occurrence 9) "U") (a))))))
!(law superposition-instance-missing
   (rejected (single (rewrite-instance (keep))) RewrittenSubtermDiffers))

; -------------------------------------------------- equality factoring --
; c = d | c = e gives d != e | c = e.
!(law equality-factoring-accepted
   (accepted (single (fo-proof:equality-factoring (derived 0) (parent (input 4) 0 (keep))
                       (left) 1 (left)
                       (two (negative (equation (d) (e))) (positive (equation (c) (e))))))))
!(law equality-factoring-turned-second
   (rejected (single (fo-proof:equality-factoring (derived 0) (parent (input 4) 0 (keep))
                       (left) 1 (right)
                       (two (negative (equation (d) (e))) (positive (equation (c) (e))))))
             EquationLeftSidesDiffer))
(= (factor-equations $sub)
   (fo-proof:equality-factoring (derived 0) (parent (input 10) 0 $sub) (left) 1 (left)
     (two (negative (equation (d) (e))) (positive (equation (c) (e))))))
!(law equality-factoring-instance
   (accepted (single (factor-equations (bind (identity (occurrence 10) "U") (c))))))
!(law equality-factoring-instance-missing
   (rejected (single (factor-equations (keep))) EquationLeftSidesDiffer))
!(law equality-factoring-sides-differ
   (rejected (single (fo-proof:equality-factoring (derived 0) (parent (input 8) 0 (keep))
                       (left) 1 (left)
                       (two (negative (equation (d) (e))) (positive (equation (c) (e))))))
             EquationLeftSidesDiffer))
!(law equality-factoring-other-out-of-range
   (rejected (single (fo-proof:equality-factoring (derived 0) (parent (input 4) 0 (keep))
                       (left) 5 (left)
                       (two (negative (equation (d) (e))) (positive (equation (c) (e))))))
             SelectedPositionOutOfRange))
!(law equality-factoring-conclusion-forged
   (rejected (single (fo-proof:equality-factoring (derived 0) (parent (input 4) 0 (keep))
                       (left) 1 (left)
                       (two (positive (equation (d) (e))) (positive (equation (c) (e))))))
             ConclusionDoesNotMatch))

; ---------------------------------------------- steps meet each other --
; A derived clause, with its own variable, is a parent of the next step:
; p(Z) resolves with ~p(a) to the empty clause.
(= (instantiated) (parent (derived 0) 0 (bind (identity (fo-proof:derived-scope 0) "Z") (a))))
(= (opposite) (parent (input 5) 0 (keep)))
(= (resolve $l $r $c) (fo-proof:step (derived 1) $l $r $c))
(= (check $digest $steps $last)
   (tptp-resolution-example:check:certificate
      (fo-resolution:problem (source) (clauses)) (fo-proof:certificate $digest $steps $last)))
(= (proof $l $r) (then (factor-0) (resolve $l $r (none))))
(= (valid-proof $steps) (== (check (source) $steps (derived 1)) (FOCheck.Verified)))
!(law derived-parent-accepted (valid-proof (proof (instantiated) (opposite))))
!(law resolution-parents-reversed (valid-proof (proof (opposite) (instantiated))))
!(law resolution-conclusion-forged
   (rejected (then (factor-0) (resolve (instantiated) (opposite) (one (positive (atom "p" (a))))))
             ResolventDoesNotMatch))
!(law resolution-instance-missing
   (rejected (proof (parent (derived 0) 0 (keep)) (opposite)) SelectedLiteralsNotComplementary))
!(law resolution-bad-position
   (rejected (proof (instantiated) (parent (input 5) 1 (keep))) SelectedPositionOutOfRange))
!(law missing-parent
   (rejected (proof (parent (derived 9) 0 (keep)) (opposite)) ParentClauseNotDerived))
!(law conclusion-not-empty
   (== (check (source) (proof (instantiated) (opposite)) (derived 0))
       (FOCheck.Rejected ConcludingClauseNotEmpty)))
!(law conclusion-not-derived
   (== (check (source) (proof (instantiated) (opposite)) (derived 9))
       (FOCheck.Rejected ConcludingClauseNotDerived)))
!(law different-problem
   (== (check (fo-resolution:source-digest "other") (proof (instantiated) (opposite)) (derived 1))
       (FOCheck.Rejected SourceDigestMismatch)))
; A derived clause's variables are its own or an input's: step 0 may not
; name the scope of clause 7, and may keep an input's variable.
(= (w7) (variable (fo-proof:derived-scope 7) "W"))
!(law foreign-derived-scope
   (rejected (single (fo-proof:factoring (derived 0)
                       (parent (input 0) 0
                         (bind2 (identity (occurrence 0) "X") (w7) (identity (occurrence 0) "Y") (w7)))
                       1 (one (positive (atom "p" (w7))))))
             ForeignDerivedScope))
!(law input-scope-carried
   (accepted (single (fo-proof:factoring (derived 0)
                       (parent (input 0) 0 (bind (identity (occurrence 0) "Y") (x)))
                       1 (one (positive (atom "p" (x))))))))
!(law step-out-of-order
   (rejected (single (fo-proof:equality-resolution (derived 1) (parent (input 1) 0 (keep)) (none)))
             StepIdentifierOutOfOrder))
!(law unknown-step-kind
   (rejected (single (fo-proof:paramodulation (derived 0) (parent (input 1) 0 (keep)) (none)))
             UnknownStepKind))
