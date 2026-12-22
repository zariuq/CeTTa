; Example: independent replay checker for a private resolution trace.
;
; This checker is independent of the producer in `search.metta`
; is an untrusted producer.  Nothing here calls the searcher, and nothing here
; calls `atp:fo-unify`: the checker never unifies.  It applies the recorded
; substitutions as one simultaneous replacement, recomputes each resolvent from
; the two parent clauses, and compares the recomputation with the recorded
; clause.  A step is accepted only when the recomputed resolvent is reached.
;
; Substitution well-formedness is deliberately stricter than soundness needs.
; Applying any substitution to a universally quantified parent clause yields a
; logical consequence, so a repeated or cyclic binding would not by itself make
; a step unsound; the checker rejects such certificates because a duplicate key
; has no single meaning and a cyclic binding is not a resolved unifier.  A
; well-formed substitution has distinct keys and no key occurring in any of its
; own replacement terms, which rejects direct cycles (`X` bound to `f(X)`) and
; indirect ones (`X` to `f(Y)` with `Y` also bound) alike.
;
; Besides binary resolution the checker accepts the four other kinds of step
; of a superposition prover, each recomputed the same way from the recorded
; parents, substitutions, positions and orientations: factoring, equality
; resolution, superposition and equality factoring (the trace language's
; documentation states what each concludes).  The checker never searches:
; every choice a step makes is recorded in it, and the step is accepted only
; when the recomputed clause is the recorded one.
;
; Input clauses are standardized apart by their occurrences: an input's
; variables are scoped by its occurrence.  The provenance check in
; `provenance_check.metta` validates that, rejecting two inputs that share an
; occurrence and an input whose variables are not those of its own source
; record.  A step needs no renaming: each parent is instantiated by its own
; recorded substitution, which is sound whether or not the two parents share a
; variable, so this checker applies the two substitutions separately and never
; merges them.

; ------------------------------------------------------- substitution form --

(= (tptp-resolution-example:check:lookup-binding (fo-proof:bindings-nil) $variable)
   (FOCheck.Unbound))

(= (tptp-resolution-example:check:lookup-binding
      (fo-proof:bindings-cons
        (fo-proof:binding $candidate $term) $rest)
      $variable)
   (if (== $candidate $variable)
       (FOCheck.Bound $term)
       (tptp-resolution-example:check:lookup-binding $rest $variable)))

; One simultaneous replacement: a replacement term is never substituted into
; again, so the checker does not depend on any unifier's walk order.

(= (tptp-resolution-example:check:apply-term $bindings $term)
   (case $term
     (((fo-resolution:term-variable $variable)
        (case (tptp-resolution-example:check:lookup-binding $bindings $variable)
          (((FOCheck.Bound $replacement) $replacement)
           ((FOCheck.Unbound) $term))))
      ((fo-resolution:term-function $function $arguments)
        (fo-resolution:term-function $function
          (tptp-resolution-example:check:apply-terms $bindings $arguments)))
      ($_ $term))))

(= (tptp-resolution-example:check:apply-terms $bindings (fo-resolution:terms-nil))
   (fo-resolution:terms-nil))

(= (tptp-resolution-example:check:apply-terms $bindings
      (fo-resolution:terms-cons $first $rest))
   (fo-resolution:terms-cons
     (tptp-resolution-example:check:apply-term $bindings $first)
     (tptp-resolution-example:check:apply-terms $bindings $rest)))

(= (tptp-resolution-example:check:apply-atom $bindings $atom)
   (case $atom
     (((fo-resolution:atom-predicate $predicate $arguments)
        (fo-resolution:atom-predicate $predicate
          (tptp-resolution-example:check:apply-terms $bindings $arguments)))
      ((fo-resolution:atom-equality $left $right)
        (fo-resolution:atom-equality
          (tptp-resolution-example:check:apply-term $bindings $left)
          (tptp-resolution-example:check:apply-term $bindings $right))))))

(= (tptp-resolution-example:check:apply-literal $bindings $literal)
   (case $literal
     (((fo-resolution:literal-positive $atom)
        (fo-resolution:literal-positive
          (tptp-resolution-example:check:apply-atom $bindings $atom)))
      ((fo-resolution:literal-negative $atom)
        (fo-resolution:literal-negative
          (tptp-resolution-example:check:apply-atom $bindings $atom))))))

(= (tptp-resolution-example:check:apply-literals $bindings (fo-resolution:literals-nil))
   (fo-resolution:literals-nil))

(= (tptp-resolution-example:check:apply-literals $bindings
      (fo-resolution:literals-cons $first $rest))
   (fo-resolution:literals-cons
     (tptp-resolution-example:check:apply-literal $bindings $first)
     (tptp-resolution-example:check:apply-literals $bindings $rest)))

; ------------------------------------------- substitution well-formedness ---

(= (tptp-resolution-example:check:member $item ()) False)

(= (tptp-resolution-example:check:member $item $items)
   (let ($first $rest) (decons-atom $items)
     (if (== $first $item)
         True
         (tptp-resolution-example:check:member $item $rest))))

(= (tptp-resolution-example:check:keys (fo-proof:bindings-nil) $acc) $acc)

(= (tptp-resolution-example:check:keys
      (fo-proof:bindings-cons
        (fo-proof:binding $variable $term) $rest)
      $acc)
   (let $extended (cons-atom $variable $acc)
     (tptp-resolution-example:check:keys $rest $extended)))

(= (tptp-resolution-example:check:keys-distinct (fo-proof:bindings-nil) $seen) True)

(= (tptp-resolution-example:check:keys-distinct
      (fo-proof:bindings-cons
        (fo-proof:binding $variable $term) $rest)
      $seen)
   (if (tptp-resolution-example:check:member $variable $seen)
       False
       (let $extended (cons-atom $variable $seen)
         (tptp-resolution-example:check:keys-distinct $rest $extended))))

(= (tptp-resolution-example:check:term-mentions $term $keys)
   (case $term
     (((fo-resolution:term-variable $variable)
        (tptp-resolution-example:check:member $variable $keys))
      ((fo-resolution:term-function $function $arguments)
        (tptp-resolution-example:check:terms-mention $arguments $keys))
      ($_ False))))

(= (tptp-resolution-example:check:terms-mention (fo-resolution:terms-nil) $keys) False)

(= (tptp-resolution-example:check:terms-mention
      (fo-resolution:terms-cons $first $rest) $keys)
   (if (tptp-resolution-example:check:term-mentions $first $keys)
       True
       (tptp-resolution-example:check:terms-mention $rest $keys)))

(= (tptp-resolution-example:check:ranges-avoid-keys (fo-proof:bindings-nil) $keys) True)

(= (tptp-resolution-example:check:ranges-avoid-keys
      (fo-proof:bindings-cons
        (fo-proof:binding $variable $term) $rest)
      $keys)
   (if (tptp-resolution-example:check:term-mentions $term $keys)
       False
       (tptp-resolution-example:check:ranges-avoid-keys $rest $keys)))

(= (tptp-resolution-example:check:substitution-wellformed
      (fo-proof:substitution $bindings))
   (if (tptp-resolution-example:check:keys-distinct $bindings ())
       (let $keys (tptp-resolution-example:check:keys $bindings ())
         (tptp-resolution-example:check:ranges-avoid-keys $bindings $keys))
       False))

; ------------------------------------------------------------ literal lists -

(= (tptp-resolution-example:check:literal-at (fo-resolution:literals-nil) $index)
   (FOCheck.NoLiteral))

(= (tptp-resolution-example:check:literal-at
      (fo-resolution:literals-cons $first $rest) $index)
   (if (== $index 0)
       (FOCheck.Literal $first)
       (tptp-resolution-example:check:literal-at $rest (- $index 1))))

(= (tptp-resolution-example:check:literals-drop-at (fo-resolution:literals-nil) $index)
   (fo-resolution:literals-nil))

(= (tptp-resolution-example:check:literals-drop-at
      (fo-resolution:literals-cons $first $rest) $index)
   (if (== $index 0)
       $rest
       (fo-resolution:literals-cons $first
         (tptp-resolution-example:check:literals-drop-at $rest (- $index 1)))))

(= (tptp-resolution-example:check:literals-append (fo-resolution:literals-nil) $right)
   $right)

(= (tptp-resolution-example:check:literals-append
      (fo-resolution:literals-cons $first $rest) $right)
   (fo-resolution:literals-cons $first
     (tptp-resolution-example:check:literals-append $rest $right)))

; ------------------------------------------------------------- environment --

(= (tptp-resolution-example:check:lookup () $identifier) (FOCheck.Missing))

(= (tptp-resolution-example:check:lookup $entries $identifier)
   (let ((FOCheck.Entry $candidate $literals) $rest)
        (decons-atom $entries)
     (if (== $candidate $identifier)
         (FOCheck.Found $literals)
         (tptp-resolution-example:check:lookup $rest $identifier))))

(= (tptp-resolution-example:check:inputs (fo-resolution:clauses-nil) $acc) $acc)

(= (tptp-resolution-example:check:inputs
      (fo-resolution:clauses-cons
        (fo-resolution:clause $occurrence $name $role $literals)
        $rest)
      $acc)
   (let $extended
        (cons-atom
          (FOCheck.Entry
            (fo-proof:input-clause $occurrence) $literals)
          $acc)
     (tptp-resolution-example:check:inputs $rest $extended)))

; ------------------------------------------------------------------- steps --
;
; Every parent is looked up in an environment holding exactly the problem's
; input clauses and the clauses concluded by earlier steps, so a step can never
; cite a clause that has not itself been checked.

(= (tptp-resolution-example:check:complementary $left-literal $right-literal)
   (case ($left-literal $right-literal)
     ((((fo-resolution:literal-positive $left-atom)
        (fo-resolution:literal-negative $right-atom))
        (== $left-atom $right-atom))
      (((fo-resolution:literal-negative $left-atom)
        (fo-resolution:literal-positive $right-atom))
        (== $left-atom $right-atom))
      ($_ False))))

(= (tptp-resolution-example:check:step-with-parents
      $environment $expected-identifier $recorded-identifier
      $left-literals $left-index $left-substitution
      $right-literals $right-index $right-substitution
      $recorded)
   (if (== $recorded-identifier $expected-identifier)
       (if (tptp-resolution-example:check:substitution-wellformed $left-substitution)
           (if (tptp-resolution-example:check:substitution-wellformed $right-substitution)
               (let (fo-proof:substitution $left-bindings)
                    $left-substitution
                 (let (fo-proof:substitution $right-bindings)
                      $right-substitution
                   (let $left-instance
                        (tptp-resolution-example:check:apply-literals
                          $left-bindings $left-literals)
                     (let $right-instance
                          (tptp-resolution-example:check:apply-literals
                            $right-bindings $right-literals)
                       (case ((tptp-resolution-example:check:literal-at
                                $left-instance $left-index)
                              (tptp-resolution-example:check:literal-at
                                $right-instance $right-index))
                         ((((FOCheck.Literal $left-literal)
                            (FOCheck.Literal $right-literal))
                            (if (tptp-resolution-example:check:complementary
                                  $left-literal $right-literal)
                                (let $recomputed
                                     (tptp-resolution-example:check:literals-append
                                       (tptp-resolution-example:check:literals-drop-at
                                         $left-instance $left-index)
                                       (tptp-resolution-example:check:literals-drop-at
                                         $right-instance $right-index))
                                  (if (== $recomputed $recorded)
                                      (if (tptp-resolution-example:check:scopes-own
                                            $recorded $expected-identifier)
                                          (FOCheck.StepVerified $recomputed)
                                          (FOCheck.Rejected ForeignDerivedScope))
                                      (FOCheck.Rejected
                                        ResolventDoesNotMatch)))
                                (FOCheck.Rejected
                                  SelectedLiteralsNotComplementary)))
                          ($_ (FOCheck.Rejected
                                SelectedPositionOutOfRange))))))))
               (FOCheck.Rejected RightSubstitutionMalformed))
           (FOCheck.Rejected LeftSubstitutionMalformed))
       (FOCheck.Rejected StepIdentifierOutOfOrder)))

(= (tptp-resolution-example:check:step $environment $expected-identifier $step)
   (case $step
     (((fo-proof:step $identifier $left $right $recorded)
        (tptp-resolution-example:check:resolution-step $environment $expected-identifier $step))
      ((fo-proof:factoring $identifier $parent $merged $recorded)
        (tptp-resolution-example:check:unary-step $environment $expected-identifier $identifier
          $parent (Factoring $merged) $recorded))
      ((fo-proof:equality-resolution $identifier $parent $recorded)
        (tptp-resolution-example:check:unary-step $environment $expected-identifier $identifier
          $parent (EqualityResolution) $recorded))
      ((fo-proof:equality-factoring $identifier $parent $orientation $other $other-orientation $recorded)
        (tptp-resolution-example:check:unary-step $environment $expected-identifier $identifier
          $parent (EqualityFactoring $orientation $other $other-orientation) $recorded))
      ((fo-proof:superposition $identifier $from $orientation $into $position $recorded)
        (tptp-resolution-example:check:superposition-step $environment $expected-identifier
          $identifier $from $orientation $into $position $recorded))
      ($other (FOCheck.Rejected UnknownStepKind)))))

(= (tptp-resolution-example:check:resolution-step
      $environment $expected-identifier
      (fo-proof:step $identifier
        (fo-proof:parent $left-id $left-index $left-substitution)
        (fo-proof:parent $right-id $right-index $right-substitution)
        $recorded))
   (case ((tptp-resolution-example:check:lookup $environment $left-id)
          (tptp-resolution-example:check:lookup $environment $right-id))
     ((((FOCheck.Found $left-literals) (FOCheck.Found $right-literals))
        (tptp-resolution-example:check:step-with-parents
          $environment $expected-identifier $identifier
          $left-literals $left-index $left-substitution
          $right-literals $right-index $right-substitution
          $recorded))
      ($_ (FOCheck.Rejected ParentClauseNotDerived)))))

;; ------------------------------------------------- the other kinds --

; One parent instantiated by its own substitution: (FOCheck.Instance LITERALS)
; or the rejection.
(= (tptp-resolution-example:check:instance $environment
      (fo-proof:parent $clause $index $substitution))
   (case (tptp-resolution-example:check:lookup $environment $clause)
     (((FOCheck.Found $literals)
        (if (tptp-resolution-example:check:substitution-wellformed $substitution)
            (let (fo-proof:substitution $bindings) $substitution
              (FOCheck.Instance
                (tptp-resolution-example:check:apply-literals $bindings $literals)))
            (FOCheck.Rejected SubstitutionMalformed)))
      ($_ (FOCheck.Rejected ParentClauseNotDerived)))))

(= (tptp-resolution-example:check:conclude $expected-identifier $identifier $recomputed $recorded)
   (if (== $identifier $expected-identifier)
       (if (== $recomputed $recorded)
           (if (tptp-resolution-example:check:scopes-own $recorded $identifier)
               (FOCheck.StepVerified $recomputed)
               (FOCheck.Rejected ForeignDerivedScope))
           (FOCheck.Rejected ConclusionDoesNotMatch))
       (FOCheck.Rejected StepIdentifierOutOfOrder)))

; ----------------------------------------------------- derived scopes --
; A derived clause's variable is scoped by an input occurrence, as one an
; input carries, or by the derived scope of the step that concludes it:
; (fo-proof:derived-scope N) belongs to step N alone.  So a later step that
; keeps such a variable renames it through its parent's substitution.
(= (tptp-resolution-example:check:scopes-own $literals (fo-proof:derived-clause $index))
   (tptp-resolution-example:check:literals-scoped $literals $index))
(= (tptp-resolution-example:check:literals-scoped (fo-resolution:literals-nil) $index) True)
(= (tptp-resolution-example:check:literals-scoped (fo-resolution:literals-cons $first $rest) $index)
   (if (tptp-resolution-example:check:terms-scoped
         (tptp-resolution-example:check:atom-arguments
           (tptp-resolution-example:check:literal-atom $first)) $index)
       (tptp-resolution-example:check:literals-scoped $rest $index)
       False))
(= (tptp-resolution-example:check:terms-scoped (fo-resolution:terms-nil) $index) True)
(= (tptp-resolution-example:check:terms-scoped (fo-resolution:terms-cons $first $rest) $index)
   (if (tptp-resolution-example:check:term-scoped $first $index)
       (tptp-resolution-example:check:terms-scoped $rest $index)
       False))
(= (tptp-resolution-example:check:term-scoped $term $index)
   (case $term
     (((fo-resolution:term-variable (fo-resolution:variable-id (fo-proof:derived-scope $owner) $name))
        (== $owner $index))
      ((fo-resolution:term-function $function $arguments)
        (tptp-resolution-example:check:terms-scoped $arguments $index))
      ($_ True))))

; The literals without positions I and J (distinct), in order.
(= (tptp-resolution-example:check:literals-drop-two $literals $i $j)
   (if (< $i $j)
       (tptp-resolution-example:check:literals-drop-at
         (tptp-resolution-example:check:literals-drop-at $literals $j) $i)
       (tptp-resolution-example:check:literals-drop-at
         (tptp-resolution-example:check:literals-drop-at $literals $i) $j)))

; A positive equation read in an orientation: (FOCheck.Sides LEFT RIGHT).
(= (tptp-resolution-example:check:oriented
      (fo-resolution:literal-positive (fo-resolution:atom-equality $a $b)) $orientation)
   (case $orientation
     (((fo-proof:left-to-right) (FOCheck.Sides $a $b))
      ((fo-proof:right-to-left) (FOCheck.Sides $b $a))
      ($_ (FOCheck.NotAnEquation)))))
(= (tptp-resolution-example:check:oriented (fo-resolution:literal-positive (fo-resolution:atom-predicate $p $a)) $orientation)
   (FOCheck.NotAnEquation))
(= (tptp-resolution-example:check:oriented (fo-resolution:literal-negative $atom) $orientation)
   (FOCheck.NotAnEquation))

(= (tptp-resolution-example:check:unary-step $environment $expected-identifier $identifier
      (fo-proof:parent $clause $index $substitution) $kind $recorded)
   (case (tptp-resolution-example:check:instance $environment
           (fo-proof:parent $clause $index $substitution))
     (((FOCheck.Instance $instance)
        (case (tptp-resolution-example:check:literal-at $instance $index)
          (((FOCheck.Literal $literal)
             (case (tptp-resolution-example:check:unary-conclusion $instance $index $literal $kind)
               (((FOCheck.Recomputed $recomputed)
                  (tptp-resolution-example:check:conclude
                    $expected-identifier $identifier $recomputed $recorded))
                ((FOCheck.Rejected $reason) (FOCheck.Rejected $reason)))))
           ($_ (FOCheck.Rejected SelectedPositionOutOfRange)))))
      ((FOCheck.Rejected $reason) (FOCheck.Rejected $reason)))))

; Factoring: the selected literal and the merged one are the same literal.
(= (tptp-resolution-example:check:unary-conclusion $instance $index $literal (Factoring $merged))
   (if (== $merged $index) (FOCheck.Rejected FactoringNeedsTwoLiterals)
       (case (tptp-resolution-example:check:literal-at $instance $merged)
         (((FOCheck.Literal $other)
            (if (== $other $literal)
                (FOCheck.Recomputed
                  (fo-resolution:literals-cons $literal
                    (tptp-resolution-example:check:literals-drop-two $instance $index $merged)))
                (FOCheck.Rejected FactoredLiteralsDiffer)))
          ($_ (FOCheck.Rejected SelectedPositionOutOfRange))))))
; Equality resolution: a negative equation whose sides are the same term.
(= (tptp-resolution-example:check:unary-conclusion $instance $index $literal (EqualityResolution))
   (case $literal
     (((fo-resolution:literal-negative (fo-resolution:atom-equality $left $right))
        (if (== $left $right)
            (FOCheck.Recomputed
              (tptp-resolution-example:check:literals-drop-at $instance $index))
            (FOCheck.Rejected EquationSidesDiffer)))
      ($_ (FOCheck.Rejected NotANegativeEquation)))))
; Equality factoring: s = t and s = u give t != u and s = u.
(= (tptp-resolution-example:check:unary-conclusion $instance $index $literal
      (EqualityFactoring $orientation $other $other-orientation))
   (if (== $other $index) (FOCheck.Rejected FactoringNeedsTwoLiterals)
       (case (tptp-resolution-example:check:literal-at $instance $other)
         (((FOCheck.Literal $second)
            (case ((tptp-resolution-example:check:oriented $literal $orientation)
                   (tptp-resolution-example:check:oriented $second $other-orientation))
              ((((FOCheck.Sides $s $t) (FOCheck.Sides $s2 $u))
                 (if (== $s $s2)
                     (FOCheck.Recomputed
                       (fo-resolution:literals-cons
                         (fo-resolution:literal-negative (fo-resolution:atom-equality $t $u))
                         (fo-resolution:literals-cons
                           (fo-resolution:literal-positive (fo-resolution:atom-equality $s $u))
                           (tptp-resolution-example:check:literals-drop-two $instance $index $other))))
                     (FOCheck.Rejected EquationLeftSidesDiffer)))
               ($_ (FOCheck.Rejected NotAPositiveEquation)))))
          ($_ (FOCheck.Rejected SelectedPositionOutOfRange))))))

; ------------------------------------------------------------ positions --
; A position is a list of zero-based argument indices from a literal's atom:
; the first selects an argument of a predicate or a side of an equation,
; each next one an argument of the function application reached.
(= (tptp-resolution-example:check:nth-term (fo-resolution:terms-nil) $index) (FOCheck.NoTerm))
(= (tptp-resolution-example:check:nth-term (fo-resolution:terms-cons $first $rest) $index)
   (if (== $index 0) (FOCheck.Term $first)
       (tptp-resolution-example:check:nth-term $rest (- $index 1))))

(= (tptp-resolution-example:check:atom-arguments (fo-resolution:atom-predicate $predicate $arguments))
   $arguments)
(= (tptp-resolution-example:check:atom-arguments (fo-resolution:atom-equality $left $right))
   (fo-resolution:terms-cons $left (fo-resolution:terms-cons $right (fo-resolution:terms-nil))))
(= (tptp-resolution-example:check:atom-with-arguments
      (fo-resolution:atom-predicate $predicate $old) $arguments)
   (fo-resolution:atom-predicate $predicate $arguments))
(= (tptp-resolution-example:check:atom-with-arguments
      (fo-resolution:atom-equality $old-left $old-right)
      (fo-resolution:terms-cons $left (fo-resolution:terms-cons $right (fo-resolution:terms-nil))))
   (fo-resolution:atom-equality $left $right))

(= (tptp-resolution-example:check:literal-atom (fo-resolution:literal-positive $atom)) $atom)
(= (tptp-resolution-example:check:literal-atom (fo-resolution:literal-negative $atom)) $atom)
(= (tptp-resolution-example:check:literal-with-atom (fo-resolution:literal-positive $old) $atom)
   (fo-resolution:literal-positive $atom))
(= (tptp-resolution-example:check:literal-with-atom (fo-resolution:literal-negative $old) $atom)
   (fo-resolution:literal-negative $atom))

; The subterm at a position below a term.
(= (tptp-resolution-example:check:term-at $term (fo-proof:position-nil)) (FOCheck.Term $term))
(= (tptp-resolution-example:check:term-at $term (fo-proof:position-cons $index $rest))
   (case $term
     (((fo-resolution:term-function $function $arguments)
        (case (tptp-resolution-example:check:nth-term $arguments $index)
          (((FOCheck.Term $argument) (tptp-resolution-example:check:term-at $argument $rest))
           ($_ (FOCheck.NoTerm)))))
      ($_ (FOCheck.NoTerm)))))

; TERMS with the INDEXth one's subterm at REST replaced by NEW.
(= (tptp-resolution-example:check:replace-in-terms (fo-resolution:terms-nil) $index $rest $new)
   (FOCheck.NoTerm))
(= (tptp-resolution-example:check:replace-in-terms
      (fo-resolution:terms-cons $first $more) $index $rest $new)
   (if (== $index 0)
       (case (tptp-resolution-example:check:replace-at $first $rest $new)
         (((FOCheck.Term $replaced) (FOCheck.Terms (fo-resolution:terms-cons $replaced $more)))
          ($_ (FOCheck.NoTerm))))
       (case (tptp-resolution-example:check:replace-in-terms $more (- $index 1) $rest $new)
         (((FOCheck.Terms $replaced) (FOCheck.Terms (fo-resolution:terms-cons $first $replaced)))
          ($_ (FOCheck.NoTerm))))))
(= (tptp-resolution-example:check:replace-at $term (fo-proof:position-nil) $new) (FOCheck.Term $new))
(= (tptp-resolution-example:check:replace-at $term (fo-proof:position-cons $index $rest) $new)
   (case $term
     (((fo-resolution:term-function $function $arguments)
        (case (tptp-resolution-example:check:replace-in-terms $arguments $index $rest $new)
          (((FOCheck.Terms $replaced) (FOCheck.Term (fo-resolution:term-function $function $replaced)))
           ($_ (FOCheck.NoTerm)))))
      ($_ (FOCheck.NoTerm)))))

; The same at a literal: a position names at least an argument of its atom.
(= (tptp-resolution-example:check:literal-term-at $literal (fo-proof:position-nil)) (FOCheck.NoTerm))
(= (tptp-resolution-example:check:literal-term-at $literal (fo-proof:position-cons $index $rest))
   (case (tptp-resolution-example:check:nth-term
           (tptp-resolution-example:check:atom-arguments
             (tptp-resolution-example:check:literal-atom $literal)) $index)
     (((FOCheck.Term $argument) (tptp-resolution-example:check:term-at $argument $rest))
      ($_ (FOCheck.NoTerm)))))
(= (tptp-resolution-example:check:literal-replace-at $literal (fo-proof:position-nil) $new) (FOCheck.NoTerm))
(= (tptp-resolution-example:check:literal-replace-at $literal (fo-proof:position-cons $index $rest) $new)
   (let $atom (tptp-resolution-example:check:literal-atom $literal)
     (case (tptp-resolution-example:check:replace-in-terms
             (tptp-resolution-example:check:atom-arguments $atom) $index $rest $new)
       (((FOCheck.Terms $arguments)
          (FOCheck.Literal
            (tptp-resolution-example:check:literal-with-atom $literal
              (tptp-resolution-example:check:atom-with-arguments $atom $arguments))))
        ($_ (FOCheck.NoTerm))))))

; Superposition: l = r of FROM rewrites l at the position of INTO's literal.
(= (tptp-resolution-example:check:superposition-step $environment $expected-identifier
      $identifier $from $orientation $into $position $recorded)
   (let (fo-proof:parent $from-clause $from-index $from-substitution) $from
     (let (fo-proof:parent $into-clause $into-index $into-substitution) $into
       (case ((tptp-resolution-example:check:instance $environment $from)
              (tptp-resolution-example:check:instance $environment $into))
         ((((FOCheck.Instance $from-instance) (FOCheck.Instance $into-instance))
            (case ((tptp-resolution-example:check:literal-at $from-instance $from-index)
                   (tptp-resolution-example:check:literal-at $into-instance $into-index))
              ((((FOCheck.Literal $equation) (FOCheck.Literal $target))
                 (case (tptp-resolution-example:check:oriented $equation $orientation)
                   (((FOCheck.Sides $left $right)
                      (case (tptp-resolution-example:check:literal-term-at $target $position)
                        (((FOCheck.Term $subterm)
                           (if (== $subterm $left)
                               (case (tptp-resolution-example:check:literal-replace-at $target $position $right)
                                 (((FOCheck.Literal $rewritten)
                                    (tptp-resolution-example:check:conclude
                                      $expected-identifier $identifier
                                      (fo-resolution:literals-cons $rewritten
                                        (tptp-resolution-example:check:literals-append
                                          (tptp-resolution-example:check:literals-drop-at $from-instance $from-index)
                                          (tptp-resolution-example:check:literals-drop-at $into-instance $into-index)))
                                      $recorded))
                                  ($_ (FOCheck.Rejected PositionOutOfRange))))
                               (FOCheck.Rejected RewrittenSubtermDiffers)))
                         ($_ (FOCheck.Rejected PositionOutOfRange)))))
                    ($_ (FOCheck.Rejected NotAPositiveEquation)))))
               ($_ (FOCheck.Rejected SelectedPositionOutOfRange)))))
          (((FOCheck.Rejected $reason) $_) (FOCheck.Rejected $reason))
          (($_ (FOCheck.Rejected $reason)) (FOCheck.Rejected $reason)))))))

(= (tptp-resolution-example:check:steps $environment (fo-proof:steps-nil) $index)
   (FOCheck.StepsVerified $environment))

(= (tptp-resolution-example:check:steps $environment
      (fo-proof:steps-cons $first $rest) $index)
   (case (tptp-resolution-example:check:step $environment
           (fo-proof:derived-clause $index) $first)
     (((FOCheck.StepVerified $literals)
        (let $extended
             (cons-atom
               (FOCheck.Entry
                 (fo-proof:derived-clause $index) $literals)
               $environment)
          (let $advanced (+ $index 1)
            (tptp-resolution-example:check:steps $extended $rest $advanced))))
      ((FOCheck.Rejected $reason) (FOCheck.Rejected $reason)))))

; -------------------------------------------------------------- entry point -

; Read the verdict in the same module as its constructor. PeTTa programs
; loaded as entry points can interpret dots in bare names as qualifiers.
(= (tptp-resolution-example:check:verified? $verdict)
   (== $verdict (FOCheck.Verified)))

(= (tptp-resolution-example:check:certificate $problem $certificate)
   (let (fo-resolution:problem $problem-source $clauses) $problem
     (let (fo-proof:certificate
             $certificate-source $steps $empty-identifier)
          $certificate
       (tptp-resolution-example:check:certificate-parts
         $problem-source $clauses
         $certificate-source $steps $empty-identifier))))

(= (tptp-resolution-example:check:certificate-parts
      $problem-source $clauses
      $certificate-source $steps $empty-identifier)
   (if (== $problem-source $certificate-source)
       (case (tptp-resolution-example:check:steps (tptp-resolution-example:check:inputs $clauses ()) $steps 0)
         (((FOCheck.StepsVerified $environment)
            (case (tptp-resolution-example:check:lookup $environment $empty-identifier)
              (((FOCheck.Found $literals)
                 (if (== $literals (fo-resolution:literals-nil))
                     (FOCheck.Verified)
                     (FOCheck.Rejected ConcludingClauseNotEmpty)))
               ((FOCheck.Missing)
                 (FOCheck.Rejected ConcludingClauseNotDerived)))))
          ((FOCheck.Rejected $reason) (FOCheck.Rejected $reason))))
       (FOCheck.Rejected SourceDigestMismatch)))
