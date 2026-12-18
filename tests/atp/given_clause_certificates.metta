; Laws of the certificates of the given-clause prover's refutations
; (examples/atp/given_clause_certificate.metta), checked by the independent
; trace checker (examples/atp/tptp_resolution/trace_check.metta).  Every
; refutation of the problem files below is a certificate the checker
; accepts, under the unrestricted calculus and under the ordered one with
; selection; a satisfiable twin gets none; and a certificate forged in one
; step of each kind, or as a whole, is rejected for the reason that makes it
; wrong.  The certificate's terms are written by two procedures, one
; equation per constructor and the inverse of the fold the language
; definition gives, and the two certificates are the same.  Each certificate
; prints as TPTP derivation records that read back to the same records.
; E and Vampire agree on the status of every problem file of
; tests/atp/certificates and tests/atp/problems used here, except
; one_number.p, which E finds unsatisfiable and Vampire does not read (it
; gives 1 the type $int, which p does not take); the statuses of the
; tests/atp/tptp_names files are in E_verdicts.txt there.
; Each law prints one (pass NAME) or (fail NAME); the gate counts passes.

!(import! &self ../../examples/atp/given_clause_certificate.metta)
!(import! &self ../../examples/atp/given_clause_certificate_derived.metta)
!(import! &self ../../examples/atp/tptp_resolution/trace_check.metta)
!(import! &self langdef)

(= (law $name $holds)
   (if $holds (println! (pass $name)) (println! (fail $name))))

(= (unrestricted) (lightest none none))
(= (ordered) (lightest kbo negative))
(= (fixture $name) (str:concat "tests/atp/problems/" (str:concat $name ".p")))
(= (small $name) (str:concat "tests/atp/certificates/" (str:concat $name ".p")))
(= (syllogism) "tests/langdef/tptp/resolution_clausification_v1/syllogism.p")

(= (certified $file $policy) (gcc:certify $file TPTP:NoLibraryRoot $policy 400))
(= (accepted $file $policy)
   (case (certified $file $policy)
     (((Certified $problem $certificate)
        (== (tptp-resolution-example:check:certificate $problem $certificate) (FOCheck.Verified)))
      ($other False))))
(= (no-certificate $file $fuel)
   (case (gcc:certify $file TPTP:NoLibraryRoot (unrestricted) $fuel)
     (((NoCertificate (NotRefuted $verdict)) True) ($other False))))
(= (has-kind $file $policy $kind)
   (case (certified $file $policy)
     (((Certified $problem (fo-proof:certificate $source $steps $last)) (has-step $steps $kind))
      ($other False))))
(= (has-step (fo-proof:steps-nil) $kind) False)
(= (has-step (fo-proof:steps-cons $step $rest) $kind)
   (if (== (car-atom $step) $kind) True (has-step $rest $kind)))

; ------------------------------------------------- accepted certificates --
!(law unrestricted-renaming (accepted (fixture "renaming_two_steps") (unrestricted)))
!(law unrestricted-factoring (accepted (fixture "factoring_two_clauses") (unrestricted)))
!(law unrestricted-merging (accepted (fixture "merging_ground_four") (unrestricted)))
!(law unrestricted-transitivity (accepted (fixture "equality_transitivity") (unrestricted)))
!(law unrestricted-unit-superposition (accepted (fixture "superposition_unit") (unrestricted)))
!(law unrestricted-commutativity (accepted (fixture "commutativity_rewrite") (unrestricted)))
!(law unrestricted-rewrite-from-a-variable (accepted (fixture "rewrite_from_variable") (unrestricted)))
!(law unrestricted-contradictory-axioms (accepted (small "contradictory_axioms") (unrestricted)))
!(law unrestricted-reflexivity (accepted (small "equality_reflexivity") (unrestricted)))
!(law unrestricted-resolution-with-a-variable (accepted (small "equality_resolution_variable") (unrestricted)))
!(law unrestricted-symmetry (accepted (small "equality_symmetry") (unrestricted)))
!(law unrestricted-congruence (accepted (small "equality_congruence") (unrestricted)))
!(law unrestricted-paramodulation (accepted (small "equality_paramodulation") (unrestricted)))
!(law unrestricted-into-a-longer-clause (accepted (small "superposition_into_nonunit") (unrestricted)))
!(law unrestricted-from-a-longer-clause (accepted (small "superposition_from_nonunit") (unrestricted)))
!(law unrestricted-factoring-copies (accepted (small "factoring_two_clauses_copy") (unrestricted)))
!(law unrestricted-renaming-copy (accepted (small "renaming_two_steps_copy") (unrestricted)))
!(law unrestricted-chain (accepted (small "chain_10") (unrestricted)))
!(law unrestricted-every-element-is-a (accepted (small "every_element_is_a") (unrestricted)))
!(law unrestricted-every-element-is-a-turned (accepted (small "every_element_is_a_turned") (unrestricted)))
!(law unrestricted-quoted-name (accepted (small "quoted_name") (unrestricted)))
!(law unrestricted-vanishing-variable (accepted (small "vanishing_variable") (unrestricted)))
!(law unrestricted-syllogism (accepted (syllogism) (unrestricted)))

!(law ordered-renaming (accepted (fixture "renaming_two_steps") (ordered)))
!(law ordered-factoring (accepted (fixture "factoring_two_clauses") (ordered)))
!(law ordered-merging (accepted (fixture "merging_ground_four") (ordered)))
!(law ordered-transitivity (accepted (fixture "equality_transitivity") (ordered)))
!(law ordered-unit-superposition (accepted (fixture "superposition_unit") (ordered)))
!(law ordered-commutativity (accepted (fixture "commutativity_rewrite") (ordered)))
!(law ordered-rewrite-from-a-variable (accepted (fixture "rewrite_from_variable") (ordered)))
!(law ordered-contradictory-axioms (accepted (small "contradictory_axioms") (ordered)))
!(law ordered-reflexivity (accepted (small "equality_reflexivity") (ordered)))
!(law ordered-resolution-with-a-variable (accepted (small "equality_resolution_variable") (ordered)))
!(law ordered-symmetry (accepted (small "equality_symmetry") (ordered)))
!(law ordered-congruence (accepted (small "equality_congruence") (ordered)))
!(law ordered-paramodulation (accepted (small "equality_paramodulation") (ordered)))
!(law ordered-into-a-longer-clause (accepted (small "superposition_into_nonunit") (ordered)))
!(law ordered-from-a-longer-clause (accepted (small "superposition_from_nonunit") (ordered)))
!(law ordered-factoring-copies (accepted (small "factoring_two_clauses_copy") (ordered)))
!(law ordered-renaming-copy (accepted (small "renaming_two_steps_copy") (ordered)))
!(law ordered-chain (accepted (small "chain_10") (ordered)))
!(law ordered-every-element-is-a (accepted (small "every_element_is_a") (ordered)))
!(law ordered-every-element-is-a-turned (accepted (small "every_element_is_a_turned") (ordered)))
!(law ordered-quoted-name (accepted (small "quoted_name") (ordered)))
!(law ordered-vanishing-variable (accepted (small "vanishing_variable") (ordered)))
!(law ordered-syllogism (accepted (syllogism) (ordered)))

; Each kind of step occurs in an accepted certificate.
!(law resolution-occurs (has-kind (fixture "renaming_two_steps") (unrestricted) fo-proof:step))
!(law factoring-occurs (has-kind (fixture "factoring_two_clauses") (unrestricted) fo-proof:factoring))
!(law equality-resolution-occurs
   (has-kind (small "equality_reflexivity") (unrestricted) fo-proof:equality-resolution))
!(law superposition-occurs (has-kind (fixture "superposition_unit") (unrestricted) fo-proof:superposition))
!(law equality-factoring-occurs
   (has-kind (small "every_element_is_a") (ordered) fo-proof:equality-factoring))
; Equality factoring that turns one of its two equations.
(= (turning-factoring (fo-proof:steps-cons $step $rest))
   (case $step
     (((fo-proof:equality-factoring $id $p $o1 $j $o2 $c) (if (== $o1 $o2) (turning-factoring $rest) True))
      ($other (turning-factoring $rest)))))
(= (turning-factoring (fo-proof:steps-nil)) False)
!(law equality-factoring-turns-an-equation
   (case (certified (small "every_element_is_a_turned") (ordered))
     (((Certified $problem (fo-proof:certificate $source $steps $last)) (turning-factoring $steps))
      ($other False))))

; A variable of a parent's instance that the conclusion lacks is named U0,
; U1, ... in the step's own derived scope.
(= (instance-scopes $x)
   (if (== (get-metatype $x) Expression)
       (case $x
         (((fo-resolution:variable-id $scope (fo-resolution:variable-name $name))
            (if (str:starts-with $name "U") ($scope) ()))
          ($other
            (if (== $x ()) ()
                (let ($head $rest) (decons-atom $x)
                  (let $a (instance-scopes $head)
                    (let $b (instance-scopes $rest) (gcc:concat $a $b))))))))
       ()))
(= (own-scopes (fo-proof:steps-nil)) (Scopes 0))
(= (own-scopes (fo-proof:steps-cons $step $rest))
   (let $fields (cdr-atom $step)
     (let (fo-proof:derived-clause $k) (car-atom $fields)
       (let $scopes (instance-scopes $step)
         (if (gcc:all-equal $scopes (fo-proof:derived-scope $k))
             (case (own-scopes $rest) (((Scopes $n) (let $m (+ $n (size-atom $scopes)) (Scopes $m)))))
             Foreign)))))
(= (gcc:all-equal $xs $y)
   (if (== $xs ()) True (let ($x $rest) (decons-atom $xs) (if (== $x $y) (gcc:all-equal $rest $y) False))))
!(law instance-variables-in-own-scope
   (case (certified (small "vanishing_variable") (unrestricted))
     (((Certified $problem (fo-proof:certificate $source $steps $last))
        (case (own-scopes $steps) (((Scopes $n) (> $n 0)) ($other False))))
      ($other False))))

; Two clauses are the same up to renaming and the order of their literals,
; and not when the variables are shared differently.
!(law same-clause-in-another-order
   (let $kept (gc:clause ((neg (tptp-lower:q $z)) (pos (tptp-lower:p $z))))
     (gcc:same-clause ((pos (tptp-lower:p $x)) (neg (tptp-lower:q $x))) $kept)))
!(law same-clause-needs-the-same-sharing
   (let $kept (gc:clause ((neg (tptp-lower:q $z)) (pos (tptp-lower:p $w))))
     (== (gcc:same-clause ((pos (tptp-lower:p $x)) (neg (tptp-lower:q $x))) $kept) False)))

; --------------------------------------------- no certificate without proof --
!(law twin-consistent-axioms (no-certificate (small "consistent_axioms_satisfiable") 20))
!(law twin-congruence (no-certificate (small "equality_congruence_satisfiable") 20))
!(law twin-distinct-constants (no-certificate (small "equality_distinct_constants_satisfiable") 20))
!(law twin-paramodulation (no-certificate (small "equality_paramodulation_satisfiable") 20))
!(law twin-resolution-with-a-variable
   (no-certificate (small "equality_resolution_variable_satisfiable") 20))
!(law twin-symmetry (no-certificate (small "equality_symmetry_satisfiable") 20))
!(law twin-transitivity (no-certificate (fixture "equality_transitivity_satisfiable") 20))
!(law twin-factoring (no-certificate (fixture "factoring_two_clauses_satisfiable") 20))
!(law twin-merging (no-certificate (fixture "merging_ground_three_satisfiable") 20))
!(law twin-occurs-check (no-certificate (small "occurs_check_satisfiable") 20))
!(law twin-renaming (no-certificate (fixture "renaming_two_steps_satisfiable") 8))
!(law twin-from-a-longer-clause (no-certificate (small "superposition_from_nonunit_satisfiable") 20))
!(law twin-into-a-longer-clause (no-certificate (small "superposition_into_nonunit_satisfiable") 20))
!(law twin-unit-superposition (no-certificate (fixture "superposition_unit_satisfiable") 20))
!(law twin-commutativity (no-certificate (fixture "commutativity_rewrite_satisfiable") 20))
!(law twin-rewrite-from-a-variable (no-certificate (fixture "rewrite_from_variable_satisfiable") 20))

; No certificate when interpreting the problem's truth values or constants
; changes its clause list, and the reason names which: a $false literal is
; dropped from its clause, a $true literal drops its clause; two distinct
; objects of different text give the prover a disequation, and $distinct is
; expanded.  One interpreted constant changes nothing and is certified.  A
; problem the prover cannot read, and a policy it does not know, are named
; too.
(= (first-clause-of $file)
   (case (gct:problem $file TPTP:NoLibraryRoot)
     (((fo-resolution:problem $source (fo-resolution:clauses-cons (fo-resolution:clause $occurrence $n $r $l) $rest))
        $occurrence)
      ($other (NoFirstClause $other)))))
!(law false-literal-refused
   (let $occurrence (first-clause-of "tests/atp/tptp_names/p_or_false.p")
     (== (certified "tests/atp/tptp_names/p_or_false.p" (unrestricted))
         (NoCertificate (TruthValuesChangeClause $occurrence)))))
!(law true-literal-refused
   (let $occurrence (first-clause-of "tests/atp/tptp_names/true_or_p.p")
     (== (certified "tests/atp/tptp_names/true_or_p.p" (unrestricted))
         (NoCertificate (TruthValuesChangeClause $occurrence)))))
!(law interpreted-constants-refused
   (== (certified "tests/atp/tptp_names/do_eq.p" (unrestricted))
       (NoCertificate InterpretedConstantsChangeClauses)))
!(law distinct-refused
   (== (certified "tests/atp/tptp_names/distinct_pred.p" (unrestricted))
       (NoCertificate InterpretedConstantsChangeClauses)))
!(law one-number-certified (accepted (small "one_number") (unrestricted)))
!(law rational-refused
   (case (certified "tests/atp/tptp_names/rational.p" (unrestricted))
     (((NoCertificate (ProblemRefused (UninterpretedNumber rational $text))) True) ($other False))))
; A clause that is not read back as written has no certificate either: here
; a rational number, given to the producer as a problem already read.
(= (half) (fo-resolution:term-number (fo-resolution:number-rational) "1/2"))
(= (rational-clauses)
   (fo-resolution:clauses-cons
     (fo-resolution:clause (fo-resolution:occurrence (fo-resolution:source-digest "d") 0)
       (fo-resolution:formula-name-integer "1") (fo-resolution:role "axiom")
       (fo-resolution:literals-cons
         (fo-resolution:literal-positive
           (fo-resolution:atom-predicate (fo-resolution:symbol-name (fo-resolution:symbol-lower) "p")
             (fo-resolution:terms-cons (half) (fo-resolution:terms-nil))))
         (fo-resolution:literals-nil)))
     (fo-resolution:clauses-nil)))
!(law clause-not-read-back
   (== (gcc:inputs optimized (rational-clauses))
       (NoCertificate (InputNotReadClauseForClause (fo-resolution:occurrence (fo-resolution:source-digest "d") 0)))))
!(law unknown-policy-refused
   (case (certified (fixture "superposition_unit") (lightest bogus none))
     (((NoCertificate (ProverRefused $why)) True) ($other False))))
; A proof from an input clause that is no clause of the problem has no
; certificate: here the prover is given ~q(g(a)) besides the problem.
(= (certify-with-extra $file $extra)
   (case (gct:problem $file TPTP:NoLibraryRoot)
     (((fo-resolution:problem $source $clauses)
        (let $inputs (gcc:inputs optimized $clauses)
          (let $plain (gcc:input-forms $inputs)
            (let $all (cons-atom $extra $plain)
              (let $policy (unrestricted)
                (let $kb (gc:start-with $policy $all)
                  (case (gc:run $kb 60)
                    (((refuted ($empty))
                       (gcc:certificate $kb $inputs $source $empty (fo-resolution:problem $source $clauses)))
                     ((refuted ($empty $more))
                       (gcc:certificate $kb $inputs $source $empty (fo-resolution:problem $source $clauses)))
                     ($verdict (NotRefuted $verdict))))))))))
      ($other (NoProblem $other)))))
!(law input-not-in-problem
   (case (certify-with-extra (fixture "superposition_unit") ((neg (tptp-lower:q (tptp-lower:g tptp-lower:a)))))
     (((NoCertificate (InputNotInProblem $numbers)) True) ($other False))))

; ------------------------------------------------------ forged certificates --
; A forgery changes the first step of one kind, or the certificate as a whole.
(= (verdict $file $policy $mutation $kind)
   (case (certified $file $policy)
     (((Certified $problem $certificate)
        (let $forged (forge $kind $mutation $certificate)
          (tptp-resolution-example:check:certificate $problem $forged)))
      ($other (NoCertificateToForge $other)))))
(= (rejected $file $policy $mutation $kind $reason)
   (== (verdict $file $policy $mutation $kind) (FOCheck.Rejected $reason)))
; Rejected for one of two reasons: which one depends on the proof the search
; found, which differs between the language modes.
(= (rejected-either $file $policy $mutation $kind $reason $other-reason)
   (let $v (verdict $file $policy $mutation $kind)
     (if (== $v (FOCheck.Rejected $reason)) True (== $v (FOCheck.Rejected $other-reason)))))
(= (forge $kind $mutation (fo-proof:certificate $source $steps $last))
   (let $forged (forge-steps $kind $mutation $steps) (fo-proof:certificate $source $forged $last)))
(= (forge-steps $kind $mutation (fo-proof:steps-cons $step $rest))
   (if (== (car-atom $step) $kind)
       (let $new (mutate $mutation $step) (fo-proof:steps-cons $new $rest))
       (let $more (forge-steps $kind $mutation $rest) (fo-proof:steps-cons $step $more))))
(= (forged-literal $c)
   (fo-resolution:literals-cons
     (fo-resolution:literal-positive
       (fo-resolution:atom-predicate (fo-resolution:symbol-name (fo-resolution:symbol-lower) "forged")
         (fo-resolution:terms-nil)))
     $c))
(= (keep) (fo-proof:substitution (fo-proof:bindings-nil)))
(= (turn (fo-proof:left-to-right)) (fo-proof:right-to-left))
(= (turn (fo-proof:right-to-left)) (fo-proof:left-to-right))
; A literal more in the conclusion.
(= (mutate add-literal (fo-proof:step $id $l $r $c)) (fo-proof:step $id $l $r (forged-literal $c)))
(= (mutate add-literal (fo-proof:factoring $id $p $j $c)) (fo-proof:factoring $id $p $j (forged-literal $c)))
(= (mutate add-literal (fo-proof:equality-resolution $id $p $c))
   (fo-proof:equality-resolution $id $p (forged-literal $c)))
(= (mutate add-literal (fo-proof:superposition $id $f $o $i $pos $c))
   (fo-proof:superposition $id $f $o $i $pos (forged-literal $c)))
(= (mutate add-literal (fo-proof:equality-factoring $id $p $o1 $j $o2 $c))
   (fo-proof:equality-factoring $id $p $o1 $j $o2 (forged-literal $c)))
; The first parent's instance replaced by the parent itself.
(= (mutate no-instance (fo-proof:step $id (fo-proof:parent $a $i $s) $r $c))
   (fo-proof:step $id (fo-proof:parent $a $i (keep)) $r $c))
(= (mutate no-instance (fo-proof:factoring $id (fo-proof:parent $a $i $s) $j $c))
   (fo-proof:factoring $id (fo-proof:parent $a $i (keep)) $j $c))
(= (mutate no-instance (fo-proof:equality-resolution $id (fo-proof:parent $a $i $s) $c))
   (fo-proof:equality-resolution $id (fo-proof:parent $a $i (keep)) $c))
(= (mutate no-instance (fo-proof:superposition $id (fo-proof:parent $a $i $s) $o $into $pos $c))
   (fo-proof:superposition $id (fo-proof:parent $a $i (keep)) $o $into $pos $c))
(= (mutate no-instance (fo-proof:equality-factoring $id (fo-proof:parent $a $i $s) $o1 $j $o2 $c))
   (fo-proof:equality-factoring $id (fo-proof:parent $a $i (keep)) $o1 $j $o2 $c))
; The literal chosen one further on: resolution's left one, factoring's and
; equality factoring's second, equality resolution's, superposition's target.
(= (mutate next-literal (fo-proof:step $id (fo-proof:parent $a $i $s) $r $c))
   (let $k (+ $i 1) (fo-proof:step $id (fo-proof:parent $a $k $s) $r $c)))
(= (mutate next-literal (fo-proof:factoring $id $p $j $c))
   (let $k (+ $j 1) (fo-proof:factoring $id $p $k $c)))
(= (mutate next-literal (fo-proof:equality-resolution $id (fo-proof:parent $a $i $s) $c))
   (let $k (+ $i 1) (fo-proof:equality-resolution $id (fo-proof:parent $a $k $s) $c)))
(= (mutate next-literal (fo-proof:superposition $id $f $o (fo-proof:parent $a $i $s) $pos $c))
   (let $k (+ $i 1) (fo-proof:superposition $id $f $o (fo-proof:parent $a $k $s) $pos $c)))
(= (mutate next-literal (fo-proof:equality-factoring $id $p $o1 $j $o2 $c))
   (let $k (+ $j 1) (fo-proof:equality-factoring $id $p $o1 $k $o2 $c)))
; An equation turned.
(= (mutate turned (fo-proof:superposition $id $f $o $i $pos $c))
   (let $t (turn $o) (fo-proof:superposition $id $f $t $i $pos $c)))
(= (mutate turned (fo-proof:equality-factoring $id $p $o1 $j $o2 $c))
   (let $t (turn $o1) (fo-proof:equality-factoring $id $p $t $j $o2 $c)))
(= (mutate turned-second (fo-proof:equality-factoring $id $p $o1 $j $o2 $c))
   (let $t (turn $o2) (fo-proof:equality-factoring $id $p $o1 $j $t $c)))
; The rewritten place moved: one argument further, or one level deeper.
(= (mutate other-argument (fo-proof:superposition $id $f $o $i (fo-proof:position-cons $k $rest) $c))
   (let $m (+ $k 1) (fo-proof:superposition $id $f $o $i (fo-proof:position-cons $m $rest) $c)))
(= (mutate deeper (fo-proof:superposition $id $f $o $i $pos $c))
   (fo-proof:superposition $id $f $o $i (fo-proof:position-cons 0 $pos) $c))
; The step's variables named in another derived clause's scope, in its
; instances and its conclusion alike.
(= (mutate foreign-scope $step)
   (let $fields (cdr-atom $step)
     (let (fo-proof:derived-clause $k) (car-atom $fields)
       (let $other (+ $k 7) (rescope $step (fo-proof:derived-scope $k) (fo-proof:derived-scope $other))))))
(= (rescope $term $from $to)
   (if (== $term $from) $to
       (if (== (get-metatype $term) Expression)
           (if (== $term ()) ()
               (let ($first $rest) (decons-atom $term)
                 (let $a (rescope $first $from $to)
                   (let $b (rescope $rest $from $to) (cons-atom $a $b)))))
           $term)))

!(law forged-resolution-conclusion
   (rejected (fixture "renaming_two_steps") (unrestricted) add-literal fo-proof:step ResolventDoesNotMatch))
!(law forged-resolution-instance
   (rejected (fixture "renaming_two_steps") (unrestricted) no-instance fo-proof:step
     SelectedLiteralsNotComplementary))
; The literal one further on is not complementary, or not there when the
; parent has one literal.
!(law forged-resolution-literal
   (rejected-either (fixture "renaming_two_steps") (unrestricted) next-literal fo-proof:step
     SelectedLiteralsNotComplementary SelectedPositionOutOfRange))
!(law forged-resolution-scope
   (rejected (fixture "renaming_two_steps") (unrestricted) foreign-scope fo-proof:step ForeignDerivedScope))
!(law forged-factoring-conclusion
   (rejected (fixture "factoring_two_clauses") (unrestricted) add-literal fo-proof:factoring
     ConclusionDoesNotMatch))
!(law forged-factoring-instance
   (rejected (fixture "factoring_two_clauses") (unrestricted) no-instance fo-proof:factoring
     FactoredLiteralsDiffer))
!(law forged-factoring-literal
   (rejected (fixture "factoring_two_clauses") (unrestricted) next-literal fo-proof:factoring
     SelectedPositionOutOfRange))
!(law forged-equality-resolution-conclusion
   (rejected (small "equality_resolution_variable") (unrestricted) add-literal fo-proof:equality-resolution
     ConclusionDoesNotMatch))
!(law forged-equality-resolution-instance
   (rejected (small "equality_resolution_variable") (unrestricted) no-instance fo-proof:equality-resolution
     EquationSidesDiffer))
!(law forged-equality-resolution-literal
   (rejected (small "equality_symmetry") (unrestricted) next-literal fo-proof:equality-resolution
     SelectedPositionOutOfRange))
!(law forged-superposition-conclusion
   (rejected (fixture "superposition_unit") (unrestricted) add-literal fo-proof:superposition
     ConclusionDoesNotMatch))
!(law forged-superposition-instance
   (rejected (fixture "superposition_unit") (unrestricted) no-instance fo-proof:superposition
     RewrittenSubtermDiffers))
!(law forged-superposition-literal
   (rejected (fixture "superposition_unit") (unrestricted) next-literal fo-proof:superposition
     SelectedPositionOutOfRange))
!(law forged-superposition-orientation
   (rejected (fixture "superposition_unit") (unrestricted) turned fo-proof:superposition
     RewrittenSubtermDiffers))
!(law forged-superposition-position
   (rejected (fixture "superposition_unit") (unrestricted) other-argument fo-proof:superposition
     PositionOutOfRange))
!(law forged-superposition-depth
   (rejected (fixture "superposition_unit") (unrestricted) deeper fo-proof:superposition
     RewrittenSubtermDiffers))
!(law forged-equality-factoring-conclusion
   (rejected (small "every_element_is_a") (ordered) add-literal fo-proof:equality-factoring
     ConclusionDoesNotMatch))
!(law forged-equality-factoring-instance
   (rejected (small "every_element_is_a") (ordered) no-instance fo-proof:equality-factoring
     EquationLeftSidesDiffer))
!(law forged-equality-factoring-literal
   (rejected (small "every_element_is_a") (ordered) next-literal fo-proof:equality-factoring
     SelectedPositionOutOfRange))
!(law forged-equality-factoring-orientation
   (rejected (small "every_element_is_a") (ordered) turned fo-proof:equality-factoring
     EquationLeftSidesDiffer))
!(law forged-equality-factoring-second-orientation
   (rejected (small "every_element_is_a") (ordered) turned-second fo-proof:equality-factoring
     EquationLeftSidesDiffer))

; Forged as a whole: the first step numbered as another, two steps swapped
; (the second may cite the first, which is then not yet derived), the last
; clause not the empty one or not derived at all, and another problem's
; source.
(= (forged-whole $file $policy $forgery)
   (case (certified $file $policy)
     (((Certified $problem $certificate)
        (let $forged (whole $forgery $certificate)
          (tptp-resolution-example:check:certificate $problem $forged)))
      ($other (NoCertificateToForge $other)))))
(= (whole swapped (fo-proof:certificate $s (fo-proof:steps-cons $a (fo-proof:steps-cons $b $rest)) $last))
   (fo-proof:certificate $s (fo-proof:steps-cons $b (fo-proof:steps-cons $a $rest)) $last))
(= (whole renumbered (fo-proof:certificate $s (fo-proof:steps-cons $a $rest) $last))
   (let $fields (cdr-atom $a)
     (let $kind (car-atom $a)
       (let $others (cdr-atom $fields)
         (let $tail (cons-atom (fo-proof:derived-clause 5) $others)
           (let $b (cons-atom $kind $tail)
             (fo-proof:certificate $s (fo-proof:steps-cons $b $rest) $last)))))))
(= (whole first-is-last (fo-proof:certificate $s $steps $last))
   (fo-proof:certificate $s $steps (fo-proof:derived-clause 0)))
(= (whole beyond-the-last (fo-proof:certificate $s $steps $last))
   (fo-proof:certificate $s $steps (fo-proof:derived-clause 99)))
(= (whole other-source (fo-proof:certificate $s $steps $last))
   (fo-proof:certificate (fo-resolution:source-digest "another") $steps $last))
!(law forged-step-number
   (== (forged-whole (fixture "renaming_two_steps") (unrestricted) renumbered)
       (FOCheck.Rejected StepIdentifierOutOfOrder)))
!(law forged-step-order
   (let $v (forged-whole (fixture "renaming_two_steps") (unrestricted) swapped)
     (if (== $v (FOCheck.Rejected StepIdentifierOutOfOrder)) True
         (== $v (FOCheck.Rejected ParentClauseNotDerived)))))
!(law forged-last-clause-not-empty
   (== (forged-whole (fixture "renaming_two_steps") (unrestricted) first-is-last)
       (FOCheck.Rejected ConcludingClauseNotEmpty)))
!(law forged-last-clause-not-derived
   (== (forged-whole (fixture "renaming_two_steps") (unrestricted) beyond-the-last)
       (FOCheck.Rejected ConcludingClauseNotDerived)))
!(law forged-source
   (== (forged-whole (fixture "renaming_two_steps") (unrestricted) other-source)
       (FOCheck.Rejected SourceDigestMismatch)))

; ------------------------------------------------ TPTP derivation records --
; A certificate prints through lib_tptp as TPTP derivation records, each
; step naming its rule and its parents, and the printed text reads back to
; the same records.
(= (records $file $policy)
   (case (certified $file $policy)
     (((Certified (fo-resolution:problem (fo-resolution:source-digest $digest) $clauses) $certificate)
        (let $problem (fo-resolution:problem (fo-resolution:source-digest $digest) $clauses)
          (let $files (tptp-cert-v1:files-cons (tptp-cert-v1:file $digest $file) (tptp-cert-v1:files-nil))
            (let $records (tptp:certificate-records $problem $certificate $files)
              (let $reader (tptp:open-reader strict)
                (let $text (tptp:print $reader $records)
                  (let $again (tptp:read-text $reader mixed $text)
                    (Records $text (if (== $records $again) same different)))))))))
      ($other (NoRecords $other)))))
(= (read-back-naming $file $policy $rule)
   (case (records $file $policy)
     (((Records $text same)
        (case (str:find $text $rule) (((TextNotFound $needle) False) ($at True))))
      ($other False))))
!(law records-resolution
   (read-back-naming (fixture "renaming_two_steps") (unrestricted) "inference(resolution,"))
!(law records-factoring
   (read-back-naming (fixture "factoring_two_clauses") (unrestricted) "inference(factoring,"))
!(law records-equality-resolution
   (read-back-naming (small "equality_reflexivity") (unrestricted) "inference(equality_resolution,"))
!(law records-superposition
   (read-back-naming (fixture "superposition_unit") (unrestricted) "inference(superposition,"))
!(law records-equality-factoring
   (read-back-naming (small "every_element_is_a") (ordered) "inference(equality_factoring,"))
!(law records-quoted-name (read-back-naming (small "quoted_name") (unrestricted) "('"))
; Whole derivations: a step names its parents, and superposition names the
; clause rewritten from, then the clause rewritten into.
!(law records-factoring-two-clauses
   (== (records (fixture "factoring_two_clauses") (unrestricted))
       (Records "cnf(i_0,axiom,p(X)|p(Y),file('tests/atp/problems/factoring_two_clauses.p',some_p)).
cnf(i_1,negated_conjecture,~p(a)|~p(b),file('tests/atp/problems/factoring_two_clauses.p',not_both)).
cnf(c_0,plain,p(X0),inference(factoring,[status(thm)],[i_0])).
cnf(c_1,plain,~p(b),inference(resolution,[status(thm)],[i_1,c_0])).
cnf(c_2,plain,$false,inference(resolution,[status(thm)],[c_1,c_0])).
" same)))
!(law records-every-element-is-a
   (== (records (small "every_element_is_a") (ordered))
       (Records "cnf(i_0,axiom,X=a|Y=a,file('tests/atp/certificates/every_element_is_a.p',all_a)).
cnf(i_1,negated_conjecture,b!=a,file('tests/atp/certificates/every_element_is_a.p',b_not_a)).
cnf(c_0,plain,a!=a|X0=a,inference(equality_factoring,[status(thm)],[i_0])).
cnf(c_1,plain,X0=a,inference(equality_resolution,[status(thm)],[c_0])).
cnf(c_2,plain,a!=a,inference(superposition,[status(thm)],[c_1,i_1])).
cnf(c_3,plain,$false,inference(equality_resolution,[status(thm)],[c_2])).
" same)))

; ------------------------------------------------- two writers, one meaning --
; The certificate with its terms written one equation per constructor is the
; certificate with its terms written by the inverse of the definition's fold.
(= (same-by-both $file $policy)
   (let $optimized (gcc:certify-by optimized $file TPTP:NoLibraryRoot $policy 400)
     (let $derived (gcc:certify-by derived $file TPTP:NoLibraryRoot $policy 400)
       (case $optimized
         (((Certified $problem $certificate) (== $optimized $derived))
          ($other False))))))
!(law both-writers-renaming (same-by-both (fixture "renaming_two_steps") (unrestricted)))
!(law both-writers-factoring (same-by-both (fixture "factoring_two_clauses") (unrestricted)))
!(law both-writers-merging (same-by-both (fixture "merging_ground_four") (unrestricted)))
!(law both-writers-transitivity (same-by-both (fixture "equality_transitivity") (unrestricted)))
!(law both-writers-unit-superposition (same-by-both (fixture "superposition_unit") (unrestricted)))
!(law both-writers-commutativity (same-by-both (fixture "commutativity_rewrite") (unrestricted)))
!(law both-writers-rewrite-from-a-variable (same-by-both (fixture "rewrite_from_variable") (unrestricted)))
!(law both-writers-contradictory-axioms (same-by-both (small "contradictory_axioms") (unrestricted)))
!(law both-writers-reflexivity (same-by-both (small "equality_reflexivity") (unrestricted)))
!(law both-writers-resolution-with-a-variable
   (same-by-both (small "equality_resolution_variable") (unrestricted)))
!(law both-writers-symmetry (same-by-both (small "equality_symmetry") (unrestricted)))
!(law both-writers-congruence (same-by-both (small "equality_congruence") (unrestricted)))
!(law both-writers-paramodulation (same-by-both (small "equality_paramodulation") (unrestricted)))
!(law both-writers-into-a-longer-clause (same-by-both (small "superposition_into_nonunit") (unrestricted)))
!(law both-writers-from-a-longer-clause (same-by-both (small "superposition_from_nonunit") (unrestricted)))
!(law both-writers-factoring-copies (same-by-both (small "factoring_two_clauses_copy") (unrestricted)))
!(law both-writers-renaming-copy (same-by-both (small "renaming_two_steps_copy") (unrestricted)))
!(law both-writers-chain (same-by-both (small "chain_10") (unrestricted)))
!(law both-writers-quoted-name (same-by-both (small "quoted_name") (unrestricted)))
!(law both-writers-vanishing-variable (same-by-both (small "vanishing_variable") (unrestricted)))
!(law both-writers-syllogism (same-by-both (syllogism) (unrestricted)))
!(law both-writers-every-element-is-a (same-by-both (small "every_element_is_a") (ordered)))
!(law both-writers-every-element-is-a-turned (same-by-both (small "every_element_is_a_turned") (ordered)))
; Every constructor the writers write: a variable, a number, a distinct
; object, a quoted function, an equation, both signs.
(= (hand-written)
   ((pos (tptp-lower:p (gcc:var (identity 1)) (tptp-number "3") (tptp-distinct "x")))
    (neg (eq tptp-lower:a (tptp-quoted:f tptp-lower:b)))))
!(law both-writers-every-constructor
   (let $named (hand-written)
     (let $o (gcc:write-literals optimized $named)
       (let $d (gcc:write-literals derived $named)
         (if (== $o $d)
             (== $o (fo-resolution:literals-cons
                      (fo-resolution:literal-positive
                        (fo-resolution:atom-predicate (fo-resolution:symbol-name (fo-resolution:symbol-lower) "p")
                          (fo-resolution:terms-cons (fo-resolution:term-variable (identity 1))
                            (fo-resolution:terms-cons (fo-resolution:term-number (fo-resolution:number-integer) "3")
                              (fo-resolution:terms-cons (fo-resolution:term-distinct "x") (fo-resolution:terms-nil))))))
                      (fo-resolution:literals-cons
                        (fo-resolution:literal-negative
                          (fo-resolution:atom-equality
                            (fo-resolution:term-function (fo-resolution:symbol-name (fo-resolution:symbol-lower) "a")
                              (fo-resolution:terms-nil))
                            (fo-resolution:term-function (fo-resolution:symbol-name (fo-resolution:symbol-quoted) "f")
                              (fo-resolution:terms-cons
                                (fo-resolution:term-function (fo-resolution:symbol-name (fo-resolution:symbol-lower) "b")
                                  (fo-resolution:terms-nil))
                                (fo-resolution:terms-nil)))))
                        (fo-resolution:literals-nil))))
             False)))))
; A name without a kind is no name of the definition: the derived writer
; writes nothing, the optimized one marks the place.
!(law derived-writes-no-unnamed-symbol
   (let $named ((pos (eq a b)))
     (== (gcc:write-literals derived $named) (NotWritten "Literals" ((pos (eq a b)))))))
!(law optimized-marks-an-unnamed-symbol
   (let $named ((pos (tptp-lower:p a)))
     (== (gcc:write-literals optimized $named)
         (fo-resolution:literals-cons
           (fo-resolution:literal-positive
             (fo-resolution:atom-predicate (fo-resolution:symbol-name (fo-resolution:symbol-lower) "p")
               (fo-resolution:terms-cons
                 (fo-resolution:term-function (NotWritten "SymbolName" "a") (fo-resolution:terms-nil))
                 (fo-resolution:terms-nil))))
           (fo-resolution:literals-nil)))))
