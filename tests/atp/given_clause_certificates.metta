; End-to-end proof production. Check the certificate against its problem,
; then print and reread the same proof. The checker has its own forged and
; alternative derivations in certificate_steps.metta.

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
(= (accepted $file $policy) (verified $file (certified $file $policy)))

; Each inference names only preceding records. Names identify occurrences,
; even if two input clauses or two conclusions happen to be equal.
(= (known-parents $parents $seen)
   (if (== (size-atom $parents) 0) True
       (let ($name $rest) (decons-atom $parents)
         (if (gcc:member $name $seen) (known-parents $rest $seen) False))))
(= (valid-source (file $path $label) $seen) True)
(= (valid-source (inference $rule $status $parents) $seen)
   (if (== (size-atom $parents) 0) False (known-parents $parents $seen)))
(= (proof-records $records $seen $empty)
   (if (== (size-atom $records) 0) $empty
       (let ((cnf $name $role $clause $source) $rest) (decons-atom $records)
         (if (gcc:member $name $seen) False
           (if (valid-source $source $seen)
               (proof-records $rest (cons-atom $name $seen)
                 (if (== $clause (∨ §false)) True $empty))
               False)))))
!(law no-forward-reference
   (== (proof-records ((cnf end plain (∨ §false) (inference resolution () (i j)))
                      (cnf i axiom (∨ p) (file f p))
                      (cnf j axiom (∨ (¬ p)) (file f n))) () False) False))
!(law no-duplicate-record
   (== (proof-records ((cnf i axiom (∨ p) (file f p))
                       (cnf i plain (∨ §false) (inference resolution () (i i)))) () False) False))
!(law no-empty-clause
   (== (proof-records ((cnf i axiom (∨ p) (file f p))) () False) False))
; Reuse one search for the full check, the round trip, and a mutation
; that keeps the proof steps but changes the source they claim.
(= (checked-mutation $file $policy)
   (let $problem (gct:problem $file TPTP:NoLibraryRoot)
     (let (Certified $returned $certificate) (gcc:certify-problem $problem $policy 400)
       (if (== $returned $problem)
         (if (verified $file (Certified $problem $certificate))
           (let (fo-proof:certificate $source $steps $last) $certificate
             (== (tptp-resolution-example:check:certificate $problem
                   (fo-proof:certificate (fo-resolution:source-digest "different") $steps $last))
                 (FOCheck.Rejected SourceDigestMismatch)))
           False)
         False))))
(= (verified $file (Certified (fo-resolution:problem $source $clauses) $certificate))
   (let $problem (fo-resolution:problem $source $clauses)
     (if (== (tptp-resolution-example:check:certificate $problem $certificate) (FOCheck.Verified))
         (let (fo-resolution:source-digest $digest) $source
           (let $files (tptp-cert-v1:files-cons (tptp-cert-v1:file $digest $file) (tptp-cert-v1:files-nil))
             (let $records (tptp:certificate-records $problem $certificate $files)
               (let $reader (tptp:open-reader strict)
                 (let $text (tptp:print $reader $records)
                   (if (== $records (tptp:read-text $reader mixed $text))
                       (proof-records $records () False) False))))))
         False)))
; Each named fixture below needs a genuine inference. Check both writers
; on the same extracted proof, without fixing step order or variable names.
(= (has-kind (fo-proof:steps-nil) $kind) False)
(= (has-kind (fo-proof:steps-cons $step $rest) $kind)
   (if (== (car-atom $step) $kind) True (has-kind $rest $kind)))
(= (both-writers $file $policy $kind)
   (let* (($problem (gct:problem $file TPTP:NoLibraryRoot))
          ((fo-resolution:problem $source $clauses) $problem)
          ($inputs (gcc:inputs derived $clauses))
          ($plain (gcc:input-forms $inputs))
          ($kb (gc:start-with $policy $plain))
          ((refuted $roots) (gc:run $kb 400))
          ($root (car-atom $roots))
          ($proof (gcc:certificate $kb $inputs $source $root $problem))
          ((Certified $_p (fo-proof:certificate $_s $steps $_last)) $proof))
     (if (has-kind $steps $kind)
         (if (verified $file (gcc:written derived $proof))
             (verified $file (gcc:written optimized $proof)) False)
         False)))

(= (saturates $file)
   (== (gcc:certify $file TPTP:NoLibraryRoot (unrestricted) 20)
       (NoCertificate (NotRefuted saturated))))

; One end-to-end search per problem. The policy tests exercise selection,
; ordering and admissibility independently.
!(law unrestricted-renaming (accepted (fixture "renaming_two_steps") (unrestricted)))
!(law unrestricted-factoring (both-writers (fixture "factoring_two_clauses") (unrestricted) fo-proof:factoring))
!(law unrestricted-merging (accepted (fixture "merging_ground_four") (unrestricted)))
!(law unrestricted-transitivity (accepted (fixture "equality_transitivity") (unrestricted)))
!(law unrestricted-rewrite-from-a-variable (accepted (fixture "rewrite_from_variable") (unrestricted)))
!(law unrestricted-contradictory-axioms (accepted (small "contradictory_axioms") (unrestricted)))
!(law unrestricted-reflexivity (accepted (small "equality_reflexivity") (unrestricted)))
!(law unrestricted-resolution-with-a-variable (both-writers (small "equality_resolution_variable") (unrestricted) fo-proof:equality-resolution))
!(law unrestricted-symmetry (accepted (small "equality_symmetry") (unrestricted)))
!(law unrestricted-congruence (accepted (small "equality_congruence") (unrestricted)))
!(law unrestricted-paramodulation (accepted (small "equality_paramodulation") (unrestricted)))
!(law unrestricted-into-a-longer-clause (accepted (small "superposition_into_nonunit") (unrestricted)))
!(law ordered-unit-superposition (checked-mutation (fixture "superposition_unit") (ordered)))
!(law ordered-commutativity (accepted (fixture "commutativity_rewrite") (ordered)))
!(law ordered-from-a-longer-clause (accepted (small "superposition_from_nonunit") (ordered)))
!(law ordered-factoring-copies (accepted (small "factoring_two_clauses_copy") (ordered)))
!(law ordered-renaming-copy (accepted (small "renaming_two_steps_copy") (ordered)))
!(law ordered-chain (accepted (small "chain_10") (ordered)))
!(law ordered-every-element-is-a (both-writers (small "every_element_is_a") (ordered) fo-proof:equality-factoring))
!(law ordered-every-element-is-a-turned (both-writers (small "every_element_is_a_turned") (ordered) fo-proof:equality-factoring))
!(law ordered-quoted-name (accepted (small "quoted_name") (ordered)))
!(law ordered-vanishing-variable (accepted (small "vanishing_variable") (ordered)))
!(law ordered-syllogism (both-writers (syllogism) (ordered) fo-proof:step))

; Two clauses are the same up to renaming and the order of their literals,
; and not when the variables are shared differently.
!(law same-clause-in-another-order
   (let $kept (gc:clause ((neg (tptp-lower:q $z)) (pos (tptp-lower:p $z))))
     (gcc:same-clause ((pos (tptp-lower:p $x)) (neg (tptp-lower:q $x))) $kept)))
!(law same-clause-needs-the-same-sharing
   (let $kept (gc:clause ((neg (tptp-lower:q $z)) (pos (tptp-lower:p $w))))
     (== (gcc:same-clause ((pos (tptp-lower:p $x)) (neg (tptp-lower:q $x))) $kept) False)))

; --------------------------------------------- no certificate without proof --
; Emptying the passive set is conclusive only for a complete policy.
; Read one finite problem and vary only the restriction.
!(let $problem (gct:problem (small "consistent_axioms_satisfiable") TPTP:NoLibraryRoot)
   (let $_complete
        (law twin-consistent-axioms
          (== (gcc:certify-problem $problem (unrestricted) 20)
              (NoCertificate (NotRefuted saturated))))
     (law incomplete-search-exhausted
       (== (gcc:certify-problem $problem (lightest none none no-variable-rewrites) 20)
           (NoCertificate (NotRefuted exhausted))))))
!(law twin-congruence (saturates (small "equality_congruence_satisfiable")))
!(law twin-distinct-constants (saturates (small "equality_distinct_constants_satisfiable")))
!(law twin-paramodulation (saturates (small "equality_paramodulation_satisfiable")))
!(law twin-resolution-with-a-variable
   (saturates (small "equality_resolution_variable_satisfiable")))
!(law twin-symmetry (saturates (small "equality_symmetry_satisfiable")))
!(law twin-transitivity (saturates (fixture "equality_transitivity_satisfiable")))
!(law twin-factoring (saturates (fixture "factoring_two_clauses_satisfiable")))
!(law twin-merging (saturates (fixture "merging_ground_three_satisfiable")))
!(law twin-occurs-check (saturates (small "occurs_check_satisfiable")))
!(law twin-renaming
   (== (gcc:certify (fixture "renaming_two_steps_satisfiable") TPTP:NoLibraryRoot (unrestricted) 8)
       (NoCertificate (NotRefuted out-of-fuel))))
!(law twin-from-a-longer-clause
   (== (gcc:certify (small "superposition_from_nonunit_satisfiable") TPTP:NoLibraryRoot (ordered) 20)
       (NoCertificate (NotRefuted saturated))))
!(law twin-into-a-longer-clause (saturates (small "superposition_into_nonunit_satisfiable")))
!(law twin-unit-superposition (saturates (fixture "superposition_unit_satisfiable")))
!(law twin-commutativity (saturates (fixture "commutativity_rewrite_satisfiable")))
!(law twin-rewrite-from-a-variable (saturates (fixture "rewrite_from_variable_satisfiable")))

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

; The derived writer also has to produce a checkable derivation. It may
; choose different steps or fresh names from the optimized run.
!(law derived-proof
   (let $file (fixture "superposition_unit")
     (verified $file (gcc:certify-by derived $file TPTP:NoLibraryRoot (unrestricted) 60))))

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
