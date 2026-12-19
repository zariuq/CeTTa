; Laws of the given-clause prover on TPTP files read and clausified by lib_tptp.
; Each law prints one (pass NAME) or (fail NAME); the gate counts passes.
; E and Vampire agree on the status of every problem here; each
; unsatisfiable problem has a satisfiable twin that must not be refuted.

!(import! &self ../../examples/atp/given_clause_tptp.metta)

(= (law $name $holds)
   (if $holds (println! (pass $name)) (println! (fail $name))))

(= (outcome $file $fuel)
   (case (gct:prove $file lightest $fuel) (((refuted $steps) refuted) ($other $other))))
(= (refutes $file $fuel) (== (outcome $file $fuel) refuted))
(= (never-refutes $file $fuel) (let $o (outcome $file $fuel) (if (== $o saturated) True (== $o out-of-fuel))))

; The problem's clauses arrive with MeTTa variables and prefixed symbols.
!(law cnf-read
   (let $cs (gct:clauses "tests/atp/problems/superposition_unit.p")
     (=alpha $cs (((pos (eq (tptp-lower:f $x) (tptp-lower:g $x)))) ((pos (tptp-lower:q (tptp-lower:g tptp-lower:a)))) ((neg (tptp-lower:q (tptp-lower:f tptp-lower:a))))))))
; A name is one variable within its clause, and a different one in every other clause.
!(law variables-per-clause
   (let $cs (gct:clauses "tests/atp/problems/renaming_two_steps.p")
     (=alpha $cs (((pos (tptp-lower:p $v $v)))
                  ((neg (tptp-lower:p $x $y)) (pos (tptp-lower:p (tptp-lower:f $x) $y)))
                  ((neg (tptp-lower:p (tptp-lower:f (tptp-lower:f $z)) $z)))))))
!(law not-the-same-variables
   (let $cs (gct:clauses "tests/atp/problems/renaming_two_steps.p")
     (let $wrong (((pos (tptp-lower:p $v $v)))
                  ((neg (tptp-lower:p $v $y)) (pos (tptp-lower:p (tptp-lower:f $v) $y)))
                  ((neg (tptp-lower:p (tptp-lower:f (tptp-lower:f $z)) $z))))
       (if (=alpha $cs $wrong) False True))))

!(law unit-superposition (refutes "tests/atp/problems/superposition_unit.p" 60))
!(law unit-superposition-twin (never-refutes "tests/atp/problems/superposition_unit_satisfiable.p" 60))
!(law renaming (refutes "tests/atp/problems/renaming_two_steps.p" 60))
!(law renaming-twin (never-refutes "tests/atp/problems/renaming_two_steps_satisfiable.p" 8))
!(law factoring (refutes "tests/atp/problems/factoring_two_clauses.p" 60))
!(law factoring-twin (never-refutes "tests/atp/problems/factoring_two_clauses_satisfiable.p" 60))
!(law merging (refutes "tests/atp/problems/merging_ground_four.p" 80))
!(law merging-twin (never-refutes "tests/atp/problems/merging_ground_three_satisfiable.p" 80))
!(law transitivity (refutes "tests/atp/problems/equality_transitivity.p" 60))
!(law transitivity-twin (never-refutes "tests/atp/problems/equality_transitivity_satisfiable.p" 60))
; A fof problem: lib_tptp negates the conjecture and clausifies it.
!(law fof-syllogism (refutes "tests/langdef/tptp/resolution_clausification_v1/syllogism.p" 400))
