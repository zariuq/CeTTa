; Laws of TPTP names and of $true and $false, read by given_clause_tptp.metta.
; Each problem in tests/atp/tptp_names carries E's verdict (E 3.x --auto,
; E_verdicts.txt there); the prover must never refute a satisfiable problem
; and must refute these unsatisfiable ones.  Each law prints one (pass NAME)
; or (fail NAME); the gate counts passes.

!(import! &self ../../examples/atp/given_clause_tptp.metta)

(= (law $name $holds)
   (if $holds (println! (pass $name)) (println! (fail $name))))

(= (path $name) (str:concat "tests/atp/tptp_names/" (str:concat $name ".p")))
(= (outcome $name $fuel)
   (case (gct:prove (path $name) lightest $fuel) (((refuted $steps) refuted) ($other $other))))
(= (refutes $name $fuel) (== (outcome $name $fuel) refuted))
(= (never-refutes $name $fuel) (let $o (outcome $name $fuel) (if (== $o saturated) True (== $o out-of-fuel))))

; The spelling of the argument of the literal of clause I, and of a symbol.
(= (nth $i $items) (let ($first $rest) (decons-atom $items) (if (== $i 0) $first (nth (- $i 1) $rest))))
(= (spelling $symbol) (str:symbol->string $symbol))
(= (argument-spelling $name $i)
   (let $clause (nth $i (gct:clauses (path $name)))
     (let ($sign $atom) (nth 0 $clause)
       (spelling (nth 1 $atom)))))

; ---------------------------------------- names with MeTTa's delimiters --
; E: Satisfiable.  The two names differ, and the prover does not identify them.
!(law semicolon-kept (== (argument-spelling "semicolon" 0) "tptp-quoted:x;1"))
!(law semicolon-distinct (never-refutes "semicolon" 20))
!(law space-kept (== (argument-spelling "space" 1) "tptp-quoted:a c"))
!(law space-distinct (never-refutes "space" 20))
!(law parenthesis-kept (== (argument-spelling "parenthesis" 0) "tptp-quoted:f(b)"))
!(law parenthesis-distinct (never-refutes "parenthesis" 20))
!(law double-quote-kept (== (argument-spelling "double_quote" 1) "tptp-quoted:x\"2"))
!(law double-quote-distinct (never-refutes "double_quote" 20))
!(law delimiters-kept (== (argument-spelling "delimiters" 5) "tptp-quoted: "))
!(law delimiters-distinct (never-refutes "delimiters" 40))
; E: Unsatisfiable.  The same name twice is one name.
!(law semicolon-same (refutes "semicolon_same" 20))
!(law quoted-lower-same
   (and (== (argument-spelling "quoted_lower_same" 0) "tptp-lower:abc")
        (refutes "quoted_lower_same" 20)))
; Very long quoted names (4,000 letters, a space and a digit): E: Satisfiable
; when they differ in the last character, Unsatisfiable when they are the same.
!(law long-kept (== (str:byte-length (argument-spelling "long" 0)) 4014))
!(law long-distinct (never-refutes "long" 20))
!(law long-same (refutes "long_same" 20))

; -------------------------------------------- names that MeTTa defines --
; E: Satisfiable.  p(records(a)) and ~p(a): records is a function of lib_tptp
; under the old prefix; here it stays a name and nothing is evaluated.
!(law library-name-kept
   (let $clause (nth 0 (gct:clauses (path "library_names")))
     (let ($sign $atom) (nth 0 $clause)
       (let $term (nth 1 $atom)
         (and (== (spelling (car-atom $term)) "tptp-lower:records")
              (== (size-atom $term) 2))))))
!(law library-names-distinct (never-refutes "library_names" 20))
!(law library-names-more (never-refutes "library_names_more" 40))
!(law keywords (never-refutes "keywords" 40))
; No name the adapter made has an equation in the loaded program; the same
; test finds the equation of a lib_tptp function, so it sees the program.
(= (fresh-arguments $n)
   (if (== $n 0) () (let $rest (fresh-arguments (- $n 1)) (cons-atom $x $rest))))
(= (defined $symbol $arity)
   (let $pattern (if (== $arity 0) $symbol (cons-atom $symbol (fresh-arguments $arity)))
     (if (== (collapse (match &self (= $pattern $body) found)) ()) False True)))
(= (heads $t)
   (if (== (get-metatype $t) Expression)
       (if (== $t ()) ()
           (let ($h $args) (decons-atom $t)
             (if (== (get-metatype $h) Symbol)
                 (let $inner (heads-of-all $args) (cons-atom (Head $h (size-atom $args)) $inner))
                 (heads-of-all $t))))
       (if (== (get-metatype $t) Symbol) ((Head $t 0)) ())))
(= (heads-of-all $ts)
   (if (== $ts ()) ()
       (let ($t $rest) (decons-atom $ts)
         (let $a (heads $t) (let $b (heads-of-all $rest) (union-atom $a $b))))))
(= (clause-heads $clauses)
   (if (== $clauses ()) ()
       (let ($clause $rest) (decons-atom $clauses)
         (let $a (heads-of-all (literal-atoms $clause))
           (let $b (clause-heads $rest) (union-atom $a $b))))))
(= (literal-atoms $clause)
   (if (== $clause ()) ()
       (let (($sign $atom) $rest) (decons-atom $clause)
         (let $more (literal-atoms $rest) (cons-atom $atom $more)))))
(= (undefined-heads $name)
   (let $hs (clause-heads (gct:clauses (path $name)))
     (== (collapse (let (Head $s $n) (superpose $hs)
                     (if (== $s eq) (empty) (if (defined $s $n) $s (empty)))))
         ())))
!(law names-not-defined
   (and (undefined-heads "library_names")
        (and (undefined-heads "library_names_more") (undefined-heads "keywords"))))
!(law definedness-test-sees-the-program (defined tptp:print 1))

; ---------------------------------------------------------- numbers --
; E: Unsatisfiable.  '1' twice is one name.
!(law number-name-same (refutes "number_as_name_same" 20))
; '1' is a name and 1 a number: lib_tptp keeps them apart and so do the
; adapters (E identifies them and calls the problem Unsatisfiable; Vampire
; refuses it, 1 being of sort $int where p takes $i).
!(law number-and-name-apart
   (let $clauses (gct:clauses (path "number_as_name"))
     (let ($sign $atom) (nth 0 (nth 0 $clauses))
       (let ($sign2 $atom2) (nth 0 (nth 1 $clauses))
         (and (== (spelling (nth 1 $atom)) "tptp-quoted:1")
              (== (nth 1 $atom2) (tptp-number "1")))))))
; E: Unsatisfiable: "x;1" = "x;2" is false of distinct objects; the prover
; refutes it by rewriting p("x;1") with the equation.
!(law distinct-objects (refutes "distinct_objects" 40))

; ------------------------------------------------------ $true, $false --
; E: Unsatisfiable.
!(law false-clause (refutes "false" 5))
!(law not-true-clause (refutes "not_true" 5))
!(law p-or-false (refutes "p_or_false" 20))
!(law not-true-or-p (refutes "not_true_or_p" 20))
!(law false-is-the-empty-clause (== (gct:clauses (path "false")) (())))
; E: Satisfiable: a clause with $true or ~$false is true and is left out.
!(law true-or-p (never-refutes "true_or_p" 20))
!(law not-false-or-p (never-refutes "not_false_or_p" 20))
!(law true-clause-left-out (let $clauses (gct:clauses (path "true_or_p")) (== (size-atom $clauses) 1)))
; E: Theorem: fof $true => p with conjecture p.
!(law fof-true-implies (refutes "fof_true_implies" 60))

; --------------------------------- distinct objects, numbers, $distinct --
; TPTP interprets them: different distinct objects, and integers of different
; value, are unequal; $distinct(T...) says its arguments are pairwise unequal.
; Verdicts: E_verdicts.txt (E and Vampire; "none" where the engine gave none).
; E and Vampire: Unsatisfiable.
!(law distinct-objects-unequal (refutes "do_eq" 20))
!(law numbers-unequal (refutes "num_eq" 20))
!(law distinct-object-values (refutes "do_func" 40))
!(law distinct-predicate-pairs (refutes "distinct_pred2" 40))
; Vampire: Unsatisfiable (E gives no status).
!(law distinct-predicate-same (refutes "distinct_pred" 20))
; Vampire: Unsatisfiable (E: Satisfiable; E does not use the distinctness of
; "a" and "b" against X = "a").
!(law distinct-objects-collapse (refutes "do_collapse" 40))
; No engine status (numbers and $i mixed); unsatisfiable as 1 != 2.
!(law numbers-collapse (refutes "num_collapse" 40))
; E: Unsatisfiable: +1 and 1 are one number.
!(law number-value (refutes "num_plus_same" 20))
; No engine status for $distinct in a clause; a, b, c pairwise unequal make
; ~$distinct(a,b,c) false, so q follows, against ~q.
!(law distinct-predicate-negative (refutes "distinct_negative" 60))
; Satisfiable twins: E and Vampire: Satisfiable (do_neq, do_same,
; distinct_sat); no engine status, satisfiable by reading (num_same,
; object_number_sat).
!(law distinct-objects-unequal-twin (never-refutes "do_neq" 20))
!(law distinct-objects-equal-twin (never-refutes "do_same" 20))
!(law numbers-equal-twin (never-refutes "num_same" 20))
!(law distinct-predicate-twin (never-refutes "distinct_sat" 20))
!(law object-and-number-twin (never-refutes "object_number_sat" 20))
; The disequation is added once per pair, and only for the constants a problem holds.
!(law disequations-added
   (let $clauses (gct:clauses (path "do_neq"))
     (== $clauses (((neg (eq (tptp-distinct "a") (tptp-distinct "b"))))
                   ((neg (eq (tptp-distinct "a") (tptp-distinct "b"))))))))
; A rational or real number is refused by name: equality by value is not read.
!(law rational-refused
   (== (gct:clauses (path "rational")) (Refused (UninterpretedNumber rational "1/2"))))
!(law rational-not-proved
   (== (gct:prove (path "rational") lightest 20) (Refused (UninterpretedNumber rational "1/2"))))

; ------------------------------------------------------------ NUL byte --
; A source holding a NUL byte is refused by the same name in every lane.
!(law nul-refused
   (case (gct:clauses (path "nul"))
     (((NoProblem (TPTP:IncludeLoadFaultV1 (TPTP:IncludeSourceReadFaultV1 $p
          (TPTP:SourceTextRefusedV1 (TPTP:FileSource $q) (NulByteAt 19)))))
        True)
      ($other False))))
