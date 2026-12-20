; Laws of TPTP names and of $true and $false, read by given_clause_tptp.metta.
; Each problem in tests/atp/tptp_names carries E's verdict (E 3.x --auto,
; E_verdicts.txt there); the prover must never refute a satisfiable problem
; and must refute these unsatisfiable ones.  Each law prints one (pass NAME)
; or (fail NAME); the gate counts passes.

!(import! &self ../../examples/atp/given_clause_tptp.metta)

(= (law $name $holds)
   (if $holds (println! (pass $name)) (println! (fail $name))))

(= (path $name) (str:concat "tests/atp/tptp_names/" (str:concat $name ".p")))
(= (refutation-result $verdict)
   (case $verdict (((refuted $steps) True) ($other False))))
(= (refutes $name $fuel)
   (refutation-result (gct:prove (path $name) lightest $fuel)))

; Every satisfiable fixture here saturates within its budget. A refusal
; or an incomplete search is a different observation.
(= (saturates-file $name $fuel) (== (gct:prove (path $name) lightest $fuel) saturated))
(= (saturates $clauses $fuel)
   (case $clauses
     (((NoProblem $why) False)
      ((Refused $why) False)
      ($input (== (gc:prove lightest $input $fuel) saturated)))))

; Inspect spellings and search the very same clauses from one reading.
(= (nth $i $items) (let ($first $rest) (decons-atom $items) (if (== $i 0) $first (nth (- $i 1) $rest))))
(= (spelling $symbol) (str:symbol->string $symbol))
(= (argument-spelling $clauses $i)
   (let $clause (nth $i $clauses)
     (let ($sign $atom) (nth 0 $clause)
       (spelling (nth 1 $atom)))))

; ---------------------------------------- names with MeTTa's delimiters --
; E: Satisfiable.  The two names differ, and the prover does not identify them.
!(let $clauses (gct:clauses (path "semicolon"))
   (let $_spelled (law semicolon-kept (== (argument-spelling $clauses 0) "tptp-quoted:x;1"))
     (law semicolon-distinct (saturates $clauses 20))))
!(let $clauses (gct:clauses (path "space"))
   (let $_spelled (law space-kept (== (argument-spelling $clauses 1) "tptp-quoted:a c"))
     (law space-distinct (saturates $clauses 20))))
!(let $clauses (gct:clauses (path "parenthesis"))
   (let $_spelled (law parenthesis-kept (== (argument-spelling $clauses 0) "tptp-quoted:f(b)"))
     (law parenthesis-distinct (saturates $clauses 20))))
!(let $clauses (gct:clauses (path "double_quote"))
   (let $_spelled (law double-quote-kept (== (argument-spelling $clauses 1) "tptp-quoted:x\"2"))
     (law double-quote-distinct (saturates $clauses 20))))
!(let $clauses (gct:clauses (path "delimiters"))
   (let $_spelled (law delimiters-kept (== (argument-spelling $clauses 5) "tptp-quoted: "))
     (law delimiters-distinct (saturates $clauses 40))))
; E: Unsatisfiable.  The same name twice is one name.
!(law semicolon-same (refutes "semicolon_same" 20))
!(law quoted-lower-same
   (let $clauses (gct:clauses (path "quoted_lower_same"))
     (and (== (argument-spelling $clauses 0) "tptp-lower:abc")
          (refutation-result (gc:prove lightest $clauses 20)))))
; Very long quoted names (4,000 letters, a space and a digit): E: Satisfiable
; when they differ in the last character, Unsatisfiable when they are the same.
!(let $clauses (gct:clauses (path "long"))
   (let $_spelled (law long-kept (== (str:byte-length (argument-spelling $clauses 0)) 4014))
     (law long-distinct (saturates $clauses 20))))
!(law long-same (refutes "long_same" 20))

; -------------------------------------------- names that MeTTa defines --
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
(= (undefined-heads $clauses)
   (let $hs (clause-heads $clauses)
     (== (collapse (let (Head $s $n) (superpose $hs)
                     (if (== $s eq) (empty) (if (defined $s $n) $s (empty)))))
         ())))
; E: Satisfiable.  p(records(a)) and ~p(a): records is a function of lib_tptp
; under the old prefix; here it stays a name and nothing is evaluated.
(= (first-term $clauses)
   (let ($sign $atom) (nth 0 (nth 0 $clauses))
     (nth 1 $atom)))
!(let* (($named (gct:clauses (path "library_names")))
        ($more (gct:clauses (path "library_names_more")))
        ($keywords (gct:clauses (path "keywords")))
        ($term (first-term $named))
        ($_spelled (law library-name-kept
                    (and (== (spelling (car-atom $term)) "tptp-lower:records")
                         (== (size-atom $term) 2))))
        ($_named (law library-names-distinct (saturates $named 20)))
        ($_more (law library-names-more (saturates $more 40)))
        ($_keywords (law keywords (saturates $keywords 40))))
   (law names-not-defined
     (and (undefined-heads $named)
          (and (undefined-heads $more) (undefined-heads $keywords)))))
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
!(let $clauses (gct:clauses (path "false"))
   (let $_empty (law false-is-the-empty-clause (== $clauses (())))
     (law false-clause
       (refutation-result (gc:prove lightest $clauses 5)))))
!(law not-true-clause (refutes "not_true" 5))
!(law p-or-false (refutes "p_or_false" 20))
!(law not-true-or-p (refutes "not_true_or_p" 20))
; E: Satisfiable: a clause with $true or ~$false is true and is left out.
!(let $clauses (gct:clauses (path "true_or_p"))
   (let $_omitted (law true-clause-left-out (== (size-atom $clauses) 1))
     (law true-or-p (saturates $clauses 20))))
!(law not-false-or-p (saturates-file "not_false_or_p" 20))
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
!(law distinct-objects-equal-twin (saturates-file "do_same" 20))
!(law numbers-equal-twin (saturates-file "num_same" 20))
!(law distinct-predicate-twin (saturates-file "distinct_sat" 20))
!(law object-and-number-twin (saturates-file "object_number_sat" 20))
; The disequation is added once per pair, and only for the constants a problem holds.
!(let $clauses (gct:clauses (path "do_neq"))
   (let $_twin (law distinct-objects-unequal-twin (saturates $clauses 20))
     (law disequations-added
       (== $clauses (((neg (eq (tptp-distinct "a") (tptp-distinct "b"))))
                     ((neg (eq (tptp-distinct "a") (tptp-distinct "b")))))))))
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
