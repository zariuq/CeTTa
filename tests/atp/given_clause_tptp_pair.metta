; Laws of the two procedures that read a TPTP problem into the prover's
; form: the optimized one of given_clause_tptp.metta (one equation per
; constructor) and the one derived from the resolution input's language
; definition (given_clause_tptp_derived.metta).  On every problem they give
; the same clauses up to the names of variables, and every term the language
; does not admit both refuse.  Each law prints one (pass NAME) or (fail NAME).

!(import! &self ../../examples/atp/given_clause_tptp.metta)
!(import! &self ../../examples/atp/given_clause_tptp_derived.metta)

(= (law $name $holds)
   (if $holds (println! (pass $name)) (println! (fail $name))))

; The two converters share the same TPTP reader. Read and clausify once,
; then compare the direct equations with the independent language fold.
(= (agree $file)
   (let $problem (gct:problem $file TPTP:NoLibraryRoot)
     (let (fo-resolution:problem $source $clauses) $problem
       (let $optimized (gct:interpreted (gct:clause-list $clauses))
         (let $derived (gctd:problem-clauses $problem)
           (if (== (get-metatype $optimized) Expression)
               (if (== $optimized ()) False
                   (if (== (car-atom $optimized) Refused) False (=alpha $optimized $derived)))
               False))))))

!(law pair-superposition (agree "tests/atp/problems/superposition_unit.p"))
!(law pair-renaming (agree "tests/atp/problems/renaming_two_steps.p"))
!(law pair-factoring (agree "tests/atp/problems/factoring_two_clauses.p"))
!(law pair-merging (agree "tests/atp/problems/merging_ground_four.p"))
!(law pair-transitivity (agree "tests/atp/problems/equality_transitivity.p"))
!(law pair-satisfiable (agree "tests/atp/problems/renaming_two_steps_satisfiable.p"))
!(law pair-fof (agree "tests/langdef/tptp/resolution_clausification_v1/syllogism.p"))

; Quoted names with MeTTa's delimiters, names lib_tptp defines, MeTTa's own
; keywords, numbers and quoted digits, distinct objects, defined symbols:
; $true and $false, read by each procedure with its own code.
(= (names $name) (str:concat "tests/atp/tptp_names/" (str:concat $name ".p")))
!(law pair-quoted-semicolon (agree (names "semicolon")))
!(law pair-quoted-space (agree (names "space")))
!(law pair-quoted-parenthesis (agree (names "parenthesis")))
!(law pair-quoted-double-quote (agree (names "double_quote")))
!(law pair-quoted-delimiters (agree (names "delimiters")))
!(law pair-quoted-long (agree (names "long")))
!(law pair-quoted-lower (agree (names "quoted_lower_same")))
!(law pair-library-names (agree (names "library_names_more")))
!(law pair-keywords (agree (names "keywords")))
!(law pair-numbers (agree (names "number_as_name")))
!(law pair-distinct-objects (agree (names "distinct_objects")))
!(law pair-false (agree (names "false")))
!(law pair-p-or-false (agree (names "p_or_false")))
!(law pair-not-true-or-p (agree (names "not_true_or_p")))
!(law pair-true-or-p (agree (names "true_or_p")))
!(law pair-not-false-or-p (agree (names "not_false_or_p")))
!(law pair-fof-true (agree (names "fof_true_implies")))
!(law pair-objects-unequal (agree (names "do_eq")))
!(law pair-numbers-unequal (agree (names "num_eq")))
!(law pair-object-values (agree (names "do_func")))
!(law pair-distinct-same (agree (names "distinct_pred")))
!(law pair-distinct-fof (agree (names "distinct_pred2")))
!(law pair-distinct-negative (agree (names "distinct_negative")))
!(law pair-objects-collapse (agree (names "do_collapse")))
!(law pair-numbers-collapse (agree (names "num_collapse")))
!(law pair-number-value (agree (names "num_plus_same")))
!(law pair-objects-unequal-twin (agree (names "do_neq")))
!(law pair-object-and-number (agree (names "object_number_sat")))
; Equal failures alone do not identify the expected refusal. These two
; cases exercise the complete file route on both sides.
(= (rejects-number $answer)
   (== $answer (Refused (UninterpretedNumber rational "1/2"))))
!(law pair-rational-refused
   (and (rejects-number (gct:clauses (names "rational")))
        (rejects-number (gctd:clauses (names "rational")))))
(= (rejects-nul $answer)
   (case $answer
     (((NoProblem (TPTP:IncludeLoadFaultV1 (TPTP:IncludeSourceReadFaultV1 $p
          (TPTP:SourceTextRefusedV1 (TPTP:FileSource $q) (NulByteAt 19))))) True)
      ($other False))))
!(law pair-nul-refused
   (and (rejects-nul (gct:clauses (names "nul")))
        (rejects-nul (gctd:clauses (names "nul")))))
; The derived procedure's names, against spellings this file writes itself.
(= (first-argument $clauses)
   (let ($clause $rest) (decons-atom $clauses)
     (let (($sign $atom) $more) (decons-atom $clause)
       (let ($head $arguments) (decons-atom $atom)
         (let ($argument $others) (decons-atom $arguments) $argument)))))
!(law derived-quoted-name-whole
   (let $clauses (gctd:clauses (names "semicolon"))
     (== (str:symbol->string (first-argument $clauses)) "tptp-quoted:x;1")))
!(law derived-number-is-data
   (let $clauses (gctd:clauses (names "number_as_name"))
     (let ($first $second) $clauses
       (== (first-argument ($second)) (tptp-number "1")))))

; A pair law that can fail: clauses differing in one sign are not equal.
!(law pair-sign-matters
   (let $derived (gctd:clauses "tests/atp/problems/superposition_unit.p")
     (if (=alpha $derived (((pos (eq (tptp-lower:f $x) (tptp-lower:g $x)))) ((pos (tptp-lower:q (tptp-lower:g tptp-lower:a)))) ((pos (tptp-lower:q (tptp-lower:f tptp-lower:a))))))
         False True)))

; ------------------------------------------------- refusals of both --
(= (both-refuse $problem)
   (let $optimized (gct:problem-clauses $problem)
     (let $derived (gctd:problem-clauses $problem)
       (and (refused $optimized) (refused $derived)))))
(= (refused (Refused $why)) True)
(= (both-accept $problem)
   (let $optimized (gct:problem-clauses $problem)
     (let $derived (gctd:problem-clauses $problem)
       (if (== (get-metatype $optimized) Expression) (=alpha $optimized $derived) False))))

(= (digest) (fo-resolution:source-digest "d"))
(= (occurrence) (fo-resolution:occurrence (fo-resolution:source-digest "d") 0))
(= (name) (fo-resolution:formula-name-integer "1"))
(= (role) (fo-resolution:role "axiom"))
(= (symbol $text) (fo-resolution:symbol-name (fo-resolution:symbol-lower) $text))
(= (variable $text)
   (fo-resolution:term-variable
     (fo-resolution:variable-id (occurrence) (fo-resolution:variable-name $text))))
(= (one-literal $literal)
   (fo-resolution:problem (digest)
     (fo-resolution:clauses-cons
       (fo-resolution:clause (occurrence) (name) (role)
         (fo-resolution:literals-cons $literal (fo-resolution:literals-nil)))
       (fo-resolution:clauses-nil))))
(= (p-of $term)
   (fo-resolution:atom-predicate (symbol "p")
     (fo-resolution:terms-cons $term (fo-resolution:terms-nil))))

; Built in the program, the well-formed problem is read alike by both.
!(law both-read-a-term (both-accept (one-literal (fo-resolution:literal-positive (p-of (variable "X"))))))
!(law both-read-a-term-alike
   (let $derived (gctd:problem-clauses (one-literal (fo-resolution:literal-negative (p-of (variable "X")))))
     (=alpha $derived (((neg (tptp-lower:p $v)))))))
; A constructor the language lacks.
!(law refuse-unknown-constructor
   (both-refuse (one-literal (fo-resolution:literal-positive (p-of (fo-resolution:term-bogus "a"))))))
; A constructor with a field too many.
!(law refuse-arity
   (both-refuse (one-literal (fo-resolution:literal-positive (p-of (variable "X")) extra))))
; A literal where a term belongs.
!(law refuse-sort
   (both-refuse (one-literal (fo-resolution:literal-positive
     (p-of (fo-resolution:literal-negative (p-of (variable "X"))))))))
; An integer where a string belongs.
!(law refuse-carrier
   (both-refuse (one-literal (fo-resolution:literal-positive
     (fo-resolution:atom-predicate (fo-resolution:symbol-name (fo-resolution:symbol-lower) 7)
       (fo-resolution:terms-nil))))))
; A value of another sort at the root.
!(law refuse-root (both-refuse (fo-resolution:clauses-nil)))

; An integer is its value: a term built with the lexeme +1 (lib_tptp's
; reader already writes 1) is the number 1 to both procedures, and no
; disequation separates it from 1.
(= (number-literal $sign $lexeme)
   ($sign (p-of (fo-resolution:term-number (fo-resolution:number-integer) $lexeme))))
(= (two-literals $l1 $l2)
   (fo-resolution:problem (digest)
     (fo-resolution:clauses-cons
       (fo-resolution:clause (occurrence) (name) (role)
         (fo-resolution:literals-cons $l1 (fo-resolution:literals-nil)))
       (fo-resolution:clauses-cons
         (fo-resolution:clause (occurrence) (name) (role)
           (fo-resolution:literals-cons $l2 (fo-resolution:literals-nil)))
         (fo-resolution:clauses-nil)))))
(= (plus-one-problem)
   (two-literals (number-literal fo-resolution:literal-positive "+1")
                 (number-literal fo-resolution:literal-negative "1")))
!(law both-read-integer-values
   (let $optimized (gct:problem-clauses (plus-one-problem))
     (let $derived (gctd:problem-clauses (plus-one-problem))
       (and (== $optimized (((pos (tptp-lower:p (tptp-number "1")))) ((neg (tptp-lower:p (tptp-number "1"))))))
            (== $derived $optimized)))))

; ------------------------------------------- the algebra is total --
; Each constructor of the definition has one image, and each image names a
; constructor of the definition.
(= (labels-with-images)
   (collapse (match &self (gctd:constructor $label $sort $sorts)
                    (let $images (collapse (match &self (gctd:image $label $t) $t))
                      (size-atom $images)))))
!(law images-cover-constructors
   (let $counts (labels-with-images)
     (and (== (size-atom $counts) 35)
          (== (collapse (let $c (superpose $counts) (if (== $c 1) (empty) $c))) ()))))
!(law images-name-constructors
   (== (collapse (match &self (gctd:image $label $t)
                        (let $rows (collapse (match &self (gctd:constructor $label $s $f) $s))
                          (if (== (size-atom $rows) 1) (empty) $label))))
       ()))
; The definition's rows are the resolution input's, not the trace language's.
!(law rows-are-the-input-language
   (== (collapse (match &self (gctd:constructor fo-proof:step $s $f) $s)) ()))
