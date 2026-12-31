; Files of Lean's declarations, checked by the program that is computed from the definition of Lean's
; logic. Nothing else says that a declaration holds. Run it in its own directory, with the file of the
; program as its argument.
;
; In files are conversion.ndjson, axioms.ndjson, programs.ndjson, functions.ndjson, universes.ndjson,
; recursors.ndjson, casts.ndjson, disproofs.ndjson and hidden.ndjson, which are what Lean 4.38 exports of
; Conversion.lean, Axioms.lean, Programs.lean, Functions.lean, Universes.lean, Recursors.lean, Casts.lean,
; Disproofs.lean and Hidden.lean. SingleField.lean supplies single-field.ndjson, and
; recursors-older.ndjson, which is what Lean 4.37 exports of Recursors.lean, in the format 3.1.
; files/fibers.ndjson is the export of Fibers.lean for same, reduced, ignored, proofs and other.
; files/arithmetic.ndjson and files/matrix.ndjson are exports of Arithmetic.lean and Matrix.lean in which
; the theorems of the library are axioms, so that they need no proofs. The other files are written by hand;
; those of ../statements and ../axioms are described there. Lean accepts the right files and refuses the
; wrong ones, except where a test says that Lean does something else.
!(import! &self fs)
!(import! &self str)
!(import! &self system)
!(import! &self "../../../lib/lean_session.metta")
!(import! &self "../../../lib/lean_axioms.metta")
!(import! &self "../statements/changes.metta")
!(bind! &definition (new-state ""))
!(let* (((cons $argument $_more) (system:args)) ($path (str:concat $argument "")) ($text (checker:definition $path)))
   (change-state! &definition $text))
(= (definition) (get-state &definition))
(= (lines $name) (let $path (str:concat $name ".ndjson") (fs:read-lines $path)))

; What is said of a file: (Stated N) if all its N declarations are admitted; (Invalid LINE reader) or
; (Invalid LINE kernel) if the reader or the program refuses the one at LINE; (Invalid LINE false) if the
; program has shown that everything follows from its type; (Invalid LINE open) if
; it has a variable or a level that nothing binds. Two others are no verdicts: (Undecided LINE)
; says that no proof was found there, and not shown either that there is none, and (Limit LINE NAME)
; that a limit was met.
(= (said $lines) (let $definition (definition) (said-by Session $definition $lines)))
(= (said-by $to $definition $lines)
   (let (Checked $verdict $_asked $_computed $_axioms $_aside)
        (lean-session:check-by $to $definition (Lines $lines))
     (in-short $verdict)))
(= (in-short $verdict)
   (case $verdict
     (((Invalid $_n $line (NotAdmitted $_sentence)) (Invalid $line kernel))
      ((Invalid $_n $line (NotClosed $_sentence)) (Invalid $line open))
      ((Invalid $_n $line (Disproved $_sentence)) (Invalid $line false))
      ((Invalid $_n $line (TypeMismatch $_sentence)) (Invalid $line mismatch))
      ((Invalid $_n $line $_why) (Invalid $line reader))
      ((Undecided $_n $line (NoProof $_sentence $_end)) (Undecided $line))
      ((Undecided $_n $line (Limit $_sentence $name)) (Limit $line $name))
      ($_ $verdict))))
(= (with $lines $changes) (let $new (changed $lines $changes) (said $new)))

; ---- Whole files.
!(test (let $lines (lines "../statements/files/identity") (said $lines)) (Stated 3))
!(test (let $lines (lines "../statements/files/small") (said $lines)) (Stated 3))
!(test (let $lines (lines "../statements/files/records") (said $lines)) (Stated 17))
!(test (let $lines (lines "../statements/files/nested") (said $lines)) (Stated 11))

; ---- The rules by which two terms are the same. Each theorem of the file conversion needs one of
; them, and before it stands a proposition with the same hypotheses that this rule does not prove. A
; row is (RULE LINE OTHER INFERENCES), with the line of the theorem, the term of this proposition, and
; the inferences that the definition has for the rule.
(= (conversions) (
   ("a function at an argument" 45 15 ("NearRedex" "ExposeBeta"))
   ("a definition and its value" 74 39 ("Stepped" "FunctionConstant" "ExposeDefinition"))
   ("a local definition" 95 56 ("NearLet" "ExposeLet"))
   ("a function and the function that applies it" 122 77 ("AtProduct"))
   ("a recursor at a constructor" 174 115 ("ShownByHead" "SeenByHead" "ReduceRecursion"))
   ("a projection of a constructor" 254 174 ("ArgumentLast"))
   ("a value of a structure and its parts" 298 210 ("AtConstructor"))
   ("two values of a type with one value" 342 243 ("AtUnits"))
   ("two proofs of a proposition" 369 265 ("AtProposition" "CommonTypedPrefix" "MatchedProof"))
   ("the recursor of equality at x = x" 487 346 ("ShownByK"))
   ("a function on a quotient at a class" 599 449 ("NearLift"))
   ("max u v and max v u" 625 478 ("WithinFirst"))))
!(test (let $lines (lines "files/conversion") (said $lines)) (Stated 36))
(= (each-rule $lines $how)
   (let* (($table (conversions)) (($rule $line $other $inferences) (superpose $table))
          (($verdict $should) ($how $lines $line $other $inferences)))
     (if (== $verdict $should) right ($rule $verdict))))
; A failed search is insufficient. Every changed statement must be refused.
(= (with-another-statement $lines $line $other $_inferences)
   (let $verdict (with $lines (($line "thm" "type" $other))) ($verdict (Invalid $line kernel))))
!(test (let $lines (lines "files/conversion") (tally (collapse (each-rule $lines with-another-statement))))
       (12 (("a recursor at a constructor" (Invalid 174 mismatch)))))
; An opaque constant is not its value.
(= (opaque-itself)
   "{\"opaque\":{\"all\":[15],\"isUnsafe\":false,\"levelParams\":[],\"name\":15,\"type\":28,\"value\":30}}")
!(test (let* (($lines (lines "files/conversion")) ($new (with-text $lines 51 (opaque-itself)))) (said $new))
       (Invalid 74 kernel))
; It is the definition that decides. If the inferences are taken out of it, then the theorem has no
; proof, and the other theorems are admitted; only a function at an argument stands in one of them too.
!(import! &self "../../proof_checkers/change.metta")
(= (without-the-inferences $lines $line $_other $inferences)
   (let* (($definition (definition)) ($less (without-inferences $definition $inferences))
          ($verdict (said-by Session $less $lines)))
     ($verdict (Invalid $line kernel))))
(= (without-the-theorem $lines $line $_other $inferences)
   (let* (($n (- $line 1)) ($others (without $lines $n)) ($definition (definition))
          ($less (without-inferences $definition $inferences)) ($verdict (said-by Session $less $others)))
     ($verdict (Stated 35))))
!(test (let $lines (lines "files/conversion") (tally (collapse (each-rule $lines without-the-inferences))))
       (12 (("a recursor at a constructor" (Undecided 174)))))
!(test (let $lines (lines "files/conversion") (tally (collapse (each-rule $lines without-the-theorem))))
       (12 (("a function at an argument" (Invalid 121 kernel)))))
; The comparison through fields may itself expose a redex or a definition.
; Removing just the ordinary route leaves the first two conversions intact.
; The later eta proof still needs the ordinary reduction under a binder.
(= (conversions-without $rules)
   (let* (($lines (lines "files/conversion")) ($less (without-inferences (definition) $rules)))
     (said-by Session $less $lines)))
!(test (conversions-without ("NearRedex")) (Invalid 122 kernel))
!(test (conversions-without ("Stepped" "FunctionConstant")) (Stated 36))
!(test (conversions-without ("ExposeBeta" "ExposeDefinition")) (Stated 36))
; The closed computation supplies a third derivation. It needs the
; authorized equation just as the other two routes do.
(= (closed-recursor $also)
   (let* (($lines (lines "files/conversion"))
          ($rules (union-atom ("ShownByHead" "SeenByHead") $also))
          ($less (without-inferences (definition) $rules)))
     (said-by Session $less $lines)))
!(test (closed-recursor ()) (Stated 36))
!(test (closed-recursor ("EquationStart")) (Undecided 174))
; The changed recursor theorem needs the observation of a rigid index.
; Removing it must leave the question open even with the same reader.
!(test (let* (($lines (lines "files/conversion")) ($new (changed $lines ((174 "thm" "type" 115))))
              ($less (without-inferences (definition) ("WitnessIndices"))))
         (said-by Session $less $new))
       (Undecided 174))
; If the inference for theorems does not ask whether the proof proves the statement, then a theorem
; with another statement is admitted.
(= (without-the-proof (inferences $definition))
   (let* (($end "--- (admitted $p (\"Says\" $T (\"Proved\" $v)))")
          ($premise (str:concat "(equal $v $v $T) " $end))
          ((cons $before (cons $after ())) (str:split $premise $definition)))
     (inferences (str:join $end ($before $after)))))
(= (without-the-proof (typed $body $table))
   (proof-test:change (typed $body $table) "Theorem"
     "(@ (first-call (scope. (Local_call_equal (@apply $context scope) (@apply $v scope) (@apply $v scope) (@apply $T scope))) $resume))"
     "$resume"))
!(test (let $lines (lines "files/theorems") (with $lines ((14 "thm" "type" 1)))) (Invalid 14 kernel))
!(test (let* (($lines (lines "files/theorems")) ($new (changed $lines ((14 "thm" "type" 1))))
              ($definition (definition)) ($weaker (without-the-proof $definition)))
         (said-by Session $weaker $new))
       (Stated 3))

; ---- An axiom. The file axioms has the three of Lean's library, each with something that follows from
; it, and one more. Under the name of one of the three nothing else may be said. Lean does not ask
; this: it accepts the files with propext, and refuses the other two only for what follows there.
!(test (let $lines (lines "files/axioms") (said $lines)) (Stated 14))
; Even one unused parameter changes the interface of the axiom.
!(test (let $lines (lines "files/axioms") (with $lines ((119 "axiom" "levelParams" (And 17)))))
       (Invalid 119 kernel))
!(test (let $lines (lines "files/axioms") (with $lines ((159 "axiom" "levelParams" (And 17)))))
       (Invalid 159 kernel))
!(test (let $lines (lines "files/axioms") (with $lines ((248 "axiom" "levelParams" (And 17)))))
       (Invalid 248 kernel))
; Move the level 1 in front of Eq, and give Eq a parameter it never uses.
; Its instance at Prop is unchanged.
!(test (let* (($lines (lines "files/axioms")) ($one (index-atom $lines 110))
              ($early (with-text (twice $lines 69) 70 $one)) ($moved (without $early 111)))
         (with $moved ((72 "sort" 3))))
       (Invalid 119 kernel))
; State choice at a single universe, with the original level binder still present.
!(test (let* (($lines (lines "files/axioms")) ($choice (index-atom $lines 158))
              ($later (with-text (twice (without $lines 158) 165) 166 $choice)))
         (with $later ((166 "axiom" "type" 120))))
       (Invalid 166 kernel))
; The family and its named constructor are both part of the library interface.
!(test (let $lines (lines "files/axioms") (with $lines ((8 "str" "str" "other")))) (Invalid 119 kernel))
!(test (let $lines (lines "files/axioms") (with $lines ((135 "str" "str" "other")))) (Invalid 159 kernel))
!(test (let $lines (lines "files/axioms") (with $lines ((2 "str" "str" "LikeIff")))) (Invalid 119 kernel))
!(test (let $lines (lines "files/axioms") (with $lines ((67 "str" "str" "LikeEq")))) (Invalid 119 kernel))
!(test (let $lines (lines "files/axioms") (with $lines ((133 "str" "str" "Inhabited")))) (Invalid 159 kernel))
; Equality needs the reflexivity statement. Its constructor can have another name.
!(test (let $lines (lines "files/axioms") (with $lines ((75 "str" "str" "other")))) (Stated 14))
; A declaration is visible in the calculus and in the dependency reader exactly when admitted.
(= (visibility $profile $changes)
   (let* ((true (lean-session:use-policy $profile))
          ($lines (changed (lines "files/axioms") $changes))
          ((Checked $verdict $_asked $_computed (axioms $names) $_aside)
           (lean-session:check-by (Axioms Session) (definition) (Lines $lines)))
          ($s (get-state &checker:session))
          ((cons $_operation (cons $end $_entry)) (tcalc:ask $s said (issued (of in 22))))
          ($rests (axioms:of "propext"))
          (true (lean-session:use-policy "open")))
     ((in-short $verdict) $names $end $rests)))
!(test (visibility "standard" ())
       ((Declined 13 282 (AxiomPolicy "Axioms.one_more")) ("propext" "Classical.choice" "Quot.sound")
        answered (Rests "propext" ("propext"))))
!(test (visibility "sealed" ()) ((Declined 2 119 (AxiomPolicy "propext")) () refused (NotDeclared "propext")))
!(test (visibility "open" ((115 "app" "arg" 9))) ((Invalid 119 kernel) () refused (NotDeclared "propext")))
!(test (visibility "standard" ((119 "axiom" "levelParams" (And 17))))
       ((Invalid 119 kernel) () refused (NotDeclared "propext")))
; Formation precedes a policy decline.
!(test (let* ((true (lean-session:use-policy "standard")) ($lines (lines "files/theorems"))
              ($bad (with-text $lines 3 "{\"bvar\":0,\"ie\":0}")) ($answer (said $bad))
              (true (lean-session:use-policy "open"))) $answer)
       (Invalid 4 open))
; P = P in the place of P = Q.
!(test (let $lines (lines "files/axioms") (with $lines ((115 "app" "arg" 9)))) (Invalid 119 kernel))
; The axiom as it is, for an Iff P Q whose second part is Q and not Q -> P: then False = True follows.
!(test (let $lines (lines "files/axioms")
         (with $lines ((23 "forallE" "type" 3) (47 "forallE" "type" 9) (60 "lam" "type" 5))))
       (Invalid 119 kernel))
; Every type has an element, whether it is empty or not.
!(test (let $lines (lines "files/axioms") (with $lines ((158 "forallE" "body" 16)))) (Invalid 159 kernel))
; The classes of a and b are equal if there is a proposition, and not if R a b holds.
!(test (let $lines (lines "files/axioms") (with $lines ((243 "forallE" "type" 0)))) (Invalid 248 kernel))
; Each name has its own statement. What choice says, under the name propext and under Quot.sound:
(= (named $lines $names) (let $new (foldl-atom $names $lines $l $name (one-named $l $name)) (said $new)))
(= (one-named $lines ($at $n $parent $last))
   (let $text (format-args "{\"in\":{},\"str\":{\"pre\":{},\"str\":\"{}\"}}" ($n $parent $last))
     (with-text $lines $at $text)))
!(test (let $lines (lines "files/axioms") (named $lines ((110 22 0 "mine") (156 33 0 "propext"))))
       (Invalid 159 kernel))
!(test (let $lines (lines "files/axioms") (named $lines ((155 32 0 "Quot") (156 33 32 "sound"))))
       (Invalid 159 kernel))
; What propext says, under the name Quot.sound, and what Quot.sound says, under the name propext.
!(test (let $lines (lines "files/axioms") (named $lines ((88 21 0 "Quot") (110 22 21 "sound"))))
       (Invalid 119 kernel))
!(test (let $lines (lines "files/axioms") (named $lines ((110 22 0 "mine") (234 46 0 "propext"))))
       (Invalid 248 kernel))
; Under another name each of them is admitted as an axiom of the file.
!(test (let* (($lines (lines "files/axioms")) ($name "{\"in\":22,\"str\":{\"pre\":0,\"str\":\"mine\"}}")
              ($new (with-text $lines 110 $name)))
         (with $new ((115 "app" "arg" 9))))
       (Stated 14))

; ---- A declaration is asked with what was admitted before it. The file theorems has a proposition P
; and two proofs of P -> P: the first theorem has one of its own, and the second one cites the first.
; If it cites itself, or if the two cite each other, then nothing is wrong with them but the order: each
; would be proved if it were published before it is asked. The reader refuses such a file.
!(test (let $lines (lines "files/theorems") (said $lines)) (Stated 3))
!(test (let $lines (lines "files/theorems") (with $lines ((14 "thm" "value" 3)))) (Invalid 14 reader))
!(test (let $lines (lines "files/theorems") (with $lines ((13 "thm" "value" 3)))) (Invalid 13 reader))
; The second theorem before the first: Lean accepts this file, because it sorts the declarations.
!(test (let* (($lines (lines "files/theorems")) ($new (exchanged $lines 13))) (said $new)) (Invalid 13 reader))
; The session does not rely on the reader. Here it hears of another constant than the file has, so that the
; second theorem cites itself; or it does not hear of the first theorem.
(= (statement:tell (Hears $constant $other) $sentence)
   (case $sentence
     (((terms $table $n $entries)
       (let $heard (put-for $constant $other $entries) (statement:tell Session (terms $table $n $heard))))
      ($_ (statement:tell Session $sentence)))))
(= (put-for $old $new $x)
   (if (== $x $old) $new
       (case $x
         (((cons $first $more)
           (let* (($one (put-for $old $new $first)) ($rest (put-for $old $new $more))) (cons $one $rest)))
          ($_ $x)))))
(= (statement:tell (Misses $constant) $sentence)
   (case $sentence
     (((publish $c $_statement) (if (== $c $constant) true (statement:tell Session $sentence)))
      ($_ (statement:tell Session $sentence)))))
(= (theorems-by $to)
   (let* (($lines (lines "files/theorems")) ($definition (definition))) (said-by $to $definition $lines)))
!(test (theorems-by (Hears (of in 2) (of in 3))) (Invalid 14 kernel))
!(test (theorems-by (Misses (of in 2))) (Invalid 14 kernel))
!(test (theorems-by (Hears (of in 3) (of in 2))) (Stated 3))

; ---- One line of the file identity, or one value of the file records, is another one. These are the
; rows of the two tables that the reader lets through: the kernel does not admit the file, or it does.
; It may be a later declaration than the one with the change that has no proof, because it cites this
; one. The number of the questions that are left undecided is said too.
!(bind! &undecided (new-state 0))
(= (as-said $who $n $stated $verdict)
   (case $verdict
     (((Stated $stated) (== $who nobody))
      ((Invalid $m kernel) (and (== $who kernel) (<= $n $m)))
      ((Invalid $m open) (and (== $who kernel) (<= $n $m)))
      ((Undecided $m)
       (let $_ (change-state! &undecided (+ 1 (get-state &undecided))) (and (== $who kernel) (<= $n $m))))
      ($_ false))))
(= (left-undecided) (let* (($n (get-state &undecided)) ($_ (change-state! &undecided 0))) $n))
(= (unlike-the-lines $lines $table)
   (let* (((cons $row (cons $by (cons $what (cons $text ())))) (superpose $table))
          ($who (str:string->symbol $by)))
     (if (is-member $who (reader later)) (empty)
         (let* (($n (str:string->number $row)) ($new (with-text $lines $n $text)) ($verdict (said $new)))
           (if (as-said $who $n 3 $verdict) right ($n $what $verdict))))))
!(test (let* (($texts (fs:read-lines "../statements/files/lines.tsv")) ($table (rows $texts))
              ($lines (lines "../statements/files/identity")))
         (tally (collapse (unlike-the-lines $lines $table))))
       (9 ()))
!(test (left-undecided) 0)
(= (unlike-the-values $lines)
   (let* (($table (values-of-records)) ((cons $n (cons $kind $rows)) (superpose $table))
          ((cons $who $change) (superpose $rows)))
     (if (is-member $who (reader later)) (empty)
         (let* (($changes (at-line $n $kind $change)) ($verdict (with $lines $changes)))
           (if (as-said $who $n 17 $verdict) right ($n $kind $who $change $verdict))))))
!(test (let $lines (lines "../statements/files/records") (tally (collapse (unlike-the-values $lines))))
       (45 ()))
!(test (left-undecided) 0)

; ---- Numbers, texts and arrays of bytes that are written out. Each of the three theorems needs what
; they stand for: that 10^12 is at most 10^12 + 1; the bytes of a text whose characters have one, two,
; three and four of them; the bytes 00 and ff. In the wrong files the two numbers change places, one
; character of the text is another one, or the two bytes change places.
!(test (let $lines (lines "files/numbers") (said $lines)) (Stated 5))
!(test (let $lines (lines "files/numbers") (with $lines ((104 "app" "arg" 83) (105 "app" "arg" 82))))
       (Invalid 110 mismatch))
!(test (let $lines (lines "../statements/files/literals") (said $lines)) (Stated 13))
(= (with-the-text $text)
   (let $lines (lines "../statements/files/literals") (with $lines ((213 "strVal" $text)))))
!(test (with-the-text "bé€😀") (Invalid 270 mismatch))
!(test (with-the-text "aè€😀") (Invalid 270 mismatch))
!(test (with-the-text "aé₭😀") (Invalid 270 mismatch))
!(test (with-the-text "aé€😁") (Invalid 270 mismatch))
!(test (let $lines (lines "files/bytes") (said $lines)) (Stated 13))
!(test (let $lines (lines "files/bytes") (with $lines ((217 "natVal" "255") (220 "natVal" "0"))))
       (Invalid 234 mismatch))
!(test (let* (($lines (lines "files/bytes"))
              ($new (changed $lines ((217 "natVal" "255") (220 "natVal" "0"))))
              ($less (without-inferences (definition) ("IndexDomain"))))
         (said-by Session $less $new))
       (Undecided 234))

; ---- A variable without its binder, and a level parameter that the declaration does not name. Such a
; statement is no question for the calculus, and so the file is wrong; no limit was met.
(= (identity-with $changes)
   (let $lines (lines "../statements/files/identity") (with $lines $changes)))
!(test (identity-with ((23 "app" "arg" 1))) (Invalid 24 open))
!(test (identity-with ((14 "def" "levelParams" ()))) (Invalid 14 open))

; ---- Two names are the same only if they are written the same. The file two-names defines a as Prop -> Prop
; and b as Prop, a function of the type a, and one of the type Sort a -> Sort b -> Sort a for all levels a and b.
; In a row are the two names that stand there for a and b. The file is right. It is wrong if the first
; function has the type b, or if the second one ends in Sort b.
(= (alike-names) (
   ("\"str\":{\"pre\":0,\"str\":\"\"}" "\"num\":{\"i\":0,\"pre\":0}")
   ("\"str\":{\"pre\":0,\"str\":\"1\"}" "\"num\":{\"i\":1,\"pre\":0}")
   ("\"str\":{\"pre\":0,\"str\":\"a\"}" "\"str\":{\"pre\":0,\"str\":\"a\\u0000\"}")
   ("\"str\":{\"pre\":0,\"str\":\"a\\u0000b\"}" "\"str\":{\"pre\":0,\"str\":\"a\\u0000c\"}")
   ("\"num\":{\"i\":0,\"pre\":0}" "\"num\":{\"i\":18446744073709551616,\"pre\":0}")
   ("\"num\":{\"i\":18446744073709551616,\"pre\":0}" "\"num\":{\"i\":18446744073709551617,\"pre\":0}")
   ("\"num\":{\"i\":100000000000000000000,\"pre\":0}" "\"num\":{\"i\":100000000000000000001,\"pre\":0}")))
(= (names-line $n $name) (str:join "" ("{\"in\":" $n "," $name "}")))
(= (with-the-names $a $b)
   (let* (($lines (lines "files/two-names")) ($first (names-line "1" $a)) ($second (names-line "2" $b))
          ($one (with-text $lines 2 $first)))
     (with-text $one 3 $second)))
(= (kept-apart $a $b)
   (let* (($lines (with-the-names $a $b)) ($right (said $lines)) ($type (with $lines ((14 "const" "name" 2))))
          ($level (with $lines ((20 "forallE" "body" 7))))
          ($verdicts ($right $type $level)))
     (if (== $verdicts ((Stated 4) (Invalid 15 kernel) (Invalid 25 kernel))) right ($a $b $verdicts))))
!(test (let $names (alike-names)
         (tally (collapse (let ($a $b) (superpose $names) (kept-apart $a $b)))))
       (7 ()))
; With one name for both, the second definition is of a constant that is there already.
!(test (let* (($name "\"str\":{\"pre\":0,\"str\":\"a\"}") ($lines (with-the-names $name $name))) (said $lines))
       (Invalid 11 reader))
; The name without a text and a number is a name like the others: for a level, and for a constant. It is no
; other one: a file that names it where identity is meant, or identity where it is meant, is wrong.
!(test (identity-with ((6 "param" 0) (14 "def" "levelParams" (0)))) (Stated 3))
!(test (identity-with ((6 "param" 0))) (Invalid 14 open))
!(test (identity-with ((14 "def" "all" (0)) (14 "def" "name" 0) (22 "const" "name" 0))) (Stated 3))
!(test (identity-with ((14 "def" "all" (0)) (14 "def" "name" 0))) (Invalid 24 reader))
!(test (identity-with ((22 "const" "name" 0))) (Invalid 24 reader))

; ---- The type of a type, or of a constructor, may have to be computed before it shows the indices, the
; universe or the fields. Then the reader asks the session for it, and states the declaration with the
; answer. In type-behind-a-definition the type of the type is a definition; in field-behind-a-definition
; the type of a field is a definition at an argument. The answer proves nothing: what the file itself
; says of the constant is asked too, and so no wrong answer leads to an admitted file.
!(test (let $lines (lines "files/type-behind-a-definition") (said $lines)) (Stated 2))
!(test (let $lines (lines "files/field-behind-a-definition") (said $lines)) (Stated 3))
(= (statement:tell (Wrong $_how) $sentence) (statement:tell Session $sentence))
(= (statement:computed (Wrong $how) $question $levels $variables)
   (let $answer (statement:computed Session $question $levels $variables) (wrong $how $answer)))
; The type of the type ends in the next universe.
(= (wrong next-universe (Arity $_type $_n $level))
   (let* (($next (entry "next" (app "@tuple" "lean:succ" $level)))
          ($sort (entry "sort" (app "@tuple" "lean:sort" $next))))
     (Arity $sort 0 $next)))
; It is the right one, and is said to end in the universe above, or in the lowest one.
(= (wrong universe-above (Arity $type $n $level))
   (let $next (entry "next" (app "@tuple" "lean:succ" $level)) (Arity $type $n $next)))
(= (wrong universe-below (Arity $type $n $_level))
   (let $zero (entry "zero" (app "@tuple" "lean:zero")) (Arity $type $n $zero)))
; It has one more index, in its form and in the number of them, or in one of the two.
(= (wrong index-more (Arity $type $n $level))
   (let* (($more (entry "more" (product $type))) ($m (+ $n 1))) (Arity $more $m $level)))
(= (wrong index-in-the-form (Arity $type $n $level))
   (let $more (entry "more" (product $type)) (Arity $more $n $level)))
(= (wrong index-in-the-number (Arity $type $n $level)) (let $m (+ $n 1) (Arity $type $m $level)))
; A constructor asks for a proposition before all else.
(= (wrong field-more (Type $type)) (let $more (entry "more" (product $type)) (Type $more)))
; It has the type of its first argument for a proposition, whatever that is.
(= (wrong field-less (Type $type))
   (let $less (entry "less" (at (lam (app "@tuple" "lean:sort" (app "@tuple" "lean:zero"))) $type)) (Type $less)))
(= (product $type) (app "@tuple" "lean:pi" (app "@tuple" "lean:sort" (app "@tuple" "lean:zero")) (lam $type)))
(= (entry $table $form)
   (let* (($session (get-state &checker:session)) ($name (sread $table))
          ((terms $_table $_next) (tcalc:terms $session $name 0 ($form))))
     (of $name 0)))
(= (with-a-wrong-answer $how $name)
   (let* (($lines (lines $name)) ($definition (definition))) (said-by (Wrong $how) $definition $lines)))
!(test (with-a-wrong-answer next-universe "files/type-behind-a-definition") (Invalid 64 kernel))
!(test (with-a-wrong-answer universe-above "files/type-behind-a-definition") (Invalid 64 kernel))
!(test (with-a-wrong-answer universe-below "files/type-behind-a-definition") (Invalid 64 kernel))
!(test (with-a-wrong-answer index-more "files/type-behind-a-definition") (Invalid 64 reader))
!(test (with-a-wrong-answer index-in-the-form "files/type-behind-a-definition") (Invalid 64 kernel))
!(test (with-a-wrong-answer index-in-the-number "files/type-behind-a-definition") (Invalid 64 reader))
!(test (with-a-wrong-answer field-less "files/field-behind-a-definition") (Invalid 109 kernel))
!(test (with-a-wrong-answer field-more "files/field-behind-a-definition") (Invalid 109 kernel))
; In the file hidden the names Small and Truth stand for Type and for Prop. A type may have such a name in the
; place of its type, and then it is what it was: S and Q have projections, and theorems of the file use them.
!(test (let $lines (lines "files/hidden") (said $lines)) (Stated 17))
!(test (let $lines (lines "files/hidden")
         (with $lines ((101 "inductive" "types" 0 "type" 5) (119 "inductive" "types" 0 "type" 4)
                       (172 "inductive" "types" 0 "type" 5))))
       (Stated 17))
; The proposition P has a number inside, and so it has no projection: the one of S, at line 125, is made one of
; P. And S with its number is no proposition.
!(test (let $lines (lines "files/hidden")
         (with $lines ((101 "inductive" "types" 0 "type" 5) (122 "forallE" "type" 48)
                       (123 "proj" "typeName" 30) (124 "lam" "type" 48))))
       (Invalid 125 kernel))
!(test (let $lines (lines "files/hidden") (with $lines ((119 "inductive" "types" 0 "type" 5)))) (Invalid 119 kernel))
; Family stands for the type of E and F, which are declared together and have a parameter. The first one has to
; show its parameters. The second may hide them, but then nothing can be nested in it, as G is. If the type of F
; is Small, then F has no parameter.
(= (first-lines $n $lines)
   (if (== $n 0) () (let* (((cons $line $more) $lines) ($rest (first-lines (- $n 1) $more))) (cons $line $rest))))
(= (with-a-family $n $k $type)
   (let* (($all (lines "files/hidden")) ($lines (first-lines $n $all)))
     (with $lines ((321 "inductive" "types" $k "type" $type)))))
!(test (with-a-family 364 1 6) (Stated 16))
!(test (with-a-family 542 1 6) (Invalid 542 reader))
!(test (with-a-family 364 0 6) (Invalid 321 reader))
!(test (with-a-family 364 1 4) (Invalid 321 reader))

; ---- What a recursor can do. The file recursors says of each type whether its recursors go into every
; universe, and whether they compute with K. It may say that they do not although they could, and then its
; recursors are those that do less: Lean 4.38 admits it. The format of recursors-older cannot say it, and
; Lean 4.37 refuses these recursors. Both files have the same first 155 lines.
!(test (let $lines (lines "files/recursors") (said $lines)) (Stated 12))
!(test (let $lines (lines "files/recursors-older") (said $lines)) (Stated 12))
; A row is (TYPE DECLARED LINE SMALL): the type is declared at the first line, and at the second one stands
; a definition with the entry SMALL, the type of a recursor of this type that goes only into Prop. Now the
; type is declared in the place of the definition, with this recursor and with what CLAIMS says.
(= (small-recursors)
   (("Bit" 36 46 24) ("Never" 54 58 31) ("Proved" 88 93 57) ("Same" 134 142 97)))
(= (with-a-small-recursor $lines ($_type $declared $line $small) $claims)
   (let* (($at (- $declared 1)) ($record (index-atom $lines $at))
          ($recursor ((1 "inductive" "recs" 0 "type" $small) (1 "inductive" "recs" 0 "levelParams" ())
                      (1 "inductive" "recs" 0 "rules" ())))
          ($changes (append $recursor $claims)) ((cons $new ()) (changed ($record) $changes))
          ($others (without $lines $at)) ($before (- $line 1)))
     (with-text $others $before $new)))
(= (each-small-recursor $name $claims $right)
   (let* (($lines (lines $name)) ($table (small-recursors)) ($row (superpose $table))
          ($new (with-a-small-recursor $lines $row $claims)) ($verdict (said $new))
          (($type $_declared $line $_small) $row) ($at (- $line 1))
          ($should (if $right (Stated 11) (Invalid $at reader))))
     (if (== $verdict $should) right ($type $verdict))))
(= (goes-into-prop) (1 "inductive" "types" 0 "hasLargeElim" false))
!(test (let $claim (goes-into-prop) (tally (collapse (each-small-recursor "files/recursors" ($claim) true)))) (4 ()))
!(test (tally (collapse (each-small-recursor "files/recursors-older" () false))) (4 ()))
; The proposition Always, in line 155, and an equality, whose recursor is said not to compute with K.
!(test (let $lines (lines "files/recursors")
         (with $lines ((155 "inductive" "types" 0 "isK" false) (155 "inductive" "recs" 0 "k" false))))
       (Stated 12))
!(test (let $lines (lines "files/recursors-older") (with $lines ((155 "inductive" "recs" 0 "k" false))))
       (Invalid 155 reader))
(= (without-k $name $claims)
   (let* (($lines (lines $name)) ($all (cons (1 "inductive" "recs" 0 "k" false) $claims))
          ($new (with-a-small-recursor $lines ("Same" 134 142 97) $all)))
     (said $new)))
!(test (let $claim (goes-into-prop) (without-k "files/recursors" ($claim (1 "inductive" "types" 0 "isK" false))))
       (Stated 11))
!(test (without-k "files/recursors-older" ()) (Invalid 141 reader))
; A file may leave out a recursor in both formats, and then it says nothing about it.
!(test (let $lines (lines "files/recursors") (with $lines ((36 "inductive" "recs" ())))) (Stated 12))
!(test (let $lines (lines "files/recursors-older") (with $lines ((36 "inductive" "recs" ())))) (Stated 12))
; Two more files in the format 3.1, each with a type that has one constructor with one field, and with a
; recursor that goes only into Prop. In small-recursor the field is a number, and the recursor is wrong. In
; small-recursor-at-u the type lies in the universe u of its field, so it may be a proposition or not. Then
; Lean 4.37 makes this recursor, although Lean 4.38 makes one that goes into every universe.
!(test (let $lines (lines "files/small-recursor") (said $lines)) (Invalid 65 reader))
!(test (let $lines (lines "files/small-recursor-at-u") (said $lines)) (Stated 1))
; A constructor with a variable that nothing binds, and a type with a level that nothing binds.
!(test (let $lines (lines "files/small-recursor") (with $lines ((65 "inductive" "ctors" 0 "type" 4))))
       (Invalid 65 open))
!(test (let $lines (lines "files/small-recursor") (with $lines ((65 "inductive" "types" 0 "type" 3))))
       (Invalid 65 open))

; ---- A limit is no verdict. With whatever budget, a right file is admitted or the limit is named, and
; a wrong one is invalid or the limit is named; with enough there is a verdict.
(= (with-budgets $lines $budgets)
   (case $budgets
     ((() ())
      ((cons $budget $more)
       (let* (($usual (get-state &checker:budget)) ($_ (change-state! &checker:budget $budget))
              ($said (said $lines)) ($_usual (change-state! &checker:budget $usual))
              ($all (with-budgets $lines $more)))
         (cons $said $all))))))
(= (verdicts $lines)
   (let* (($said (with-budgets $lines (1 10 100 1000 10000 100000 1000000 1000000000000)))
          ($all (collapse (let $one (superpose $said)
                            (case $one (((Limit $_line budget) limit) ($_ $one)))))))
     (unique-atom $all)))
!(test (let $lines (lines "files/theorems") (verdicts $lines)) (limit (Stated 3)))
!(test (let* (($lines (lines "files/theorems")) ($new (changed $lines ((14 "thm" "type" 1))))) (verdicts $new))
       (limit (Invalid 14 kernel)))
!(test (let $lines (lines "../statements/files/small") (verdicts $lines)) (limit (Stated 3)))
; Whether recursors that do more are admitted is a question too, and if it meets a limit then nothing is
; known of the file, although all its declarations are admitted. The least budget with a verdict is found
; bit by bit, and its verdict is that of every larger one.
(= (with-budget $budget $lines) (let (cons $said ()) (with-budgets $lines ($budget)) $said))
(= (first-verdict $lines)
   (let* (($last (last-limit $lines 0 (32768 16384 8192 4096 2048 1024 512 256 128 64 32 16 8 4 2 1))))
     (with-budget (+ $last 1) $lines)))
(= (last-limit $lines $budget $steps)
   (case $steps
     ((() $budget)
      ((cons $step $more)
       (let* (($next (+ $budget $step)) ($said (with-budget $next $lines))
              ($last (case $said (((Limit $_line budget) $next) ($_ $budget)))))
         (last-limit $lines $last $more))))))
; Always alone, at line 147, which computes with K or does not.
(= (without-each $lines $ns)
   (case $ns ((() $lines) ((cons $n $more) (let $less (without $lines $n) (without-each $less $more))))))
(= (always-alone)
   (let* (($lines (lines "files/recursors-older")) ($first (first-lines 155 $lines)))
     (without-each $first (141 133 92 87 57 53 45 35))))
!(test (let $lines (always-alone) (first-verdict $lines)) (Stated 1))
!(test (let* (($lines (always-alone)) ($new (changed $lines ((147 "inductive" "recs" 0 "k" false)))))
         (first-verdict $new))
       (Invalid 147 reader))
; The type of small-recursor-at-u, and the same type one universe higher, where it is no proposition at any
; level. Then its recursor, which goes only into Prop, is wrong.
(= (one-universe-higher $lines)
   (let $new (with-more $lines 5 "{\"il\":2,\"succ\":1}") (changed $new ((8 "sort" 2)))))
(= (with-more (cons $line $more) $n $text)
   (if (== $n 1) (cons $line (cons $text $more))
       (let $rest (with-more $more (- $n 1) $text) (cons $line $rest))))
!(test (let $lines (lines "files/small-recursor-at-u") (first-verdict $lines)) (Stated 1))
!(test (let* (($lines (lines "files/small-recursor-at-u")) ($new (one-universe-higher $lines))) (first-verdict $new))
       (Invalid 42 reader))

; An older Acc recursor returns true for every constructor. Its major
; premise is an assumption B.aAcc : Acc Nat.lt 0. The supplied proof
; is Eq.refl true. Ordinary 4.36 conversion leaves the major stuck.
; A separate test checks constructor reconstruction at the same index.
!(test (let $input (lines "files/acc-older") (said $input)) (Invalid 461 mismatch))
!(test (let* (($input (lines "files/acc-older"))
              ($less (without-inferences (definition) ("WaitingProof"))))
         (said-by Session $less $input))
       (Undecided 461))
; Changing the branch, the reflexivity witness or both cannot expose
; the missing constructor.
!(test (let $input (lines "files/acc-older") (with $input ((449 "lam" "body" 45))))
       (Invalid 461 mismatch))
!(test (let $input (lines "files/acc-older") (with $input ((460 "app" "arg" 45))))
       (Invalid 461 mismatch))
!(test (let $input (lines "files/acc-older")
         (with $input ((449 "lam" "body" 45) (457 "app" "arg" 45) (460 "app" "arg" 45))))
       (Invalid 461 mismatch))
; Leaving the assumed proposition at zero while asking the recursor
; for one is not an instance of proof irrelevance.
!(test (let* (($input (lines "files/acc-older"))
              ($with-one (with-more $input 452 "{\"ie\":450,\"natVal\":\"1\"}")))
         (with $with-one ((454 "app" "arg" 450))))
       (Invalid 462 mismatch))

; ---- What a question costs does not grow with what was admitted before it. After the file theorems
; come N more of them, each of which cites the one before it. The least power of two that is enough of
; a budget is the same for 4 and for 256 of them.
(= (theorems $n) (let* (($file (lines "files/theorems")) ($more (links $n 4 7))) (append $file $more)))
(= (links $n $name $term)
   (if (== $n 0) ()
       (let* (($before (- $name 1)) ($c (repr $before)) ($k (repr $name)) ($e (repr $term))
              ($named (str:join "" ("{\"in\":" $k ",\"num\":{\"pre\":1,\"i\":" $k "}}")))
              ($cites (str:join "" ("{\"ie\":" $e ",\"const\":{\"name\":" $c ",\"us\":[]}}")))
              ($stated (str:join "" ("{\"thm\":{\"name\":" $k ",\"levelParams\":[],\"type\":5,\"value\":" $e
                                     ",\"all\":[" $k "]}}")))
              ($after (- $n 1)) ($next-name (+ $name 1)) ($next-term (+ $term 1))
              ($more (links $after $next-name $next-term)))
         (cons $named (cons $cites (cons $stated $more))))))
(= (least-budget $lines $budget)
   (let (cons $said ()) (with-budgets $lines ($budget))
     (case $said
       (((Limit $_line budget) (let $twice (* 2 $budget) (least-budget $lines $twice)))
        ($_ ($budget $said))))))
!(test (let* (($few (theorems 4)) ($many (theorems 256))
              (($budget-of-few (Stated 7)) (least-budget $few 1))
              (($budget-of-many (Stated 259)) (least-budget $many 1)))
         (== $budget-of-few $budget-of-many))
       true)

; ---- Programs. Each theorem of the file programs says what a program computes at some arguments, and
; before it stands a proposition with another value. A row is (PROGRAM LINE OTHER), as above. The other
; proposition is false.
(= (programs) (
   ("a choice that waits for a call" 602 437)
   ("choices inside a choice" 634 475)
   ("a loop with an argument that changes" 980 727)
   ("a loop that ends early" 1155 854)
   ("a recursion below a constructor" 1211 891)
   ("a recursion that goes back two steps" 1297 957)
   ("a decision" 3559 2796)
   ("a choice that waits for a decision" 3711 2912)
   ("a definition at a type and an instance" 4562 3609)
   ("two programs with the same value" 5205 4109)))
!(test (let $lines (lines "files/programs") (said $lines)) (Stated 173))
(= (each-program $lines $table)
   (let* ((($program $line $other) (superpose $table))
          (($verdict $_should) (with-another-statement $lines $line $other ())))
     (if (== $verdict (Invalid $line false)) right ($program $verdict))))
!(test (let* (($lines (lines "files/programs")) ($table (programs))) (tally (collapse (each-program $lines $table))))
       (10 ()))
; A part whose value takes 2 ^ 40 steps is on both sides of a proposition, and they are equal part by part.
!(test (let $lines (lines "files/programs") (with $lines ((5250 "thm" "type" 4143)))) (Stated 173))
; The last theorem has a loop with 25 rounds. With 1600 of them the rounds take most of the budget, and
; with 25600 the least power of two that is enough is at most 32 times as large as with 1600.
(= (with-rounds $lines $at $term $n)
   (let $literal (str:join "" ("{\"ie\":" $term ",\"natVal\":\"" $n "\"}")) (with-text $lines $at $literal)))
(= (rounds-are-cheap $lines $at $term $all)
   (let* (($few (with-rounds $lines $at $term "1600")) ($many (with-rounds $lines $at $term "25600"))
          (($budget-of-few (Stated $all)) (least-budget $few 65536))
          (($budget-of-many (Stated $all)) (least-budget $many $budget-of-few))
          ($bound (* 32 $budget-of-few)))
     (<= $budget-of-many $bound)))
!(test (let $lines (lines "files/programs") (rounds-are-cheap $lines 5283 "4170" 173)) true)
; In the place of its statement comes one about a loop with half as many rounds, each of which goes back two
; steps. With 1600 steps the least power of two that is enough is at most eight times as large.
!(test (let* (($lines (lines "files/programs")) ($one (with-rounds $lines 5283 "4170" "1600"))
              ($two (changed $one ((5298 "thm" "type" 4177))))
              (($budget-of-one (Stated 173)) (least-budget $one 65536))
              (($budget-of-two (Stated 173)) (least-budget $two $budget-of-one))
              ($bound (* 8 $budget-of-one)))
         (<= $budget-of-two $bound))
       true)

; ---- Programs that take a function as an argument and carry it from step to step. The file functions is
; like the file programs, and its last theorem has a loop with 25 rounds too. One of the other propositions
; says that 11125 is 11126. The argument by induction must distinguish these two
; even before any test of equality on numbers has been declared.
(= (functions) (
   ("a function at a number and a proof" 1176 863)
   ("a function whose type is a definition" 1292 958)
   ("a function at two numbers" 1609 1189)
   ("a constant that waits for an argument" 1780 1318)
   ("a function in a field" 1921 1419)
   ("a function that takes functions" 2031 1497)
   ("a decision for all numbers below 3" 8190 6534)
   ("a law about a table" 9144 7301)
   ("a value whose type changes on the way" 9380 7489)
   ("a value along an equation" 9440 7525)))
!(test (let $lines (lines "files/functions") (said $lines)) (Stated 261))
!(test (let* (($lines (lines "files/functions")) ($table (functions))) (tally (collapse (each-program $lines $table))))
       (10 ()))
; Without the induction proof a different, weaker observation remains:
; the supplied proof has a different result type. Removing the strict
; numeric comparisons as well leaves this case undecided.
(= (distant-numerals $removed)
   (let* (($lines (lines "files/functions"))
          ($new (changed $lines ((1609 "thm" "type" 1189))))
          ($less (without-inferences (definition) $removed)))
     (said-by Session $less $new)))
!(test (distant-numerals ("Consecutive")) (Invalid 1609 mismatch))
!(test (distant-numerals ("Consecutive" "SmallerFirst" "SmallerSecond")) (Undecided 1609))
!(test (let $lines (lines "files/functions") (rounds-are-cheap $lines 9442 "7532" 261)) true)

; ---- Programs to which a universe or a statement is handed: as the parameter of a type, by a variable, or
; inside the type of a function. The file universes is like the file programs, and has a loop with 25 rounds.
(= (universes) (
   ("a type, whose type is a universe" 1336 612)
   ("a statement" 1340 627)
   ("a proof of a statement with a quantifier" 1344 640)
   ("a structure that holds such a proof" 1348 786)
   ("a level that is written in two ways" 1352 796)
   ("a universe that goes from call to call" 1360 852)
   ("a universe that depends on a number" 1364 895)))
!(test (let $lines (lines "files/universes") (said $lines)) (Stated 66))
!(test (let* (($lines (lines "files/universes")) ($table (universes)))
         (tally (collapse (each-program $lines $table))))
       (7 ()))
; Two levels are compared for what they are, and not for how they are written: in the place of max v u may
; stand max u v, and not u.
!(test (let $lines (lines "files/universes") (with $lines ((1039 "sort" 6)))) (Stated 66))
!(test (let $lines (lines "files/universes") (with $lines ((1039 "sort" 2)))) (Invalid 1045 kernel))
!(test (let $lines (lines "files/universes") (rounds-are-cheap $lines 1325 "1008" 66)) true)

; ---- Programs that carry a value along an equation, as an equality test does that Lean derives. The file casts
; is like the file programs. An assumed equation between unequal indices blocks
; the last transport. Its result differs from the submitted witness at that index.
(= (casts) (
   ("a test for a constructor with a field" 2255 1739)
   ("a test for two that differ" 2272 1753)
   ("a test for a structure" 2693 2072)
   ("a test for lists" 5052 4105)
   ("a test for trees" 5864 4754)
   ("a test for two trees that differ" 5877 4763)
   ("a value along an equation" 5969 4829)
   ("a value along an equation that is assumed" 6011 4854)))
!(test (let $lines (lines "files/casts") (said $lines)) (Stated 174))
!(test (let* (($lines (lines "files/casts")) ($table (casts))) (tally (collapse (each-program $lines $table))))
       (8 (("a value along an equation that is assumed" (Invalid 6011 mismatch)))))
!(test (let* (($lines (lines "files/casts")) ($new (changed $lines ((6011 "thm" "type" 4854))))
              ($less (without-inferences (definition) ("AssumedMajor"))))
         (said-by Session $less $new))
       (Undecided 6011))
; The last theorem has a loop that compares two numbers in each round. In the place of its statement comes one
; about a loop that compares two constructors with a field. With 400 rounds the least power of two that is enough
; is at most sixteen times as large.
!(test (let* (($lines (lines "files/casts")) ($one (with-rounds $lines 6322 "5094" "400"))
              ($two (changed $one ((6363 "thm" "type" 5101))))
              (($budget-of-one (Stated 174)) (least-budget $one 65536))
              (($budget-of-two (Stated 174)) (least-budget $two $budget-of-one))
              ($bound (* 16 $budget-of-one)))
         (<= $budget-of-two $bound))
       true)

; ---- Operations on numbers with more than 64 binary digits. The file arithmetic is like the file programs, and
; in the other proposition one digit of the result is another one, or the other truth value stands there.
; In four cases there is no equality test yet and in nine cases
; there are extra axioms. The two evaluated numerals still disagree,
; so the expected reason is a mismatch of this witness in those cases.
(= (operations) (
   ("the number after another one" 552 387)
   ("the number before another one" 637 447)
   ("a sum" 663 469)
   ("a difference" 717 509)
   ("no difference" 734 526)
   ("at most" 887 632)
   ("not at most" 897 639)
   ("not the same" 1014 718)
   ("a product" 1040 736)
   ("a power" 1102 788)
   ("digits added behind" 1335 964)
   ("a quotient" 2429 1834)
   ("a remainder" 2627 1974)
   ("the remainder of a power" 2655 1998)
   ("digits taken from behind" 2831 2138)
   ("a logarithm" 2882 2177)
   ("a common divisor" 3528 2690)
   ("digits that both have" 3691 2818)
   ("digits that one of them has" 3721 2840)
   ("digits that only one of them has" 3828 2922)))
!(test (let $lines (lines "files/arithmetic") (said $lines)) (Stated 184))
!(test (let* (($lines (lines "files/arithmetic")) ($table (operations)))
         (tally (collapse (each-program $lines $table))))
       (20 (("the number after another one" (Invalid 552 mismatch))
            ("the number before another one" (Invalid 637 mismatch))
            ("a sum" (Invalid 663 mismatch))
            ("a difference" (Invalid 717 mismatch))
            ("a quotient" (Invalid 2429 mismatch))
            ("a remainder" (Invalid 2627 mismatch))
            ("the remainder of a power" (Invalid 2655 mismatch))
            ("digits taken from behind" (Invalid 2831 mismatch))
            ("a logarithm" (Invalid 2882 mismatch))
            ("a common divisor" (Invalid 3528 mismatch))
            ("digits that both have" (Invalid 3691 mismatch))
            ("digits that one of them has" (Invalid 3721 mismatch))
            ("digits that only one of them has" (Invalid 3828 mismatch)))))

; ---- What is false. Where no proof of a statement is found, the program writes a proof that every
; proposition follows from it, and this proof is asked for like any other. Only if it is admitted the
; statement is invalid as false. The file disproofs is like the file programs, and each of the other
; propositions says that two values are equal that differ.
(= (falsehoods) (
   ("zero and another number" 207 134)
   ("two numbers" 228 158)
   ("two constructors" 379 269)
   ("the first argument of a constructor" 437 310)
   ("its last argument" 447 321)
   ("a number beside a proof" 2205 1779)
   ("a longer list" 2511 2030)
   ("a list with another member" 2519 2039)
   ("a type declared through lists of itself" 2683 2165)
   ("two types declared together" 2770 2240)
   ("a statement at every level" 2894 2328)
   ("two numbers that are far apart" 3326 2631)))
!(test (let $lines (lines "files/disproofs") (said $lines)) (Stated 117))
!(test (let* (($lines (lines "files/disproofs")) ($table (falsehoods))) (tally (collapse (each-program $lines $table))))
       (12 ()))
; The first theorem now has two binders. The second refers to the first.
; A one-step comparison allowance forces a retry. The checked successor
; must see exactly the published predecessor. A wrong proof must not
; leave its own line in the same session.
(= (trial-statements $proof)
   (let* (($base (lines "files/theorems"))
          ($prefix (without (without $base 12) 12))
          ($extra
            ("{\"ie\":7,\"forallE\":{\"binderInfo\":\"default\",\"body\":5,\"name\":0,\"type\":1}}"
             "{\"ie\":8,\"lam\":{\"binderInfo\":\"default\",\"body\":6,\"name\":0,\"type\":1}}"
             "{\"thm\":{\"all\":[2],\"levelParams\":[],\"name\":2,\"type\":7,\"value\":8}}"
             "{\"thm\":{\"all\":[3],\"levelParams\":[],\"name\":3,\"type\":7,\"value\":2}}")))
     (changed (append $prefix $extra) ((16 "thm" "value" $proof)))))
(= (trial-line $n)
   (case (tcalc:line (get-state &checker:session) (publication (of in $n)))
     (((line $_label (sequent (context) (issued $_name $_scheme))) issued)
      ((line $_label none) none)
      ($other $other))))
(= (trial-publication $budget $again $proof)
   (trial-with (definition) $budget $again $proof))
; The verdict, and what stands in the lines of the last two theorems.
(= (trial-with $program $budget $again $proof)
   (let ($_count $trial) (trial-asked $program $budget $again $proof) $trial))
; The same after the number of questions that the session has asked.
(= (trial-asked $program $budget $again $proof)
   (let* (($lines (trial-statements $proof))
          ($usual (get-state &checker:budget)) ($retry (get-state &checker:second-budget))
          ($_budget (change-state! &checker:budget $budget))
          ($_again (change-state! &checker:second-budget $again))
          ((Checked $verdict (asked $count) $_computed $_axioms $_aside)
            (lean-session:check-by Session $program (Lines $lines)))
          ($_reset (change-state! &checker:budget $usual))
          ($_retry (change-state! &checker:second-budget $retry)))
      ($count (Trial (in-short $verdict) (trial-line 2) (trial-line 3)))))
!(test (trial-publication 400000 0 2) (Trial (Stated 3) issued issued))
!(test (trial-publication 400000 1 2) (Trial (Stated 3) issued issued))
; What it asks after a cut, and in which order, is up to the session.
!(test (let* ((($once $_whole) (trial-asked (definition) 400000 0 2))
              (($again $_after) (trial-asked (definition) 400000 1 2)))
         (> $again $once))
       True)
; The submitted value is alternatively a type or an unbound variable.
!(test (trial-publication 400000 1 1) (Trial (Invalid 16 mismatch) issued none))
!(test (trial-publication 400000 1 4) (Trial (Invalid 16 open) issued none))
; A shorter abstraction leaves a further conversion question. Running
; out of work must leave the preceding line intact and the next absent.
; The two schedulers charge different operations. Both must stop before
; the first publication, between publications, and after both.
(= (publication-limits $program $low $middle)
   ((trial-with $program $low 1 2) (trial-with $program $middle 1 6) (trial-with $program $middle 1 2)))
(= (publication-results)
   ((Trial (Limit 15 budget) none none)
    (Trial (Limit 16 budget) issued none)
    (Trial (Stated 3) issued issued)))
!(test (publication-limits (definition) 100 150) (publication-results))
!(test (let* (($path (str:concat (get-state &checker:beside) ".tcalc"))
              ((typed $body $ports) (checker:definition $path)))
         (publication-limits (typed $body $ports) 2500 32000))
       (publication-results))

; A relation over a one-field record. Projection exposes the mismatch
; without constructing a proof of an elimination into every proposition.
; Removing that observation leaves the independent disproof route.
; Without either witness, the order decision has no authority of its own.
(= (single-field-change $program)
   (let* (($lines (lines "files/single-field"))
          ($other (changed $lines ((141 "thm" "type" 82)))))
     (said-by Session $program $other)))
!(test (let $lines (lines "files/single-field") (said $lines)) (Stated 8))
!(test (single-field-change (definition)) (Invalid 141 mismatch))
!(test (single-field-change (without-inferences (definition) ("Projected"))) (Invalid 141 false))
!(test (single-field-change (without-inferences (definition) ("Projected" "DisproofOfEquation")))
       (Undecided 141))
; A proposition without a constructor is false too. Here it is the statement of a theorem that proves that it
; would follow if one were zero, from one = one.
!(test (let $lines (lines "files/disproofs")
         (with $lines ((2956 "const" "name" 455) (2958 "thm" "type" 2331))))
       (Invalid 2958 false))
; Both statements are true. The proof of a different theorem has incompatible indices.
!(test (let $lines (lines "files/disproofs") (with $lines ((228 "thm" "value" 149)))) (Invalid 228 mismatch))
!(test (let $lines (lines "files/disproofs") (with $lines ((3326 "thm" "value" 149)))) (Invalid 3326 mismatch))
; A new axiom can make the statement provable. It cannot change the
; constructor arguments in this particular proof of reflexivity.
(= (as-axiom $name $type)
   (str:join "" ("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":" (repr $name)
                 ",\"type\":" (repr $type) "}}")))
!(test (let* (($lines (lines "files/disproofs")) ($axiom (as-axiom 46 163)) ($new (with-text $lines 228 $axiom)))
         ((said $new) (with $new ((379 "thm" "type" 269)))))
       ((Stated 117) (Invalid 379 mismatch)))
; A proposal which assigns the same motive to both values fails ordinary
; admission. The independently observed type mismatch still rules out the
; supplied witness. With both sources of evidence removed, the question stays open.
(= (with-the-same-at-both (inferences $definition))
   (let* (($from "(told $c (\"Apart\" $a $b $P $n) $P))")
          ($to "(told $c (\"Apart\" $a $b $P $n) (\"lean:pi\" $P (p. $P))))")
          ((cons $before (cons $after ())) (str:split $from $definition)))
     (inferences (str:join $to ($before $after)))))
(= (with-the-same-at-both (typed $body $table))
   (proof-test:change (typed $body $table) "ToldHere"
     "(scope. (values (@apply $P scope)))"
     "(scope. (values (\"lean:pi\" (@apply $P scope) (p. (@apply $P scope)))))"))
(= (by-the-definition $definition)
   (let* (($lines (lines "files/disproofs")) ($new (changed $lines ((379 "thm" "type" 269)))))
     (said-by Session $definition $new)))
!(test (let $definition (definition) (by-the-definition $definition)) (Invalid 379 false))
!(test (let* (($definition (definition)) ($wrong (with-the-same-at-both $definition))) (by-the-definition $wrong))
       (Invalid 379 mismatch))
!(test (let* (($definition (definition)) ($less (without-inferences $definition ("DisproofOfEquation"))))
         (by-the-definition $less))
       (Invalid 379 mismatch))
!(test (let* (($definition (definition)) ($less (without-inferences $definition ("DisproofOfEquation" "OtherTags"))))
         (by-the-definition $less))
       (Undecided 379))

; ---- Returning the hypothesis works for equal indices, for an ignored
; argument and for indices which are proofs of the same proposition.
; The last theorem has another proof. Exchanging it for the first proof
; must fail although both indexed propositions are inhabited.
(= (other-fiber)
   (let $lines (lines "files/fibers") (changed $lines ((203 "thm" "value" 53)))))
!(test (let $lines (lines "files/fibers") (said $lines)) (Stated 15))
!(test (let $new (other-fiber) (verdicts $new)) (limit (Invalid 203 mismatch)))
; Direct specialization and the inferred type now independently
; expose the same pair of unequal indices. Both use the constructor tags.
!(test (let* (($text (definition)) ($less (without-inferences $text ("AtInstance"))) ($new (other-fiber)))
         (said-by Session $less $new))
       (Invalid 203 mismatch))
!(test (let* (($text (definition)) ($less (without-inferences $text ("WitnessIndices"))) ($new (other-fiber)))
         (said-by Session $less $new))
       (Invalid 203 mismatch))
!(test (let* (($text (definition)) ($less (without-inferences $text ("AtInstance" "WitnessIndices"))) ($new (other-fiber)))
         (said-by Session $less $new))
       (Undecided 203))
!(test (let* (($text (definition)) ($less (without-inferences $text ("OtherTags"))) ($new (other-fiber)))
         (said-by Session $less $new))
       (Undecided 203))

; ---- A program that takes a text apart. The theorem of the file text says that there are ten bytes in the
; text of the file literals. The other statement says nine.
!(test (let $lines (lines "files/text") (said $lines)) (Stated 16))
!(test (let $lines (lines "files/text") (with $lines ((273 "thm" "type" 219)))) (Invalid 273 mismatch))

; ---- What is not proved has its name in the answer: the axioms, whose statements have to be types; and
; what the file marks as unsafe or partial, which nobody asks for, so that it may be wrong, and a
; declaration that cites it is invalid.
(= (listed $lines)
   (let* (($definition (definition))
          ((Checked $verdict $_asked $_computed $axioms $aside)
           (lean-session:check-by (Axioms Session) $definition (Lines $lines)))
          ($short (in-short $verdict)))
     ($short $axioms $aside)))
!(test (let $lines (lines "../axioms/files/rests") (listed $lines))
       ((Stated 25) (axioms ("propext" "Quot.sound" "Rests.assumed")) (aside ())))
!(test (axioms:of "Rests.through_a_constructor") (Rests "Rests.through_a_constructor" ("propext")))
!(test (axioms:of "Rests.from_both") (Rests "Rests.from_both" ("Rests.assumed" "propext")))
(= (small-with $changes)
   (let* (($lines (lines "../statements/files/small")) ($new (changed $lines $changes))) (listed $new)))
!(test (small-with ()) ((Stated 3) (axioms ()) (aside ())))
!(test (small-with ((33 "def" "value" 17))) ((Invalid 33 kernel) (axioms ()) (aside ())))
!(test (small-with ((33 "def" "value" 17) (33 "def" "safety" "partial")))
       ((Stated 3) (axioms ()) (aside ("b"))))
!(test (small-with ((29 "def" "safety" "unsafe"))) ((Invalid 33 reader) (axioms ()) (aside ("A"))))
