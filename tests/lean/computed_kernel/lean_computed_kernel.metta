; Files of Lean's declarations, checked by the program that is computed from the definition of Lean's
; logic. Nothing else says that a declaration holds. Run it in its own directory, with the file of the
; program as its argument.
;
; files/conversion.ndjson is what Lean 4.38 exports of Conversion.lean. The other files are written by
; hand; those of ../statements and ../axioms are described there. Lean accepts the right files and
; refuses the wrong ones, except where a test says that Lean does something else.
!(import! &self fs)
!(import! &self str)
!(import! &self system)
!(import! &self "../../../lib/lean_session.metta")
!(import! &self "../../../lib/lean_axioms.metta")
!(import! &self "../statements/changes.metta")
!(bind! &definition (new-state ""))
!(let* (((cons $argument $_more) (system:args)) ($path (str:concat $argument "")) ($text (fs:read-text $path)))
   (change-state! &definition $text))
(= (definition) (get-state &definition))
(= (lines $name) (let $path (str:concat $name ".ndjson") (fs:read-lines $path)))

; What is said of a file: (Stated N) if all its N declarations are admitted; (Refused LINE reader) or
; (Refused LINE kernel) if the reader or the program refuses the one at LINE; (Refused LINE open) if
; this one has a variable or a level that nothing binds. (Limit LINE NAME) says that a limit was met
; there, and is no verdict.
(= (said $lines) (let $definition (definition) (said-by Session $definition $lines)))
(= (said-by $to $definition $lines)
   (let (Checked $verdict $_asked $_computed $_axioms $_aside)
        (lean-session:check-by $to $definition (Lines $lines))
     (in-short $verdict)))
(= (in-short $verdict)
   (case $verdict
     (((Refused $_n $line (NotAdmitted $_sentence $_end)) (Refused $line kernel))
      ((Refused $_n $line (NotClosed $_sentence)) (Refused $line open))
      ((Refused $_n $line (Limit $_sentence $name)) (Limit $line $name))
      ((Refused $_n $_line (NoAnswer $_sentence $_why)) $verdict)
      ((Refused $_n $_line (NoProgram $_why)) $verdict)
      ((Refused $_n $line $_why) (Refused $line reader))
      ($_ $verdict))))
(= (with $lines $changes) (let $new (changed $lines $changes) (said $new)))

; ---- Whole files.
!(test (let $lines (lines "../statements/files/identity") (said $lines)) (Stated 3))
!(test (let $lines (lines "../statements/files/small") (said $lines)) (Stated 3))
!(test (let $lines (lines "../statements/files/records") (said $lines)) (Stated 17))
!(test (let $lines (lines "../statements/files/nested") (said $lines)) (Stated 11))

; ---- The rules by which two terms are the same. Each theorem of the file conversion needs one of
; them, and before it stands a proposition with the same hypotheses that this rule does not prove. A
; row is (RULE LINE OTHER INFERENCE), with the line of the theorem, the term of this proposition, and
; an inference that the definition has for the rule.
(= (conversions) (
   ("a function at an argument" 45 15 "NearRedex")
   ("a definition and its value" 74 39 "Stepped")
   ("a local definition" 95 56 "NearLet")
   ("a function and the function that applies it" 122 77 "AtProduct")
   ("a recursor at a constructor" 174 115 "ShownByHead")
   ("a projection of a constructor" 254 174 "ArgumentLast")
   ("a value of a structure and its parts" 298 210 "AtConstructor")
   ("two values of a type with one value" 342 243 "AtUnits")
   ("two proofs of a proposition" 369 265 "AtProposition")
   ("the recursor of equality at x = x" 487 346 "ShownByK")
   ("a function on a quotient at a class" 599 449 "NearLift")
   ("max u v and max v u" 625 478 "WithinFirst")))
!(test (let $lines (lines "files/conversion") (said $lines)) (Stated 36))
(= (each-rule $lines $how)
   (let* (($table (conversions)) (($rule $line $other $inference) (superpose $table))
          (($verdict $should) ($how $lines $line $other $inference)))
     (if (== $verdict $should) right ($rule $verdict))))
; With the other proposition in its place the theorem is refused.
(= (with-another-statement $lines $line $other $_inference)
   (let $verdict (with $lines (($line "thm" "type" $other))) ($verdict (Refused $line kernel))))
!(test (let $lines (lines "files/conversion") (tally (collapse (each-rule $lines with-another-statement))))
       (12 ()))
; An opaque constant is not its value.
(= (opaque-itself)
   "{\"opaque\":{\"all\":[15],\"isUnsafe\":false,\"levelParams\":[],\"name\":15,\"type\":28,\"value\":30}}")
!(test (let* (($lines (lines "files/conversion")) ($new (with-text $lines 51 (opaque-itself)))) (said $new))
       (Refused 74 kernel))
; It is the definition that decides. If the inference is taken out of it, then the theorem is refused,
; and the other theorems are admitted; only a function at an argument stands in one of them too.
(= (without-inference $name)
   (let* (($definition (definition)) ($head (str:join "" ("\n(infer " $name " ")))
          ((cons $before (cons $from ())) (str:split $head $definition))
          ((cons $_inference $after) (str:split "\n" $from)))
     (str:join "\n" (cons $before $after))))
(= (without-the-inference $lines $line $_other $inference)
   (let* (($definition (without-inference $inference)) ($verdict (said-by Session $definition $lines)))
     ($verdict (Refused $line kernel))))
(= (without-the-theorem $lines $line $_other $inference)
   (let* (($n (- $line 1)) ($others (without $lines $n)) ($definition (without-inference $inference))
          ($verdict (said-by Session $definition $others)))
     ($verdict (Stated 35))))
!(test (let $lines (lines "files/conversion") (tally (collapse (each-rule $lines without-the-inference))))
       (12 ()))
!(test (let $lines (lines "files/conversion") (tally (collapse (each-rule $lines without-the-theorem))))
       (12 (("a function at an argument" (Refused 121 kernel)))))
; If the inference for theorems does not ask whether the proof proves the statement, then a theorem
; with another statement is admitted.
(= (without-the-proof $definition)
   (let* (($end "--- (admitted $p (\"Says\" $T (\"Proved\" $v)))")
          ($premise (str:concat "(equal $v $v $T) " $end))
          ((cons $before (cons $after ())) (str:split $premise $definition)))
     (str:join $end ($before $after))))
!(test (let $lines (lines "files/theorems") (with $lines ((14 "thm" "type" 1)))) (Refused 14 kernel))
!(test (let* (($lines (lines "files/theorems")) ($new (changed $lines ((14 "thm" "type" 1))))
              ($definition (definition)) ($weaker (without-the-proof $definition)))
         (said-by Session $weaker $new))
       (Stated 3))

; ---- A declaration is asked with what was admitted before it. The file theorems has a proposition P
; and two proofs of P -> P: the first theorem has one of its own, and the second one cites the first.
; If it cites itself, or if the two cite each other, then nothing is wrong with them but the order: each
; would be proved if it were published before it is asked.
!(test (let $lines (lines "files/theorems") (said $lines)) (Stated 3))
!(test (let $lines (lines "files/theorems") (with $lines ((14 "thm" "value" 3)))) (Refused 14 kernel))
!(test (let $lines (lines "files/theorems") (with $lines ((13 "thm" "value" 3)))) (Refused 13 kernel))
; The second theorem before the first: Lean accepts this file, because it sorts the declarations.
!(test (let* (($lines (lines "files/theorems")) ($new (exchanged $lines 13))) (said $new)) (Refused 13 kernel))

; ---- One line of the file identity, or one value of the file records, is another one. These are the
; rows of the two tables that the reader lets through: the kernel refuses the file, or nobody does. It
; may refuse a later declaration than the one with the change, which cites a constant that is not
; there any more.
(= (as-said $who $n $stated $verdict)
   (case $verdict
     (((Stated $stated) (== $who nobody))
      ((Refused $m kernel) (and (== $who kernel) (<= $n $m)))
      ((Refused $m open) (and (== $who kernel) (<= $n $m)))
      ($_ false))))
(= (unlike-the-lines $lines $table)
   (let* (((cons $row (cons $by (cons $what (cons $text ())))) (superpose $table))
          ($who (str:string->symbol $by)))
     (if (== $who reader) (empty)
         (let* (($n (str:string->number $row)) ($new (with-text $lines $n $text)) ($verdict (said $new)))
           (if (as-said $who $n 3 $verdict) right ($n $what $verdict))))))
!(test (let* (($texts (fs:read-lines "../statements/files/lines.tsv")) ($table (rows $texts))
              ($lines (lines "../statements/files/identity")))
         (tally (collapse (unlike-the-lines $lines $table))))
       (11 ()))
(= (unlike-the-values $lines)
   (let* (($table (values-of-records)) ((cons $n (cons $kind $rows)) (superpose $table))
          ((cons $who $change) (superpose $rows)))
     (if (== $who reader) (empty)
         (let* (($changes (at-line $n $kind $change)) ($verdict (with $lines $changes)))
           (if (as-said $who $n 17 $verdict) right ($n $kind $who $change $verdict))))))
!(test (let $lines (lines "../statements/files/records") (tally (collapse (unlike-the-values $lines))))
       (55 ()))

; ---- Numbers, texts and arrays of bytes that are written out. Each of the three theorems needs what
; they stand for: that 10^12 is at most 10^12 + 1; the bytes of a text whose characters have one, two,
; three and four of them; the bytes 00 and ff. In the wrong files the two numbers change places, one
; character of the text is another one, or the two bytes change places.
!(test (let $lines (lines "files/numbers") (said $lines)) (Stated 5))
!(test (let $lines (lines "files/numbers") (with $lines ((104 "app" "arg" 83) (105 "app" "arg" 82))))
       (Refused 110 kernel))
!(test (let $lines (lines "../statements/files/literals") (said $lines)) (Stated 13))
(= (with-the-text $text)
   (let $lines (lines "../statements/files/literals") (with $lines ((213 "strVal" $text)))))
!(test (with-the-text "bé€😀") (Refused 270 kernel))
!(test (with-the-text "aè€😀") (Refused 270 kernel))
!(test (with-the-text "aé₭😀") (Refused 270 kernel))
!(test (with-the-text "aé€😁") (Refused 270 kernel))
!(test (let $lines (lines "files/bytes") (said $lines)) (Stated 13))
!(test (let $lines (lines "files/bytes") (with $lines ((217 "natVal" "255") (220 "natVal" "0"))))
       (Refused 234 kernel))

; ---- A variable without its binder, and a level parameter that the declaration does not name. Such a
; statement is no question for the calculus, and so the file is wrong; no limit was met.
(= (identity-with $changes)
   (let $lines (lines "../statements/files/identity") (with $lines $changes)))
!(test (identity-with ((23 "app" "arg" 1))) (Refused 24 open))
!(test (identity-with ((14 "def" "levelParams" ()))) (Refused 14 open))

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
   (let* (($next (entry "next" (app "," "lean:succ" $level)))
          ($sort (entry "sort" (app "," "lean:sort" $next))))
     (Arity $sort 0 $next)))
; It is the right one, and is said to end in the universe above, or in the lowest one.
(= (wrong universe-above (Arity $type $n $level))
   (let $next (entry "next" (app "," "lean:succ" $level)) (Arity $type $n $next)))
(= (wrong universe-below (Arity $type $n $_level))
   (let $zero (entry "zero" (app "," "lean:zero")) (Arity $type $n $zero)))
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
   (let $less (entry "less" (at (lam (app "," "lean:sort" (app "," "lean:zero"))) $type)) (Type $less)))
(= (product $type) (app "," "lean:pi" (app "," "lean:sort" (app "," "lean:zero")) (lam $type)))
(= (entry $table $form)
   (let* (($session (get-state &lean-session:session)) ($name (sread $table))
          ((terms $_table $_next) (tcalc:terms $session $name 0 ($form))))
     (of $name 0)))
(= (with-a-wrong-answer $how $name)
   (let* (($lines (lines $name)) ($definition (definition))) (said-by (Wrong $how) $definition $lines)))
!(test (with-a-wrong-answer next-universe "files/type-behind-a-definition") (Refused 64 kernel))
!(test (with-a-wrong-answer universe-above "files/type-behind-a-definition") (Refused 64 kernel))
!(test (with-a-wrong-answer universe-below "files/type-behind-a-definition") (Refused 64 kernel))
!(test (with-a-wrong-answer index-more "files/type-behind-a-definition") (Refused 64 reader))
!(test (with-a-wrong-answer index-in-the-form "files/type-behind-a-definition") (Refused 64 kernel))
!(test (with-a-wrong-answer index-in-the-number "files/type-behind-a-definition") (Refused 64 reader))
!(test (with-a-wrong-answer field-less "files/field-behind-a-definition") (Refused 109 kernel))
!(test (with-a-wrong-answer field-more "files/field-behind-a-definition") (Refused 109 kernel))

; ---- A limit is no verdict. With whatever budget, a right file is admitted or the limit is named, and
; a wrong one is refused or the limit is named; with enough there is a verdict.
(= (with-budgets $lines $budgets)
   (case $budgets
     ((() ())
      ((cons $budget $more)
       (let* (($usual (get-state &lean-session:budget)) ($_ (change-state! &lean-session:budget $budget))
              ($said (said $lines)) ($_usual (change-state! &lean-session:budget $usual))
              ($all (with-budgets $lines $more)))
         (cons $said $all))))))
(= (verdicts $lines)
   (let* (($said (with-budgets $lines (1 10 100 1000 10000 100000 1000000 1000000000000)))
          ($all (collapse (let $one (superpose $said)
                            (case $one (((Limit $_line budget) limit) ($_ $one)))))))
     (unique-atom $all)))
!(test (let $lines (lines "files/theorems") (verdicts $lines)) (limit (Stated 3)))
!(test (let* (($lines (lines "files/theorems")) ($new (changed $lines ((14 "thm" "value" 3))))) (verdicts $new))
       (limit (Refused 14 kernel)))
!(test (let $lines (lines "../statements/files/small") (verdicts $lines)) (limit (Stated 3)))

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

; ---- What is not proved has its name in the answer: the axioms, whose statements have to be types; and
; what the file marks as unsafe or partial, which nobody asks for, so that it may be wrong, and a
; declaration that cites it is refused.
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
!(test (small-with ((33 "def" "value" 17))) ((Refused 33 kernel) (axioms ()) (aside ())))
!(test (small-with ((33 "def" "value" 17) (33 "def" "safety" "partial")))
       ((Stated 3) (axioms ()) (aside ("b"))))
!(test (small-with ((29 "def" "safety" "unsafe"))) ((Refused 33 kernel) (axioms ()) (aside ("A"))))
