; What theories say with  not J(inputs)  and with conditions that compare two terms. Beside each question stands its
; verdict, and behind this the results that were found.
!(import! &self "../../lib/tcalc_gslt_family.metta")
!(import! &self "../../lib/tcalc_gslt_transport.metta")
!(import! &self "../../lib/tcalc_gslt_theory_maps.metta")
!(import! &self "../../lib/tcalc_gslt_computed.metta")
!(import! &self "../../lib/tcalc_gslt_proofs.metta")

(= (absent:module) "tests/tcalc/absent_judgments.module")
(= (absent:words) "tests/tcalc/absent_judgments_in_words.module")
; What is told at the end, and the results before it
(= (absent:verdict $told)
   (case $told (((queried $judgment $verdict) $verdict) ((proof $verdict2 $work) $verdict2) ($other $other))))
(= (absent:results LNil) ())
(= (absent:results (LCons $atom $atoms))
   (let $more (absent:results $atoms)
     (case $atom
       (((answer $judgment $results $evidence) (if (== $results arguments) $more (let $found (cdr-atom $results) (cons-atom $found $more))))
        ($other $more)))))
(= (absent:answered $text $question)
   (let $told (gslt:tuple-list (gslt:run-stage-goal $text $question "budget=32000"))
     (absent:line $question (absent:verdict (gslt:last-or $told nothing)) (absent:results $told))))
(= (absent:line $question $verdict $results)
   (if (== $results ()) (println! ($question $verdict)) (println! ($question $verdict $results))))
(= (absent:each $text LNil) ())
(= (absent:each $text (LCons $question $questions))
   (let $_ (absent:answered $text $question) (absent:each $text $questions)))
(= (absent:ask $theory $questions) (absent:ask-in (absent:module) $theory $questions))
(= (absent:ask-in $module $theory $questions)
   (case (gslt:compile-inferences $module $theory LNil)
     (((Compiled $rules $frames $text)
       (let $_ (println! (theory $theory)) (absent:each $text (gslt:tuple-list $questions))))
      ($other (println! (theory $theory $other))))))
(= (absent:classify $theory) (absent:classify-in (absent:module) $theory))
(= (absent:classify-in $module $theory)
   (case (gslt:compile-transform $module $theory LNil)
     (((gslt:invalid $why $where) (println! (invalid $theory $why $where)))
      ($other (println! (compiled $theory))))))

; A default, in the inferences and in the rewrites and the equations that ask the table
!(absent:ask "Table"
  ((query kindOf ("A")) (query kindOf ("B")) (query kindOf ("C"))
   (prove "Kind" ("KindOf" ("A")) ~> ("One")) (prove "Kind" ("KindOf" ("A")) ~> ("Other"))
   (prove "Kind" ("KindOf" ("C")) ~> ("Other")) (prove "Kind" ("KindOf" ("C")) ~> ("One"))
   (prove "Kind" ("SortOf" ("C")) = ("Unlisted" ("C"))) (prove "Kind" ("SortOf" ("A")) = ("Unlisted" ("A")))))
!(absent:ask "WithoutNot"
  ((query kindOf ("A")) (query kindOf ("C"))
   (prove "Kind" ("KindOf" ("A")) ~> ("Other")) (prove "Kind" ("SortOf" ("A")) = ("Unlisted" ("A")))))

; Under a binder: x is bound in a function and not in a fixed point, and a rewrite can ask below it.
!(absent:ask "Scopes"
  ((query closed ("Fun" (x. x))) (query closed ("Fix" (x. x))) (query closed ("Fix" (x. ("Zero"))))
   (query closed ("Fun" (x. ("Fun" (y. x))))) (query closed ("Fix" (x. ("Pair" x x))))
   (query loose ("Zero")) (query loose ("Pair" ("Zero") ("Zero")))
   (prove "Term" ("Fun" (x. ("Pair" x ("Zero")))) ~> ("Fun" (x. ("Zero"))))
   (prove "Term" ("Fun" (x. ("Pair" ("Pair" x x) ("Zero")))) ~> ("Fun" (x. ("Zero"))))))
!(absent:ask "Spaces"
  ((query answer ("Ask" ("None") ("F")))
   (query answer ("Ask" ("Then" ("Any" (x. ("One" ("Cons" ("Word" ("F")) x)))) ("None")) ("F")))
   (query answer ("Ask" ("Then" ("Any" (x. ("One" ("Cons" ("Word" ("F")) x)))) ("None")) ("G")))
   (query answer ("Ask" ("Then" ("Any" (x. ("One" ("Cons" x x)))) ("None")) ("F")))
   (query answer ("Below" (x. ("Open" x)))) (query answer ("Below" (x. ("Open" ("Cons" x x)))))
   (query answer ("Below" (x. ("Ask" ("Then" ("One" ("Cons" x x)) ("None")) ("F")))))
   (query answer ("Below" (x. ("Ask" ("Then" ("One" ("Cons" ("Word" ("F")) x)) ("None")) ("F")))))))

; A search without an end decides nothing.
!(absent:ask "Searches"
  ((query endless ("Zero")) (query never ("Zero")) (query found ("Zero")) (query noFound ("Zero"))
   (query falls ("Succ" ("Succ" ("Zero")))) (query rests ("Succ" ("Succ" ("Zero"))))
   (prove "Nat" ("Test" ("Zero")) ~> ("Zero")) (prove "Nat" ("Succ" ("Zero")) ~> ("Test" ("Zero")))))
!(absent:ask "Classes"
  ((query notNamed ("A")) (query notNamed ("B"))
   (query notA ("A")) (query notA ("B")) (query notA ("C"))
   (query notUp ("Up" ("Up" ("C")))) (query notUp ("A")) (query notUp ("Up" ("A")))))
!(absent:ask "Results"
  ((query normal ("A")) (query normal ("C")) (query end ("A")) (query normal ("Loop" ("C")))))
!(absent:ask "Strata"
  ((query (reached ("A") ("C"))) (query (apart ("A") ("C"))) (query (apart ("C") ("A"))) (query (apart ("A") ("D")))
   (query (within ("A") ("C"))) (query (within ("A") ("B"))) (query (within ("D") ("A")))))
!(absent:ask "Negation"
  ((query holds ("True")) (query holds ("not" ("False"))) (query holds ("False"))
   (query fails ("False")) (query fails ("not" ("False"))) (query fails ("not" ("True")))))
!(absent:ask-in (absent:words) "Words"
  ((query free ("App" ("Nat") ("App" ("Nat") ("Nat")))) (query free ("App" ("Nat") ("Nat")))
   (query odd ("App" ("Nat") ("Nat"))) (query odd ("App" ("Type") ("Nat")))
   (prove "Expr" ("App" ("Nat") ("Type")) ~> ("Nat")) (prove "Expr" ("App" ("Type") ("Nat")) ~> ("Type"))))
!(absent:ask-in (absent:words) "Sentences"
  ((query fails ("True")) (query fails ("Not" ("True"))) (query fails ("And" ("True") ("Not" ("True"))))
   (query (entails ("Not" ("True")) ("True"))) (query (entails ("True") ("True")))))
!(absent:ask "Lists"
  ((query (distinct ("Word") ("Cons" ("Word") ("W") ("Cons" ("Word") ("V") ("Nil" ("Word"))))))
   (query (distinct ("Word") ("Cons" ("Word") ("W") ("Cons" ("Word") ("W") ("Nil" ("Word"))))))
   (query (distinct ("Sign") ("Cons" ("Sign") ("S") ("Nil" ("Sign")))))
   (prove ("List" ("Word")) ("Clean" ("Word") ("Cons" ("Word") ("W") ("Nil" ("Word"))))
     ~> ("Cons" ("Word") ("W") ("Clean" ("Word") ("Nil" ("Word")))))
   (prove ("List" ("Word")) ("Clean" ("Word") ("Cons" ("Word") ("W") ("Cons" ("Word") ("W") ("Nil" ("Word")))))
     ~> ("Cons" ("Word") ("W") ("Clean" ("Word") ("Cons" ("Word") ("W") ("Nil" ("Word"))))))
   (prove ("List" ("Word")) ("Clean" ("Word") ("Cons" ("Word") ("W") ("Cons" ("Word") ("W") ("Nil" ("Word")))))
     ~> ("Clean" ("Word") ("Cons" ("Word") ("W") ("Nil" ("Word")))))))
!(absent:ask "Indexed"
  ((query (later ("Succ" ("Zero")) ("First" ("Zero"))))
   (query (later ("Succ" ("Succ" ("Zero"))) ("Next" ("Succ" ("Zero")) ("First" ("Zero")))))))
!(absent:ask "Members"
  ((prove "Report" ("All" ("C") ("C")) ~> ("Free")) (prove "Report" ("All" ("C") ("A")) ~> ("Free")) (prove "Report" ("All") ~> ("Free"))
   (prove "Report" ("All" ("C") ("A")) ~> ("Mixed" ("One")))))

(= (absent:different)
   ((prove "Answer" ("Same" ("A") ("C")) ~> ("No")) (prove "Answer" ("Same" ("C") ("C")) ~> ("No"))
    (prove "Answer" ("Bodies" (x. ("Both" x ("A"))) (x. ("Both" x ("C")))) ~> ("No"))
    (prove "Answer" ("Bodies" (x. ("Both" x ("A"))) (y. ("Both" y ("A")))) ~> ("No"))))
!(absent:ask "Different" (absent:different))
!(absent:ask "DifferentByJudgments" (absent:different))
(= (absent:equal)
   ((prove "Answer" ("Same" ("A") ("B")) ~> ("Yes")) (prove "Answer" ("Same" ("A") ("C")) ~> ("Yes"))
    (prove "Pair" ("Both" ("A") ("B")) = ("Twice" ("A") ("B"))) (prove "Pair" ("Both" ("A") ("C")) = ("Twice" ("A") ("C")))))
!(absent:ask "Equal" (absent:equal))
!(absent:ask "EqualByJudgments" (absent:equal))

; What is printed reads as the same inference, rewrite or equation again.
(= (absent:printed $module $theory)
   (let (gslt:theory-document $name (gvalue $items $exports $origins $collections $notation) $blocks)
        (gslt:read-theory-in $module $theory ())
     (let* (($value (gvalue $items $exports $origins $collections $notation)) ($c (written:notation $value LNil))
            ($_ (absent:print $c $value $items)))
       (concrete:close $c))))
(= (absent:print $c $value LNil) ())
(= (absent:print $c $value (LCons (item $origin $label $body) $items))
   (let $_ (case $body
             (((dinference $name $context $premises $goal) (println! (written:write-item $c $value (item $origin $label $body))))
              ((dequation $equation) (println! (written:write-item $c $value (item $origin $label $body))))
              ((drewrite $rewrite) (println! (written:write-item $c $value (item $origin $label $body))))
              ($other ())))
     (absent:print $c $value $items)))
!(absent:printed (absent:module) "Table")
!(absent:printed (absent:module) "Scopes")
!(absent:printed (absent:module) "Members")
!(absent:printed (absent:module) "Equal")
!(absent:printed (absent:module) "ValueBefore")
!(absent:printed (absent:words) "Words")
!(absent:printed (absent:words) "Sentences")

; A derivation is kept by a later theory if what it found absent is absent there, too. A map of theories cannot promise this.
(= (absent:carried $name)
   (let (CompiledRoute $map $source $target) (gslt:compile-transform-route (absent:module) "Free" "More" LNil)
     (case (gslt:run-stage-goal $source (derive free ($name)) "budget=32000")
       ((($answer $derivation $evidence $verdict)
         (case (gslt:transport-transform-proof (CompiledRoute $map $source $target) $derivation "budget=32000")
           (((Transported $same) (println! (carried $name)))
            ((gslt:invalid $why $where) (println! (lost $name $why)))
            ($pending (println! $pending)))))
        ($other (println! $other))))))
!(absent:carried "C")
!(absent:carried "B")
(= (absent:map $from $to)
   (case (gslt:check-transform-map ((absent:module) $from) ((absent:module) $to) LNil (interpret (sorts) (operators) (judgments)) "")
     (((TheoryMapWitnesses $source $program $target $images) (println! (map $from $to)))
      ($pending (println! (map $from $to $pending))))))
!(absent:map "Free" "FreeAndMore")
!(absent:map "AllFree" "Free")
!(absent:map "AllFree" "AllFree")

; The candidate can perform the positive constrained call in Numeral.
; Neither direct nor indirect absence follows from a partial computation.
(= (absent:left LNil) ())
(= (absent:left (LCons ($rule $why) $rest)) (let $_ (println! (left-out $rule $why)) (absent:left $rest)))
!(case (gslt:computing-plan (absent:module) "Kernel" LNil "Answers")
   (((ComputingPlan (Compiled $rules $frames $text) $left) (absent:left $left))
    ($other (println! $other))))
; A clause that is left out keeps its conclusion among the inferences,
; so a question that only it could answer stays undecided.
!(case (gslt:computing-inferences (absent:module) "Kernel" LNil "Answers")
   (((ComputingPlan (Compiled $rules $frames $text) $left)
     (absent:each $text (gslt:tuple-list ((query runs ("The" ("One"))) (query runs ("The" ("Name")))
                                          (query runs ("New" ("Name"))) (query runs ("New" ("One")))
                                          (query runs ("Untyped" ("Name")))))))
    ($other (println! $other))))
!(println! (gslt:compile-computing (absent:module) "Kernel" LNil "Answers"))

; The proof checker rechecks its negative guards on the supplied operands.
; An exhausted search is distinct from a suspended search.
(= (absent:decision $text $job)
   (case (stage:answer (str:join "\n" ($text $job)) "budget=32000")
     (((Found $value $_ $_1) (answer $value))
      ((Exhausted $_2) refused)
      ($other $other))))
(= (absent:free $program)
   (let (Compiled $_ $_1 $text) $program
     (map-atom ("A" "B" "C") $name
       (absent:decision $text (gslt:format "(goal (free (\"proof:Free\" ({})) $x) (@ (answer $x)))" (repr $name))))))
!(println! (with-proofs (absent:free (gslt:compile-with-proofs (absent:module) "Free" LNil))))
!(println! (with-proofs (absent:free (gslt:compile-with-proofs (absent:module) "FreeAndMore" LNil))))
!(println! (with-recorded-equality (absent:free (gslt:compile-with-recorded-equality (absent:module) "Free" LNil))))
(= (absent:proofs $theory)
   (let (Compiled $_ $_1 $text) (gslt:compile-with-proofs (absent:module) $theory LNil)
     (println! (with-proofs $theory
       (map-atom ("B" "C") $name
         (absent:decision $text
           (gslt:format "(focus \"Answer\" (x. (\"Same\" (\"A\") ({}))) (r. (@ (answer (@apply r unit)))))" (repr $name))))))))
!(absent:proofs "Equal")
!(absent:proofs "EqualByJudgments")

!(absent:classify "OutputWritten")
!(absent:classify "OutputInCondition")
!(absent:classify "InputMissing")
!(absent:classify "PlaceOfInput")
!(absent:classify "Undeclared")
!(absent:classify "UndeclaredInCondition")
!(absent:classify "AnotherWord")
!(absent:classify "AnotherWordInCondition")
!(absent:classify "WrongSort")
!(absent:classify "NoValue")
!(absent:classify "ValueLater")
!(absent:classify "ValueBefore")
!(absent:classify "NoValueAssumed")
!(absent:classify "Circle")
!(absent:classify "CircleOfTwo")
!(absent:classify "CircleOfSteps")
!(absent:classify "CircleOfEquations")
!(absent:classify "CircleOfResults")
!(absent:classify-in (absent:words) "OutputInWords")
!(absent:classify-in (absent:words) "PlaceWithoutNot")
!(absent:classify-in (absent:words) "TwoReadings")
