; Documents of Megalodon, checked by the program that is computed from the definition of Megalodon's logic.
; Nothing else says that a record is right. Run it in its own directory, with the file of the program as its
; first argument.
;
; small.sexpr and labels.sexpr are right documents. In a row (WHAT VERDICT OLD NEW) the text OLD, which stands
; there once, is replaced by NEW. So a wrong document differs in one place from a right one. In labels.sexpr the
; label of a constant or of a proposition comes again, with other words for the same.
!(import! &self fs)
!(import! &self str)
!(import! &self system)
!(import! &self "../../../lib/mg_session.metta")
!(bind! &definition (new-state ""))
!(let* (((cons $argument $_more) (system:args)) ($path (str:concat $argument "")) ($text (checker:definition $path)))
   (change-state! &definition $text))
(= (checked $source) (let $definition (get-state &definition) (mg-session:check-by $definition $source)))
!(test (checked (File "small.sexpr"))
       (Checked (Accepted 18) (asked 5) (theorems 4) (axioms ("Subq_ref")) (admitted ())))
!(test (checked (File "labels.sexpr"))
       (Checked (Accepted 20) (asked 8) (theorems 2) (axioms ("Subq_ref")) (admitted ())))
; A record that does not parse.
!(test (checked (Lines ("(PRIM 2 \"Empty\" \"Empty\" (SET) 1)" "" "(AXIOM \"é\" )")))
       (Checked (Invalid 3 (NoParse 3 12 (expected Text))) (asked 0) (theorems 0) (axioms ()) (admitted ())))
; A byte that is no text in UTF-8.
!(test (let* (($byte (str:from-bytes (255))) ($line (str:join "" ("(PRIM 2 \"Empty" $byte "\" \"Empty\" (SET) 1)"))))
         (checked (Lines ("" $line))))
       (Checked (NotRead 2 (NoText 2 15)) (asked 0) (theorems 0) (axioms ()) (admitted ())))

; What is said of a text: (Accepted N), or for the record on a line (Invalid LINE kernel), (Invalid LINE
; reader), (Undecided LINE) or (NotRead LINE).
(= (said $text)
   (let* (($lines (str:split "\n" $text)) ((cons $_checked (cons $verdict $_parts)) (checked (Lines $lines))))
     (case $verdict
       (((Invalid $line (NotAdmitted $_what)) (Invalid $line kernel)) ((Invalid $line (NotFormed $_why)) (Invalid $line kernel))
        ((Invalid $line $_why) (Invalid $line reader)) ((Undecided $line $_why) (Undecided $line))
        ((NotRead $line $_what) (NotRead $line)) ($_ $verdict)))))
(= (changes) (
   ("a theorem says something else than its proof shows" (Invalid 17 kernel)
    "(AP (AP (TMH \"Subq\") (PRIM 2)) (PRIM 2)) 10)"
    "(AP (AP (TPAP (TMH \"eq\") (SET)) (PRIM 2)) (PRIM 2)) 10)")
   ("a theorem says more than its proof shows" (Invalid 8 kernel)
    "\"eq_ref_formula\" 1 (AP (TPAP (TMH \"reflexive\") (TPVAR 0)) (TPAP (TMH \"eq\") (TPVAR 0)))"
    "\"eq_ref_formula\" 1 (ALL (PROP) (DB 0))")
   ("a proof cites its own theorem" (Invalid 17 kernel)
    "(PROOF \"Subq_Empty\" (PTMAP (KNOWN \"Subq_ref\") (PRIM 2)))"
    "(PROOF \"Subq_Empty\" (KNOWN \"Subq_Empty\"))")
   ("a proof cites a later theorem" (Invalid 14 kernel)
    "(PROOF \"Empty_Empty\" (PTMAP (PTPAP (KNOWN \"eq_ref\") (SET)) (PRIM 2)))"
    "(PROOF \"Empty_Empty\" (KNOWN \"Subq_Empty\"))")
   ("a theorem has no proof" (Invalid 17 reader)
    "(PROOF \"Subq_Empty\" (PTMAP (KNOWN \"Subq_ref\") (PRIM 2)))\n"
    "")
   ("a proof stands without its theorem" (Invalid 17 reader)
    "(PROOF \"Subq_Empty\""
    "(PROOF \"Empty_Empty\"")
   ("a proof applies a theorem to a value of another type" (Invalid 17 kernel)
    "(PTMAP (KNOWN \"Subq_ref\") (PRIM 2))"
    "(PTMAP (KNOWN \"Subq_ref\") (TMH \"Subq\"))")
   ("a proof uses what it does not assume" (Invalid 8 reader)
    "(DB 1)) (HYP 0))"
    "(DB 1)) (HYP 1))")
   ("a proof assumes something else" (Invalid 11 kernel)
    "(PLAM (AP (AP (TPAP (TMH \"eq\") (TPVAR 0)) (DB 1)) (DB 0))"
    "(PLAM (AP (AP (TPAP (TMH \"eq\") (TPVAR 0)) (DB 0)) (DB 1))")
   ("a proof is over another type" (Invalid 11 kernel)
    "(PROOF \"eq_sym\" (TLAM (TPVAR 0)"
    "(PROOF \"eq_sym\" (TLAM (SET)")
   ("a theorem is taken at no type" (Invalid 14 kernel)
    "(PTPAP (KNOWN \"eq_ref\") (SET))"
    "(KNOWN \"eq_ref\")")
   ("a definition mentions itself" (Invalid 5 kernel)
    "(LAM (AR (TPVAR 0) (AR (TPVAR 0) (PROP))) (ALL (TPVAR 0) (AP (AP (DB 1) (DB 0)) (DB 0)))) 5)"
    "(TPAP (TMH \"reflexive\") (TPVAR 0)) 5)")
   ("a definition has a value of another type" (Invalid 5 kernel)
    "(DEF \"reflexive\" \"reflexive\" 1 (AR (AR (TPVAR 0) (AR (TPVAR 0) (PROP))) (PROP))"
    "(DEF \"reflexive\" \"reflexive\" 1 (AR (AR (TPVAR 0) (AR (TPVAR 0) (PROP))) (SET))")
   ("a definition has a type variable that it does not declare" (Invalid 5 reader)
    "(DEF \"reflexive\" \"reflexive\" 1"
    "(DEF \"reflexive\" \"reflexive\" 0")
   ("an axiom has a type variable that it does not declare" (Invalid 7 kernel)
    "(TMH \"Subq\")) 6)\n"
    "(TMH \"Subq\")) 6)\n(AXIOM \"every\" \"every\" 0 (ALL (TPVAR 0) (ALL (PROP) (IMP (DB 0) (DB 0)))) 6)\n")
   ("an axiom has a type variable" (Accepted 19)
    "(TMH \"Subq\")) 6)\n"
    "(TMH \"Subq\")) 6)\n(AXIOM \"every\" \"every\" 1 (ALL (TPVAR 0) (ALL (PROP) (IMP (DB 0) (DB 0)))) 6)\n")
   ("a definition has seven type variables" (Invalid 3 reader)
    "(DEF \"eq\" \"eq\""
    "(DEF \"it\" \"it\" 7 (AR (TPVAR 0) (TPVAR 0)) (LAM (TPVAR 0) (DB 0)) 2)\n(DEF \"eq\" \"eq\"")
   ("a definition has six type variables" (Accepted 19)
    "(DEF \"eq\" \"eq\""
    "(DEF \"it\" \"it\" 6 (AR (TPVAR 0) (TPVAR 0)) (LAM (TPVAR 0) (DB 0)) 2)\n(DEF \"eq\" \"eq\"")
   ("a parameter has a type variable" (Invalid 3 reader)
    "(DEF \"eq\" \"eq\""
    "(PARAM \"it\" \"it\" 1 (AR (TPVAR 0) (TPVAR 0)) 2)\n(DEF \"eq\" \"eq\"")
   ("a parameter has a type variable that it does not declare" (Invalid 3 reader)
    "(DEF \"eq\" \"eq\""
    "(PARAM \"it\" \"it\" 0 (AR (SET) (TPVAR 0)) 2)\n(DEF \"eq\" \"eq\"")
   ("a parameter has none" (Accepted 19)
    "(DEF \"eq\" \"eq\""
    "(PARAM \"it\" \"it\" 0 (AR (SET) (SET)) 2)\n(DEF \"eq\" \"eq\"")
   ("a primitive has a type variable" (Invalid 3 reader)
    "(DEF \"eq\" \"eq\""
    "(PRIM 3 \"it\" \"it\" (AR (TPVAR 0) (TPVAR 0)) 2)\n(DEF \"eq\" \"eq\"")
   ("a value has an index without a binder" (Invalid 5 reader)
    "(ALL (TPVAR 0) (AP (AP (DB 1) (DB 0)) (DB 0)))) 5)"
    "(ALL (TPVAR 0) (AP (AP (DB 2) (DB 0)) (DB 0)))) 5)")
   ("a constant is defined a second time, otherwise" (Invalid 4 kernel)
    "(DEF \"same\" \"eq\" 1 (AR (TPVAR 0) (AR (TPVAR 0) (PROP))) (LAM (TPVAR 0) (LAM (TPVAR 0) (ALL (AR (TPVAR 0) (AR (TPVAR 0) (PROP))) (IMP (AP (AP (DB 0) (DB 2))"
    "(DEF \"same\" \"eq\" 1 (AR (TPVAR 0) (AR (TPVAR 0) (PROP))) (LAM (TPVAR 0) (LAM (TPVAR 0) (ALL (AR (TPVAR 0) (AR (TPVAR 0) (PROP))) (IMP (AP (AP (DB 0) (DB 1))")
   ("an axiom is no proposition" (Invalid 6 kernel)
    "(AP (TPAP (TMH \"reflexive\") (SET)) (TMH \"Subq\")) 6)"
    "(PRIM 2) 6)")
   ("an axiom mentions a constant that is not there" (Invalid 6 kernel)
    "(TMH \"Subq\")) 6)"
    "(TMH \"Sub\")) 6)")
   ("a constant has another name than its label" (Accepted 18)
    "(PARAM \"Subq\" \"Subq\" 0"
    "(PARAM \"subset\" \"Subq\" 0")
   ("two constants have one name" (Invalid 4 reader)
    "(DEF \"same\" \"eq\""
    "(DEF \"eq\" \"eq\"")
   ("a theorem has the name of a constant" (Invalid 16 reader)
    "(THM \"Subq_Empty\""
    "(THM \"Subq\"")
   ("a theorem is admitted" (Accepted 17)
    "(PROOF \"Subq_Empty\" (PTMAP (KNOWN \"Subq_ref\") (PRIM 2)))\n(QED)"
    "(ADMITTED)")
   ("a proof has a part that is admitted" (Accepted 17)
    "(PROOF \"Subq_Empty\" (PTMAP (KNOWN \"Subq_ref\") (PRIM 2)))\n(QED)"
    "(QEDWITHADMITS)")
   ("nothing is there to be admitted" (Invalid 18 reader)
    "(PROOF \"Subq_Empty\" (PTMAP (KNOWN \"Subq_ref\") (PRIM 2)))\n(QED)"
    "(PROOF \"Subq_Empty\" (PTMAP (KNOWN \"Subq_ref\") (PRIM 2)))\n(ADMITTED)")
   ("a proof has the name of another theorem" (Invalid 17 reader)
    "(PROOF \"Subq_Empty\""
    "(PROOF \"Subq_ref\"")
   ("the last proof is not closed" (Invalid 18 reader)
    "(PTMAP (KNOWN \"Subq_ref\") (PRIM 2)))\n(QED)"
    "(PTMAP (KNOWN \"Subq_ref\") (PRIM 2)))")
   ("another theorem begins before the proof is closed" (Invalid 15 reader)
    "(QED)\n(THM \"Subq_Empty\""
    "(THM \"Subq_Empty\"")
   ("a proof is closed twice" (Invalid 16 reader)
    "(QED)\n(THM \"Subq_Empty\""
    "(QED)\n(QED)\n(THM \"Subq_Empty\"")
   ("a proof is closed, and there is none" (Invalid 6 reader)
    "(AXIOM \"Subq_ref\""
    "(QED)\n(AXIOM \"Subq_ref\"")
   ("it is said what a proof opens and cites" (Accepted 20)
    "(PROOF \"Subq_Empty\""
    "(DELTA \"reflexive\")\n(USESKNOWN \"Subq_ref\")\n(PROOF \"Subq_Empty\"")
   ("a label has quotation marks and brackets in it" (Accepted 18)
    "(THM \"Subq_Empty\" \"Subq_Empty\""
    "(THM \"Subq_Empty\" \"a\\\") (construct \\\"Set\"")
   ("a primitive has another number than its record" (Invalid 14 reader)
    "(PRIM 2 \"Empty\""
    "(PRIM 3 \"Empty\"")
   ("a number is two primitives" (Invalid 2 reader)
    "(PRIM 2 \"Empty\" \"Empty\" (SET) 1)\n"
    "(PRIM 2 \"Empty\" \"Empty\" (SET) 1)\n(PRIM 2 \"Other\" \"Other\" (SET) 1)\n")
   ("a constant is two primitives" (Invalid 2 reader)
    "(PRIM 2 \"Empty\" \"Empty\" (SET) 1)\n"
    "(PRIM 2 \"Empty\" \"Empty\" (SET) 1)\n(PRIM 3 \"Other\" \"Empty\" (SET) 1)\n")
   ("there are two primitives" (Accepted 19)
    "(PRIM 2 \"Empty\" \"Empty\" (SET) 1)\n"
    "(PRIM 2 \"Empty\" \"Empty\" (SET) 1)\n(PRIM 3 \"Other\" \"Other\" (SET) 1)\n")
   ("a primitive has a second name" (Accepted 19)
    "(PRIM 2 \"Empty\" \"Empty\" (SET) 1)\n"
    "(PRIM 2 \"Empty\" \"Empty\" (SET) 1)\n(DEF \"Other\" \"Empty\" 0 (SET) (PRIM 2) 1)\n")
   ("a primitive gets a value" (Invalid 4 reader)
    "(DEF \"eq\" \"eq\""
    "(PARAM \"One\" \"One\" 0 (SET) 2)\n(DEF \"Other\" \"Empty\" 0 (SET) (TMH \"One\") 2)\n(DEF \"eq\" \"eq\"")
   ("the choice operator is the primitive 0 at a type" (Accepted 19)
    "(THM \"eq_ref\""
    "(AXIOM \"some\" \"some\" 0 (AP (AP (TMH \"Subq\") (AP (TPAP (PRIM 0) (SET)) (AP (TMH \"Subq\") (PRIM 2)))) (PRIM 2)) 6)\n(THM \"eq_ref\"")
   ("the choice operator has no type" (Invalid 7 reader)
    "(THM \"eq_ref\""
    "(AXIOM \"some\" \"some\" 0 (AP (AP (TMH \"Subq\") (AP (PRIM 0) (AP (TMH \"Subq\") (PRIM 2)))) (PRIM 2)) 6)\n(THM \"eq_ref\"")
   ("no label is that of the choice operator" (Invalid 7 kernel)
    "(THM \"eq_ref\""
    "(AXIOM \"some\" \"some\" 0 (AP (AP (TMH \"Subq\") (AP (TPAP (TMH \"choice\") (SET)) (AP (TMH \"Subq\") (PRIM 2)))) (PRIM 2)) 6)\n(THM \"eq_ref\"")
   ("a theory has a primitive 0 of its own" (Accepted 20)
    "(THM \"eq_ref\""
    "(PRIM 0 \"wn\" \"wn\" (AR (PROP) (PROP)) 6)\n(AXIOM \"no\" \"no\" 0 (AP (PRIM 0) (ALL (PROP) (DB 0))) 6)\n(THM \"eq_ref\"")
   ("a theorem has the label of an axiom, and says something else" (Invalid 16 kernel)
    "(THM \"Subq_Empty\" \"Subq_Empty\""
    "(THM \"Subq_Empty\" \"Subq_ref\"")
   ("a type for something else than a constant" (NotRead 6)
    "(TPAP (TMH \"reflexive\") (SET)) (TMH \"Subq\")"
    "(TPAP (AP (TMH \"reflexive\") (TMH \"Subq\")) (SET)) (TMH \"Subq\")")
   ("a record is cut off" (Invalid 6 reader)
    "(TMH \"Subq\")) 6)"
    "(TMH \"Subq\"))")
   ("a record has no such form" (Invalid 4 reader)
    "(DEF \"same\""
    "(LET \"same\"")))
(= (changes-of-labels) (
   ("a constant gets a value that rests on it" (Invalid 3 kernel)
    "(LAM (PROP) (DB 0)) 3)"
    "(LAM (PROP) (AP (TMH \"not\") (DB 0))) 3)")
   ("a constant gets a value that mentions it" (Invalid 3 kernel)
    "(LAM (PROP) (DB 0)) 3)"
    "(LAM (PROP) (IMP (AP (TMH \"id\") (DB 0)) (DB 0))) 3)")
   ("a constant gets a value of another type" (Invalid 3 reader)
    "(DEF \"identity\" \"id\" 0 (AR (PROP) (PROP)) (LAM (PROP) (DB 0)) 3)"
    "(DEF \"identity\" \"id\" 0 (AR (SET) (SET)) (LAM (SET) (DB 0)) 3)")
   ("the value of a constant has another type" (Invalid 3 kernel)
    "(LAM (PROP) (DB 0)) 3)"
    "(LAM (SET) (DB 0)) 3)")
   ("a constant gets no value, and a proof needs it" (Invalid 12 kernel)
    "(DEF \"identity\" \"id\" 0 (AR (PROP) (PROP)) (LAM (PROP) (DB 0)) 3)\n(DEF \"Identity\" \"id\" 0 (AR (PROP) (PROP)) (LAM (PROP) (AP (LAM (PROP) (DB 0)) (DB 0))) 4)\n"
    "(PARAM \"identity\" \"id\" 0 (AR (PROP) (PROP)) 3)\n")
   ("a constant gets two values" (Invalid 4 kernel)
    "(AP (LAM (PROP) (DB 0)) (DB 0))) 4)"
    "(ALL (PROP) (DB 0))) 4)")
   ("the second value is no term" (Invalid 4 kernel)
    "(AP (LAM (PROP) (DB 0)) (DB 0))) 4)"
    "(AP (DB 0) (DB 0))) 4)")
   ("a definition says less of its types" (Invalid 8 reader)
    "(DEF \"Const\" \"const\" 2 (AR (TPVAR 0) (AR (TPVAR 1) (TPVAR 0)))"
    "(DEF \"Const\" \"const\" 1 (AR (TPVAR 0) (AR (TPVAR 0) (TPVAR 0)))")
   ("a definition takes its types the other way round" (Invalid 8 kernel)
    "(TPAP (TPAP (TMH \"const\") (TPVAR 0)) (TPVAR 1))"
    "(TPAP (TPAP (TMH \"const\") (TPVAR 1)) (TPVAR 0))")
   ("an axiom has the label of another one, and says something else" (Invalid 10 kernel)
    "(AP (LAM (SET) (AP (AP (TMH \"subq\") (DB 0)) (DB 0))) (DB 0))) 10)"
    "(ALL (PROP) (DB 0))) 10)")
   ("an axiom has the label of another one, for all types" (Invalid 10 reader)
    "(AXIOM \"Included_ref\" \"subq_ref\" 0"
    "(AXIOM \"Included_ref\" \"subq_ref\" 1")
   ("a theorem has the label of an axiom, and its proof cites no proposition" (Invalid 17 kernel)
    "(TLAM (SET) (PTMAP (KNOWN \"subq_ref\") (DB 0)))"
    "(TLAM (SET) (PTMAP (KNOWN \"subq\") (DB 0)))")
   ("what is admitted has the label of a theorem, and says something else" (Invalid 19 kernel)
    "(IMP (DB 1) (DB 0)))) (DB 0)) (AP (TMH \"id\") (DB 0)))) 13)"
    "(IMP (DB 1) (DB 0)))) (AP (TMH \"id\") (DB 0))) (AP (TMH \"not\") (DB 0)))) 13)")))
(= (each-change $file $table)
   (let* ((($what $verdict $old $new) (superpose $table)) ($text (fs:read-text $file))
          ($parts (str:split $old $text)) ($changed (str:join $new $parts)) ($said (said $changed)))
     (if (and (== (size-atom $parts) 2) (== $said $verdict)) right ($what $said))))
; How many rows came out as they say, and those that did not.
(= (tally $results)
   (let* (($wrong (collapse (let $r (superpose $results) (if (== $r right) (empty) $r))))
          ($n (- (size-atom $results) (size-atom $wrong))))
     ($n $wrong)))
; Separate the mathematical verdicts from the usual retry allowance.
; The deepest failed proof has many distinct continuations to exhaust.
!(test (let* (($usual (get-state &checker:second-budget))
              ($_more (change-state! &checker:second-budget 800000))
              ($results (tally (collapse (each-change "small.sexpr" (changes)))))
              ($_back (change-state! &checker:second-budget $usual)))
         $results) (53 ()))
!(test (let $table (changes-of-labels) (tally (collapse (each-change "labels.sexpr" $table)))) (13 ()))

; A theorem without a proof is not hidden.
(= (with-last $ending)
   (let* (($text (fs:read-text "small.sexpr")) ((cons $before $_last) (str:split "(PROOF \"Subq_Empty\"" $text))
          ($whole (str:concat $before $ending)))
     (str:split "\n" $whole)))
!(test (let $lines (with-last "(ADMITTED)") (checked (Lines $lines)))
       (Checked (Accepted 17) (asked 4) (theorems 3) (axioms ("Subq_ref")) (admitted ("Subq_Empty"))))
; A proof that needs more than the first type and the first form of a term is found, and that there is none is
; shown, in a second search. If this one ends too early, then nothing is known.
(= (with-second-budget $units $what)
   (let* (($_few (change-state! &checker:second-budget $units)) ($table (changes))
          ($wrong (collapse (let (($what $_verdict $old $new) $text)
                               ((superpose $table) (fs:read-text "small.sexpr"))
                               (said (str:join $new (str:split $old $text))))))
          ($_usual (change-state! &checker:second-budget 100000)))
     $wrong))
; Compare the same bad proof through both executable images. The
; declaration search can finish within the usual confirmation budget.
!(test (with-second-budget 10 "a proof assumes something else") ((Undecided 11)))
!(test (with-second-budget 100000 "a proof assumes something else") ((Invalid 11 kernel)))
!(test (let* (($usual (get-state &definition))
              ($path (str:concat (get-state &checker:beside) ".tcalc"))
              ((typed $code $ports) (checker:definition $path))
              ($_install (change-state! &definition (typed $code $ports)))
              ($status (with-second-budget 100000 "a proof assumes something else"))
              ($_restore (change-state! &definition $usual)))
         $status)
       ((Undecided 11)))
!(test (with-second-budget 0 "a theorem says something else than its proof shows") ((Undecided 17)))
!(test (with-second-budget 10 "a theorem says something else than its proof shows") ((Undecided 17)))
; A question that meets the budget is no verdict on the document, and a program of another logic is none.
!(test (let* (($_small (change-state! &checker:budget 50)) ($said (checked (File "small.sexpr")))
              ($_usual (change-state! &checker:budget 1000000000)))
         $said)
       (Checked (Limit 4 budget) (asked 1) (theorems 0) (axioms ()) (admitted ())))
!(test (let* (((cons $checked (cons (cons $verdict $_why) $_parts))
               (mg-session:check-by "(budget 100000) (result-sort \"A\" \"Sort\")" (File "small.sexpr"))))
         ($checked $verdict))
       (Checked NoProgram))
; A record counts only if there is exactly one answer for it.
(= (no-answer $line) (if (== $line "b") (empty) true))
(= (two-answers $line) (if (== $line "b") (superpose (true true)) true))
(= (an-answer $line) true)
!(test (checker:each-line (Lines ("a" "b" "c")) an-answer) done)
!(test (checker:each-line (Lines ("a" "b" "c")) no-answer) NoAnswer)
!(test (checker:each-line (Lines ("a" "b" "c")) two-answers) NoAnswer)
