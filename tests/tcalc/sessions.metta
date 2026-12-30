; Sessions of the transform calculus (docs/tcalc.md, section 9): each thing
; that is right, and beside it what is almost the same and wrong.
!(import! &self tcalc)

; The logic: P has the two objects a and (s x), N has none that can be written,
; T are the statements. Judgments and inferences have numbers in a derivation:
; ok is judgment 0, known is judgment 1, and an inference has the number in its name.
(= (logic)
   ((budget 20000) (step one) (native-binder lam) (seen "a")
    (result-sort "P" "Sort") (result-sort "N" "Sort") (result-sort "T" "Sort")
    (result-sort Arrow "Sort") (congruence Arrow 0 "Sort") (congruence Arrow 1 "Sort")
    (result-sort "a" "P") (telescope "s" (Pi ("P") (x. (result ("P")))))
    (telescope "p" (Pi ("P") (x. (result ("T")))))
    (telescope "n" (Pi ("N") (x. (result ("T")))))
    (telescope "same" (Pi "Sort" (A. (Pi A (x. (Pi A (y. (result ("T")))))))))
    (telescope "imp" (Pi ("T") (x. (Pi ("T") (y. (result ("T")))))))
    (telescope "all" (Pi (Arrow ("P") ("T")) (f. (result ("T")))))
    (result-sort "absurd" "T") (result-sort "inhabited" "T")
    (mode ok (in 0) (out) (sorts "T")) (family ok ok)
    (mode known (in 0) (out) (sorts "P"))
    (infer 0-p (($x ("P"))) --- (ok ("p" $x)))
    (infer 1-n (($x ("N"))) --- (ok ("n" $x)))
    (infer 2-inhabited (($x ("N"))) (ok ("n" $x)) --- (ok ("inhabited")))
    (infer 3-imp (($x ("T")) ($y ("T"))) (with (ok $x) (ok $y)) --- (ok ("imp" $x $y)))
    (infer 4-mp (($x ("T")) ($y ("T"))) (ok ("imp" $x $y)) (ok $x) --- (ok $y))
    (infer 5-all (($f (Arrow ("P") ("T")))) (fresh ($x ("P")) (ok (@apply $f $x))) --- (ok ("all" $f)))
    (infer 6-at (($f (Arrow ("P") ("T"))) ($x ("P"))) (ok ("all" $f)) --- (ok (@apply $f $x)))
    (infer 7-seen (read (seen $c)) --- (ok ("p" ("s" ("a")))))
    (infer 8-other (($x ("P")) ($y ("P"))) (check (apart $x $y)) --- (ok ("imp" ("p" $x) ("p" $y))))
    (infer 9-without (($x ("T"))) (reset (ok) (ok $x)) --- (ok ("imp" ("absurd") $x)))
    (infer 10-never (($x ("T"))) (absent (ok ("absurd"))) --- (ok ("imp" ("absurd") $x)))
    (infer 11-known --- (known ("a")))))

; Each example asks one operation, written without the session and `tcalc:`,
; and says what it answers, with `refused` for an Error.
(: perform (-> %Undefined% Atom %Undefined%))
(= (perform $s (terms $table $first $entries)) (tcalc:terms $s $table $first $entries))
(= (perform $s (input $operation)) (tcalc:input $s $operation))
(= (perform $s (release $table $numbers)) (tcalc:release $s $table $numbers))
(= (perform $s (given $label $statement)) (tcalc:given $s $label $statement))
(= (perform $s (lemma $label $derivation)) (tcalc:lemma $s $label $derivation))
(= (perform $s (prove $judgment $derivation)) (tcalc:prove $s $judgment $derivation))
(= (perform $s (submit $table $judgment $text)) (tcalc:submit $s $table $judgment $text))
(= (perform $s (line $label)) (tcalc:line $s $label))
(= (perform $s (extend $constructor $statements)) (tcalc:extend $s $constructor $statements))
(= (perform $s (ask $table $question)) (tcalc:ask $s $table $question))
(= (perform $s (refusals $table $question)) (tcalc:refusals $s $table $question))
(= (perform $s (fire $table $command)) (tcalc:fire $s $table $command))
(= (perform $s (command $form)) (tcalc:command $s $form))
(= (perform $s facts) (tcalc:facts $s))

(: compared (-> Atom Atom %Undefined%))
(= (compared $got $expected) (if (== $got $expected) right (wrong $got expected $expected)))

(: answers (-> Atom Atom %Undefined%))
(= (answers $operation $expected)
   (case (perform (session) $operation)
     (((Error $form $message) (if (== $expected refused) right (wrong $message expected $expected)))
      ($answer (compared $answer $expected)))))

!(bind! &session (new-state none))
!(change-state! &session (let $program (logic) (tcalc:open $program "")))
(= (session) (get-state &session))

; A later use of row 2 also preserves the two rows it reaches, even
; when the digits of its number straddle the two input chunks. An
; unrepresentable source value belongs to the caller, and protects
; any row it may refer to, here 3. A cut does not
; release anything, and storage cannot be used to enter logical terms.
!(answers (input (scan "0\n1\n2\n3\n4\n5\n6\n00")) stored)
!(answers (input (scan "2")) stored)
!(answers (input (finish)) stored)
!(answers (input (scan "3")) refused)
!(answers (input (put 0 (leaf "𝟙"))) stored)
!(answers (input (put 0 (overwritten))) refused)
!(answers (input (put 1 (pair 0 ()))) stored)
!(answers (input (put 2 (node (1) 0))) stored)
!(answers (input (put 3 (word "a\x00b"))) stored)
!(answers (input (put 4 (large 1073741824 (link 3)))) external)
!(answers (input (put 5 (link 0))) stored)
!(answers (input (put 6 (link 0))) stored)
!(answers (input (keep 5)) stored)
!(answers (input (at 7)) refused)
!(answers (input (at 4)) external)
!(answers (input (cut 7)) (4 6))
!(answers (input (more)) ())
!(answers (input (at 0)) (row (leaf "𝟙")))
!(answers (input (at 1)) (row (pair 0 ())))
!(answers (input (at 3)) (row (word "a\x00b")))
!(answers (input (cut 4)) refused)
!(answers (terms unseen 0 ((of input 0))) refused)

; ---- The names of judgments

; A judgment can be called as a text, and it has to be if it has the name of a computation.
!(bind! &prover (new-state none))
!(change-state! &prover (tcalc:open
   ((step one) (native-binder lam) (result-sort "T" "Sort") (result-sort "a" "T") (result-sort "b" "T")
    (mode prove (in 0) (out 1) (sorts "T" "T")) (family prove prove)
    (infer AB --- (prove ("a") ("b")))) ""))
(= (prover $operation)
   (case (perform (get-state &prover) $operation) (((Error $form $message) refused) ($answer $answer))))
!(let $answer (prover (ask t ("prove" ("a")))) (compared $answer (asked answered (terms t 1 "b" (app "@tuple" 1)) (2))))
!(let $answer (prover (ask t (prove ("a") ("b")))) (compared $answer (asked answered (terms t 3))))
!(let $answer (prover (ask t ("prove" ("b")))) (compared $answer (asked refused (terms t 3))))
!(let $answer (prover (ask t ("proves" ("a")))) (compared $answer refused))
!(let $answer (prover (ask t (proves ("a")))) (compared $answer refused))
!(let $answer (prover (given ba ("prove" ("b") ("a")))) (compared $answer (given ba)))
!(let $answer (prover (line ba)) (compared $answer (line ba (sequent (context) ("prove" ("b") ("a"))))))
!(let $answer (prover (given ab ("proves" ("a") ("b")))) (compared $answer refused))

; ---- Equations and parameters as hypotheses

; They are written in the way in which they can be given.
!(bind! &claims (new-state none))
!(change-state! &claims (tcalc:open
   ((step one) (native-binder lam) (object-signature) (result-sort "T" "Sort") (result-sort "a" "T") (result-sort "b" "T")
    (mode ok (in 0) (out) (sorts "T")) (family ok ok) (family same (prove))
    (parameter moved 1 (context (binding @0 "T") (binding @1 "T") (given (ok @0))) (ok @1))) ""))
(= (claims $operation)
   (case (perform (get-state &claims) $operation) (((Error $form $message) refused) ($answer $answer))))
!(let $answer (claims (given l (sequent (context (binding @0 "T") (given (same "T" @0 = ("a"))) (given (moved @0))) (ok @0))))
   (compared $answer (given l)))
!(let $answer (claims (line l))
   (compared $answer (line l (sequent (context (binding @0 "T") (given (same "T" @0 = ("a"))) (given (moved @0))) (ok @0)))))
!(let $answer (claims (given step (sequent (context (given (same "T" ("a") ~>* ("b")))) (ok ("b"))))) (compared $answer (given step)))
!(let $answer (claims (line step)) (compared $answer (line step (sequent (context (given (same "T" ("a") ~>* ("b")))) (ok ("b"))))))
!(let $answer (claims (given other (sequent (context (given (same "T" ("a") ("b")))) (ok ("b"))))) (compared $answer refused))

; ---- Tables of terms

!(answers (terms t 1 ((name 0) (app "@tuple" "P") (app "@tuple" "p" 1) (abstract 1 3) (app "@tuple" "all" 4)))
   (terms t 6))
; the first number is the next one, a new table can begin anywhere
!(answers (terms t 5 ((app "@tuple" "a"))) refused)
!(answers (terms t 7 ((app "@tuple" "a"))) refused)
!(answers (terms t 6 ((app "@tuple" "a"))) (terms t 7))
!(answers (terms far 1000 ((app "@tuple" "a") (app "@tuple" "p" 1000))) (terms far 1002))
; parts in place, and entries of another table
!(answers (terms t 7 ((app "@tuple" "imp" (app "@tuple" "p" (app "@tuple" "s" 6)) (of far 1001)))) (terms t 8))
; also of the table that the same call begins, and of no later entry
!(answers (terms begun 1 ((app "@tuple" "a") (app "@tuple" "p" (of begun 1)))) (terms begun 3))
!(answers (terms begins 1 ((app "@tuple" "p" (of begins 1)) (app "@tuple" "a"))) refused)
!(answers (terms begins 1 ((app "@tuple" "a") (app "@tuple" "p" (of begins 2)))) refused)
!(answers (terms begins 1 ((app "@tuple" "a") (app "@tuple" "p" (of begins 1)))) (terms begins 3))
; an entry is written before it is used, in this table and in another one
!(answers (terms t 8 ((app "@tuple" "p" 8))) refused)
!(answers (terms t 8 ((app "@tuple" "p" (of far 1002)))) refused)
!(answers (terms t 8 ((app "@tuple" "p" (of nowhere 1)))) refused)
!(answers (terms t 8 ((app "@tuple" "p" (of far 1000.0)))) refused)
!(answers (terms t 8 ((app "@tuple" "p" -1))) refused)
; all entries or none: the first one of these is right
!(answers (terms t 8 ((app "@tuple" "s" 6) (app "@tuple" "p" 77))) refused)
!(answers (terms t 8 ((app "@tuple" "s" 6))) (terms t 9))
; the body of an abstraction at a closed term: entry 4 is (x. ("p" x)), entry 9 is ("p" ("a"))
!(answers (terms t 9 ((at 4 6) (at (abstract 1 (app "@tuple" "imp" 3 (app "@tuple" "all" (lam (app "@tuple" "p" 1))))) (app "@tuple" "s" 6)))) (terms t 11))
!(answers (prove (ok (of t 9)) (derivation (inference (sequent 0 (arguments ("p" ("a"))) (context)) 0))) (proof checked))
!(answers (prove (ok (of t 9)) (derivation (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) 0))) (proof invalid))
!(answers (given at-s (ok (of t 10))) (given at-s))
!(answers (line at-s) (line at-s (sequent (context) (ok ("imp" ("p" ("s" ("a"))) ("all" (lam ("p" ("s" ("a"))))))))))
; what is written says the same when it is read again, also a binder that nothing uses
!(answers (given at-s-again (ok ("imp" ("p" ("s" ("a"))) ("all" (lam ("p" ("s" ("a")))))))) (given at-s-again))
!(answers (prove (ok (of t 10)) (derivation (inference (sequent 0 (arguments (of t 10)) (context)) (line at-s-again)))) (proof checked))
!(answers (given below (ok (app "@tuple" "all" (lam 1)))) refused)
!(answers (terms below 1 ((app "@tuple" "all" (lam (app "@tuple" "imp" (app "@tuple" "p" (bound 0)) (app "@tuple" "all" (lam (app "@tuple" "p" (bound 1))))))))) (terms below 2))
!(answers (given below (ok (of below 1))) (given below))
!(answers (line below) (line below (sequent (context) (ok ("all" (lam ("imp" ("p" ^0) ("all" (lam ("p" ^1))))))))))
!(answers (prove (ok ("all" (y. ("imp" ("p" y) ("all" (lam ("p" y))))))) (derivation (inference (sequent 0 (arguments (of below 1)) (context)) (line below))))
   (proof checked))
!(answers (prove (ok ("all" (y. ("imp" ("p" y) ("all" (z. ("p" z))))))) (derivation (inference (sequent 0 (arguments (of below 1)) (context)) (line below))))
   (proof invalid))
; at the term that it was made from it is the body again
!(answers (terms t 11 ((at (abstract 6 7) 6))) (terms t 12))
!(answers (given at-a (ok (of t 11))) (given at-a))
!(answers (line at-a) (line at-a (sequent (context) (ok ("imp" ("p" ("s" ("a"))) ("p" ("a")))))))
; Open a body against the preceding entries of a table, oldest first.
; The inner binder remains in scope. A released unused image is harmless.
!(answers (terms env 8 ((of t 6) (of t 8) (of t 6) (bound 0))) (terms env 12))
!(answers (release env (9)) (released env))
!(answers (terms scope 1 ((instantiate env 8 3 (app "@tuple" "all" (lam (app "@tuple" "imp" (app "@tuple" "p" (bound 3)) (app "@tuple" "p" (bound 0)))))))) (terms scope 2))
!(answers (given scoped (ok (of scope 1))) (given scoped))
!(answers (line scoped) (line scoped (sequent (context) (ok ("all" (lam ("imp" ("p" ("a")) ("p" ^0))))))))
!(answers (terms scope 2 ((instantiate env 8 3 (bound 1)))) refused)
!(answers (terms scope 2 ((instantiate env 8 3 (bound 3)))) refused)
!(answers (terms scope 2 ((instantiate env 8 4 (bound 0)))) refused)
!(answers (terms scope 2 ((instantiate env 8 5 (bound 0)))) refused)
!(answers (terms scope 2 ((instantiate env 8 0 (bound 0)))) refused)
!(answers (terms scope 2 ((of t 6) (of t 8) (instantiate scope 2 2 (app "@tuple" "p" (bound 0))))) (terms scope 5))
!(answers (given newest (ok (of scope 4))) (given newest))
!(answers (line newest) (line newest (sequent (context) (ok ("p" ("s" ("a")))))))
; a term that is no abstraction, an argument with an index of its own, one argument
!(answers (terms t 12 ((at 3 6))) refused)
!(answers (terms t 12 ((at 6 6))) refused)
!(answers (terms t 12 ((at 4 (bound 0)))) refused)
!(answers (terms t 12 ((lam (at 4 (bound 0))))) refused)
!(answers (terms t 12 ((at 4))) refused)
!(answers (terms t 12 ((at 4 6 6))) refused)
!(answers (terms t 12 ((abstract (bound 0) 3))) refused)

; ---- Lines that are taken as they stand

!(answers (given (axiom 1) (ok ("n" ((Free "N") "x")))) (given (axiom 1)))
; a label is given once, whatever it says
!(answers (given (axiom 1) (ok ("n" ((Free "N") "x")))) refused)
!(answers (given (axiom 1) (ok ("p" ("a")))) refused)
!(answers (line (axiom 1)) (line (axiom 1) (sequent (context) (ok ("n" ((Free "N") "x"))))))
!(answers (line (axiom 2)) (line (axiom 2) none))
; names and hypotheses stand in the context, a name before what mentions it
!(answers (given (axiom 2) (sequent (context (binding @0 ("P")) (given (ok ("p" @0)))) (ok ("p" ("s" @0)))))
   (given (axiom 2)))
!(answers (given (axiom 3) (sequent (context (given (ok ("p" @0))) (binding @0 ("P"))) (ok ("p" ("s" @0))))) refused)
!(answers (given (axiom 3) (sequent (context (binding @0 ("P"))) (ok ("p" @1)))) refused)
!(answers (given (axiom 3) (ok ("p" @0))) refused)
!(answers (given (axiom 3) (ok (of t 3))) refused)
!(answers (given (axiom 3) (sequent (context (binding (of t 1) (of t 2))) (ok (of t 3)))) (given (axiom 3)))
; a statement is formed: its sorts, and a name at two sorts
!(answers (given (axiom 4) (ok ("p" ("p" ("a"))))) refused)
!(answers (given (axiom 4) (sequent (context (binding @0 ("N"))) (ok ("p" @0)))) refused)
!(answers (given (axiom 4) (sequent (context (binding @0 ("N")) (binding @0 ("P"))) (ok ("p" @0)))) refused)
; a name can be a sort
!(answers (given same (sequent (context (binding @0 "Sort") (binding @1 @0)) (ok ("same" @0 @1 @1)))) (given same))
!(answers (given (axiom 4) (sequent (context (binding @0 "Sort") (binding @1 ("P"))) (ok ("same" @0 @1 @1)))) refused)

; ---- Lemmas

!(answers (lemma every (derivation (inference (sequent 0 (arguments ("p" @0)) (context (binding @0 ("P")))) 0)))
   (lemma every checked))
; a used label, also that of a lemma
!(answers (lemma every (derivation (inference (sequent 0 (arguments ("p" @0)) (context (binding @0 ("P")))) 0))) refused)
!(answers (lemma (axiom 1) (derivation (inference (sequent 0 (arguments ("p" @0)) (context (binding @0 ("P")))) 0))) refused)
; a name of the statement that its sequent does not have, or has at another sort
!(answers (lemma bad (derivation (inference (sequent 0 (arguments ("p" @0)) (context)) 0))) (lemma bad invalid))
!(answers (lemma bad (derivation (inference (sequent 0 (arguments ("p" @0)) (context (binding @1 ("P")))) 0))) (lemma bad invalid))
!(answers (lemma bad (derivation (inference (sequent 0 (arguments ("p" @0)) (context (binding @0 ("N")))) 0))) (lemma bad invalid))
; what was refused is no line and leaves its label free
!(answers (line bad) (line bad none))
!(answers (lemma bad (derivation (inference (sequent 0 (arguments ("p" ("a"))) (context)) 1))) (lemma bad invalid))
!(answers (lemma bad (derivation (inference (sequent 0 (arguments ("p" ("a"))) (context)) 0))) (lemma bad checked))
; hypotheses: what is assumed stands in the statement
!(answers (lemma assumed (derivation (assumption (sequent 0 (arguments ("absurd")) (context (hypothesis 0 0 (arguments ("absurd"))))) 1)))
   (lemma assumed checked))
!(answers (line assumed) (line assumed (sequent (context (given (ok ("absurd")))) (ok ("absurd")))))
!(answers (prove (ok ("absurd")) (derivation (assumption (sequent 0 (arguments ("absurd")) (context (hypothesis 0 0 (arguments ("absurd"))))) 1)))
   (proof invalid))
; the object x of a sort without objects belongs to a statement that mentions it
!(answers (lemma mentioned (derivation (inference (sequent 0 (arguments ("n" ((Free "N") "x"))) (context)) 1)))
   (lemma mentioned checked))
!(answers (lemma empty (derivation (inference (sequent 0 (arguments ("n" ((Free "N") "x"))) (context)) 1)
                                                        (inference (sequent 0 (arguments ("inhabited")) (context)) 2 (parents 1))))
   (lemma empty invalid))
!(answers (lemma empty (derivation (inference (sequent 0 (arguments ("n" @0)) (context (binding @0 ("N")))) 1)
                                                        (inference (sequent 0 (arguments ("inhabited")) (context (binding @0 ("N")))) 2 (parents 1))))
   (lemma empty checked))
!(answers (prove (ok ("inhabited")) (derivation (inference (sequent 0 (arguments ("n" ((Free "N") "x"))) (context)) (line mentioned))
                                                                    (inference (sequent 0 (arguments ("inhabited")) (context)) 2 (parents 1))))
   (proof invalid))
!(answers (prove (ok ("inhabited")) (derivation (inference (sequent 0 (arguments ("inhabited")) (context)) (line empty ((Free "N") "x")))))
   (proof invalid))
; also after a question that mentions it
!(answers (ask questions (ok ("n" ((Free "N") "x")))) (asked answered (terms questions 1)))
!(answers (prove (ok ("inhabited")) (derivation (inference (sequent 0 (arguments ("inhabited")) (context)) (line empty ((Free "N") "x")))))
   (proof invalid))
!(answers (prove (ok ("n" ((Free "N") "x"))) (derivation (inference (sequent 0 (arguments ("n" ((Free "N") "x"))) (context)) (line mentioned))))
   (proof checked))

; ---- A line is cited with values for its names and steps for its hypotheses

!(answers (prove (ok ("p" ("s" ("a")))) (derivation (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) (line every ("s" ("a"))))))
   (proof checked))
; another value, no value, a value too many, a line that is not there
!(answers (prove (ok ("p" ("s" ("a")))) (derivation (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) (line every ("a"))))) (proof invalid))
!(answers (prove (ok ("p" ("s" ("a")))) (derivation (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) (line every)))) refused)
!(answers (prove (ok ("p" ("s" ("a")))) (derivation (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) (line every ("s" ("a")) ("a"))))) refused)
!(answers (prove (ok ("p" ("s" ("a")))) (derivation (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) (line nobody ("s" ("a")))))) refused)
; the sort of a value, also where the statement does not show it
!(answers (given unused (sequent (context (binding @0 ("N"))) (ok ("absurd")))) (given unused))
!(answers (prove (ok ("absurd")) (derivation (inference (sequent 0 (arguments ("absurd")) (context)) (line unused ("a"))))) (proof invalid))
!(answers (prove (ok ("same" ("P") ("a") ("a"))) (derivation (inference (sequent 0 (arguments ("same" ("P") ("a") ("a"))) (context)) (line same ("P") ("a")))))
   (proof checked))
!(answers (prove (ok ("same" ("N") ("a") ("a"))) (derivation (inference (sequent 0 (arguments ("same" ("N") ("a") ("a"))) (context)) (line same ("N") ("a")))))
              refused)
; a name of the citing sequent can be a value, another name cannot
!(answers (lemma at-3 (derivation (inference (sequent 0 (arguments ("p" ("s" @3))) (context (binding @3 ("P")))) (line every ("s" @3)))))
   (lemma at-3 checked))
!(answers (lemma at-4 (derivation (inference (sequent 0 (arguments ("absurd")) (context (binding @3 ("P")))) (line unused @4)))) (lemma at-4 invalid))
; a hypothesis: its step, no step, two steps, another step
!(answers (prove (ok ("p" ("s" ("a"))))
                 (derivation (inference (sequent 0 (arguments ("p" ("a"))) (context)) 0)
                             (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) (line (axiom 2) ("a")) (parents 1)))) (proof checked))
!(answers (prove (ok ("p" ("s" ("a"))))
                 (derivation (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) (line (axiom 2) ("a"))))) (proof invalid))
!(answers (prove (ok ("p" ("s" ("a"))))
                 (derivation (inference (sequent 0 (arguments ("p" ("a"))) (context)) 0)
                             (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) (line (axiom 2) ("a")) (parents 1 1)))) (proof invalid))
!(answers (prove (ok ("p" ("s" ("a"))))
                 (derivation (inference (sequent 0 (arguments ("p" ("s" ("s" ("a"))))) (context)) 0)
                             (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) (line (axiom 2) ("a")) (parents 1)))) (proof invalid))
; two hypotheses in their order
!(answers (lemma two (derivation (inference (sequent 0 (arguments ("p" ("a"))) (context (hypothesis 0 0 (arguments ("absurd"))) (hypothesis 0 0 (arguments ("inhabited"))))) 0)))
   (lemma two checked))
!(answers (lemma from-two (derivation
                 (assumption (sequent 0 (arguments ("absurd")) (context (hypothesis 0 0 (arguments ("absurd"))) (hypothesis 0 0 (arguments ("inhabited"))))) 1)
                 (assumption (sequent 0 (arguments ("inhabited")) (context (hypothesis 0 0 (arguments ("absurd"))) (hypothesis 0 0 (arguments ("inhabited"))))) 2)
                 (inference (sequent 0 (arguments ("p" ("a"))) (context (hypothesis 0 0 (arguments ("absurd"))) (hypothesis 0 0 (arguments ("inhabited"))))) (line two) (parents 1 2))))
   (lemma from-two checked))
!(answers (lemma from-two-again (derivation
                 (assumption (sequent 0 (arguments ("absurd")) (context (hypothesis 0 0 (arguments ("absurd"))) (hypothesis 0 0 (arguments ("inhabited"))))) 1)
                 (assumption (sequent 0 (arguments ("inhabited")) (context (hypothesis 0 0 (arguments ("absurd"))) (hypothesis 0 0 (arguments ("inhabited"))))) 2)
                 (inference (sequent 0 (arguments ("p" ("a"))) (context (hypothesis 0 0 (arguments ("absurd"))) (hypothesis 0 0 (arguments ("inhabited"))))) (line two) (parents 2 1))))
   (lemma from-two-again invalid))
; a name that an inference opens is no name of the statement that cites
!(answers (prove (ok ("all" (x. ("p" ("s" x)))))
                 (derivation (inference (sequent 0 (arguments ("p" ("s" @0))) (context (binding @0 ("P")))) (line every ("s" @0)))
                             (inference (sequent 0 (arguments ("all" (x. ("p" ("s" x))))) (context)) 5 (fresh 0 1) (parents 1)))) (proof checked))
!(answers (prove (ok ("all" (x. ("p" ("s" x)))))
                 (derivation (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context (binding @0 ("P")))) (line every ("s" ("a"))))
                             (inference (sequent 0 (arguments ("all" (x. ("p" ("s" x))))) (context)) 5 (fresh 0 1) (parents 1)))) (proof invalid))

; ---- Proofs

; exactly this judgment, without names
!(answers (prove (ok ("p" ("a"))) (derivation (inference (sequent 0 (arguments ("p" ("a"))) (context)) 0))) (proof checked))
!(answers (prove (ok ("p" ("s" ("a")))) (derivation (inference (sequent 0 (arguments ("p" ("a"))) (context)) 0))) (proof invalid))
!(answers (prove (ok ("p" @0)) (derivation (inference (sequent 0 (arguments ("p" @0)) (context (binding @0 ("P")))) 0))) refused)
!(answers (prove (ok ("p" ("a"))) (derivation (inference (sequent 0 (arguments ("p" ("a"))) (context (binding @0 ("P")))) 0))) (proof invalid))
; a value that nothing determines has to be given
!(answers (prove (ok ("p" ("a"))) (derivation (inference (sequent 0 (arguments ("all" (x. ("p" x)))) (context)) (line all-p))
                                                                  (inference (sequent 0 (arguments ("p" ("a"))) (context)) 6 (parents 1)))) refused)
!(answers (given all-p (ok ("all" (x. ("p" x))))) (given all-p))
!(answers (prove (ok ("p" ("a"))) (derivation (inference (sequent 0 (arguments ("all" (x. ("p" x)))) (context)) (line all-p))
                                                                  (inference (sequent 0 (arguments ("p" ("a"))) (context)) 6 (parents 1)))) (proof undecided))
!(answers (prove (ok ("p" ("a"))) (derivation (inference (sequent 0 (arguments ("all" (x. ("p" x)))) (context)) (line all-p))
                                                                  (inference (sequent 0 (arguments ("p" ("a"))) (context)) (instance 6 (0 (x. ("p" x))) (1 ("a"))) (parents 1)))) (proof checked))
!(answers (prove (ok ("p" ("a"))) (derivation (inference (sequent 0 (arguments ("all" (x. ("p" x)))) (context)) (line all-p))
                                                                  (inference (sequent 0 (arguments ("p" ("a"))) (context)) (instance 6 (0 (x. ("p" x))) (1 ("s" ("a")))) (parents 1)))) (proof invalid))

; ---- What need not stay true when names get values proves a judgment and is no lemma

; the store
!(answers (prove (ok ("p" ("s" ("a")))) (derivation (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) 7 (reads 1)))) (proof checked))
!(answers (prove (ok ("p" ("s" ("a")))) (derivation (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) 7 (reads 2)))) (proof invalid))
!(answers (lemma seen (derivation (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) 7 (reads 1)))) (lemma seen needs-obligations))
; two terms that differ now and can become equal, and two that differ at all values
!(answers (lemma differ (derivation (inference (sequent 0 (arguments ("imp" ("p" @0) ("p" @1))) (context (binding @0 ("P")) (binding @1 ("P")))) 8)))
   (lemma differ undecided))
!(answers (lemma differ (derivation (inference (sequent 0 (arguments ("imp" ("p" ("a")) ("p" ("s" @0)))) (context (binding @0 ("P")))) 8)))
   (lemma differ checked))
!(answers (prove (ok ("imp" ("p" ("a")) ("p" ("a")))) (derivation (inference (sequent 0 (arguments ("imp" ("p" ("a")) ("p" ("a")))) (context)) 8)))
   (proof invalid))
; an assumption that is taken away
!(answers (prove (ok ("imp" ("absurd") ("p" ("a")))) (derivation (inference (sequent 0 (arguments ("p" ("a"))) (context)) 0)
                                                                                     (inference (sequent 0 (arguments ("imp" ("absurd") ("p" ("a")))) (context)) 9 (parents 1)))) (proof checked))
!(answers (lemma without (derivation (inference (sequent 0 (arguments ("p" ("a"))) (context)) 0)
                                                         (inference (sequent 0 (arguments ("imp" ("absurd") ("p" ("a")))) (context)) 9 (parents 1)))) (lemma without needs-obligations))
; something that is absent
!(answers (lemma never (derivation (inference (sequent 0 (arguments ("imp" ("absurd") ("absurd"))) (context)) 10))) (lemma never needs-obligations))

; ---- The text of somebody else

!(answers (submit theirs () "(terms theirs 1 (app \"@tuple\" \"a\") (app \"@tuple\" \"p\" 1))") (terms theirs 3))
!(answers (submit theirs () "(terms theirs 1 (app \"@tuple\" \"a\") (app \"@tuple\" \"p\" 1))") refused)
!(answers (submit theirs () "(terms t 9 (app \"@tuple\" \"a\"))") refused)
!(answers (submit theirs () "(lemma (theirs 1) (derivation (inference (sequent 0 (arguments (of theirs 2)) (context)) 0)))") (lemma (theirs 1) checked))
!(answers (submit theirs () "(lemma (axiom 1) (derivation (inference (sequent 0 (arguments (of theirs 2)) (context)) 0)))") refused)
; a derivation is a proof of what the caller asks for, and of nothing else
!(answers (submit theirs (ok ("p" ("a"))) "(derivation (terms theirs) (inference (sequent 0 (arguments 2) (context)) (line (theirs 1))))") (proof checked))
!(answers (submit theirs (ok ("absurd")) "(derivation (terms theirs) (inference (sequent 0 (arguments 2) (context)) (line (theirs 1))))") (proof invalid))
!(answers (submit theirs () "(derivation (terms theirs) (inference (sequent 0 (arguments 2) (context)) (line (theirs 1))))") refused)
; no text makes a line that is taken as it stands, or a command, and one text is one form
!(answers (submit theirs () "(given (theirs 2) (ok (\"absurd\")))") refused)
!(answers (submit theirs () "(given (theirs 2) (sequent (context) (ok (\"absurd\"))))") refused)
!(answers (submit theirs () "(query (ok (\"p\" (\"a\"))))") refused)
!(answers (submit theirs () "(infer A --- (ok (\"absurd\")))") refused)
!(answers (submit theirs () "(lemma (theirs 2) (derivation (inference (sequent 0 (arguments (of theirs 2)) (context)) 0))) (given (theirs 3) (ok (\"absurd\")))") refused)
!(answers (submit theirs () "(terms theirs 3 (app \"@tuple\" \"s\" 1)) (terms theirs 4 (app \"@tuple\" \"s\" 1))") refused)
!(answers (submit theirs () "") refused)
!(answers (submit theirs () "(lemma (theirs 2) (derivation (inference (sequent 0 (arguments (of theirs 2)) (context)) 0))") refused)
!(answers (line (theirs 2)) (line (theirs 2) none))
!(answers (line (theirs 3)) (line (theirs 3) none))
; the wrong texts have added nothing
!(answers (submit theirs () "(terms theirs 3 (app \"@tuple\" \"s\" 1))") (terms theirs 4))

; ---- Questions and the store

!(answers (command (query (known ("a"))))
   ((answer known arguments (evidence 1)) (evidence 1 11-known (parents)) (queried known answered)))
!(answers (command (query (known ("s" ("a"))))) ((queried known refused)))
; what is given answers questions as well
!(answers (given (axiom 5) (known ("s" ("a")))) (given (axiom 5)))
!(answers (command (query (known ("s" ("a"))))) ((answer known arguments (evidence 1)) (evidence 1 (axiom 5) (parents)) (queried known answered)))
!(answers (command (query (known ("s" ("s" ("a")))))) ((queried known refused)))
!(answers (prove (known ("s" ("a"))) (derivation (inference (sequent 1 (arguments ("s" ("a"))) (context)) (line (axiom 5)))))
   (proof checked))
!(answers (command (infer 12-known --- (known ("s" ("a"))))) refused)
!(answers facts ((seen "a")))

; ---- Questions that are answered with values, as entries of a table

; The types of the terms with a, f and application. Judgments: declared is 0,
; type is 1, part is 2, equal is 3.
(= (application)
   ((budget 20000) (step one) (native-binder lam) (seen ("a"))
    (result-sort "Term" "Sort") (result-sort "Type" "Sort")
    (result-sort Arrow "Sort") (congruence Arrow 0 "Sort") (congruence Arrow 1 "Sort")
    (result-sort "a" "Term") (result-sort "f" "Term") (result-sort "none" "Term") (result-sort "o" "Type")
    (telescope "to" (Pi ("Type") (x. (Pi ("Type") (y. (result ("Type")))))))
    (telescope "app" (Pi ("Term") (x. (Pi ("Term") (y. (result ("Term")))))))
    (telescope "fun" (Pi ("Type") (x. (Pi (Arrow ("Term") ("Term")) (y. (result ("Term")))))))
    (mode declared (in 0) (out 1) (sorts "Term" "Type")) (family declared declared)
    (mode type (in 0) (out 1) (sorts "Term" "Type"))
    (mode part (in 0) (out 1) (sorts "Term" "Term"))
    (mode equal (in 0 1) (out) (sorts "Term" "Term"))
    (mode known (in 0) (out) (sorts "Term"))
    (mode loop (in 0) (out 1) (sorts "Term" "Term"))
    (infer a --- (declared ("a") ("o")))
    (infer f --- (declared ("f") ("to" ("o") ("o"))))
    (infer declared (($x ("Term")) ($t ("Type"))) (declared $x $t) --- (type $x $t))
    (infer app (($f ("Term")) ($x ("Term")) ($s ("Type")) ($t ("Type"))) (type $f ("to" $s $t)) (type $x $s) --- (type ("app" $f $x) $t))
    (infer fun (($s ("Type")) ($f (Arrow ("Term") ("Term"))) ($t ("Type")))
       (fresh ($x ("Term")) (with (declared $x $s) (type (@apply $f $x) $t))) --- (type ("fun" $s $f) ("to" $s $t)))
    (infer left (($x ("Term")) ($y ("Term"))) --- (part ("app" $x $y) $x))
    (infer right (($x ("Term")) ($y ("Term"))) --- (part ("app" $x $y) $y))
    (infer same (($x ("Term"))) --- (equal $x $x))
    (infer seen (($x ("Term"))) (read (seen $x)) --- (known $x))
    (infer loop (($x ("Term")) ($y ("Term"))) (loop ("app" $x $x) $y) --- (loop $x $y))
    (admit see (read (see $x)) (type $x $t) --- (seen $x) (typed $x $t))
    (admit claim (read (claim $x)) (known $x) --- (seen $x))))

!(change-state! &session (let $program (application) (tcalc:open $program "")))
!(answers (terms t 1 ((app "@tuple" "a") (app "@tuple" "f") (app "@tuple" "app" 2 1) (app "@tuple" "o") (app "@tuple" "app" 1 1))) (terms t 6))
; an answer has a part for each output that is left open: a number of the table that the question names,
; or an entry of another table that shows the same value
!(answers (ask t (type (of t 3))) (asked answered (terms t 6) (4)))
!(answers (ask v (type (of t 3))) (asked answered (terms v 1) ((of t 4))))
; what no entry shows becomes an entry, after its parts
!(answers (ask v (type ("f"))) (asked answered (terms v 1 "to" (app "@tuple" 1 (of t 4) (of t 4))) (2)))
!(answers (ask v (type ("f"))) (asked answered (terms v 3) (2)))
!(answers (ask t (type ("f"))) (asked answered (terms t 6) ((of v 2))))
!(answers (terms v 3 ((app "@tuple" "to" 2 2))) (terms v 4))
!(answers (terms v 3 ((app "@tuple" "to" 2 2))) refused)
; with all arguments there is only the verdict, and nothing new in the table
!(answers (ask v (type (of t 3) (of t 4))) (asked answered (terms v 4)))
!(answers (ask v (type (of t 3) (of v 2))) (asked refused (terms v 4)))
!(answers (ask v (equal ("a") ("a"))) (asked answered (terms v 4)))
!(answers (ask v (equal ("a") ("f"))) (asked refused (terms v 4)))
; no answer, several answers, and no end of the search
!(answers (ask v (type (of t 5))) (asked refused (terms v 4)))
!(answers (ask v (part (of t 3))) (asked answered (terms v 4) ((of t 2)) ((of t 1))))
!(answers (ask v (part (of t 5))) (asked answered (terms v 4) ((of t 1))))
!(answers (ask v (loop ("a"))) (asked incomplete (terms v 4)))
; in a context: its names, and what is assumed about them
!(answers (ask v (sequent (context (binding @0 ("Term")) (given (declared @0 (of v 2)))) (type ("app" @0 ("a"))))) (asked answered (terms v 4) ((of t 4))))
!(answers (ask v (sequent (context (binding @0 ("Term")) (given (declared @0 (of t 4)))) (type ("app" @0 ("a"))))) (asked refused (terms v 4)))
!(answers (ask v (sequent (context (binding @0 ("Term"))) (type @0))) (asked refused (terms v 4)))
!(answers (ask v (sequent (context (binding @7 ("Term"))) (part ("app" ("app" @7 ("a")) @7))))
   (asked answered (terms v 4 "app" (name 7) (app "@tuple" 4 5 (of t 1))) (6) (5)))
; the entry (name 7) is the name, and no term without names has it
!(answers (given named (declared (of v 5) (of t 4))) refused)
!(answers (ask v (declared (of v 5))) refused)
; a binder in an answer
!(answers (ask v (part ("app" ("a") ("fun" ("o") (x. ("app" ("f") x))))))
   (asked answered (terms v 7 "fun" (bound 0) (app "@tuple" 4 (of t 2) 8) (lam 9) (app "@tuple" 7 (of t 4) 10)) ((of t 1)) (11)))
!(answers (ask v (type (of v 11))) (asked answered (terms v 12) (2)))
!(answers (ask v (type (of v 10))) refused)
!(answers (ask v (type (of v 9))) refused)
; a question is formed: the sorts, the names, the context, the number of arguments, a judgment of the program
!(answers (ask v (type ("o"))) refused)
!(answers (ask v (type ("a") ("a"))) refused)
!(answers (ask v (type @0)) refused)
!(answers (ask v (sequent (context (binding @0 ("Type"))) (type @0))) refused)
!(answers (ask v (sequent (context (given (declared @0 ("o"))) (binding @0 ("Term"))) (type @0))) refused)
!(answers (ask v (type)) refused)
!(answers (ask v (equal ("a"))) refused)
!(answers (ask v (see ("a"))) refused)
!(answers (ask v (nothing ("a"))) refused)
!(answers (ask "v" (type ("a"))) refused)
; what is given answers questions, also those that an inference asks
!(answers (ask v (type ("none"))) (asked refused (terms v 12)))
!(answers (given none (declared ("none") ("o"))) (given none))
!(answers (ask v (type ("none"))) (asked answered (terms v 12) ((of t 4))))
!(answers (ask v (type ("app" ("f") ("none")))) (asked answered (terms v 12) ((of t 4))))
!(answers (ask v (type ("app" ("none") ("f")))) (asked refused (terms v 12)))
!(answers (prove (type ("none") ("o")) (derivation (inference (sequent 0 (arguments ("none")) (arguments ("o")) (context)) (line none))
                                                   (inference (sequent 1 (arguments ("none")) (arguments ("o")) (context)) 2 (parents 1)))) (proof checked))
!(answers (prove (type ("none") ("to" ("o") ("o"))) (derivation (inference (sequent 0 (arguments ("none")) (arguments ("to" ("o") ("o"))) (context)) (line none))
                                                   (inference (sequent 1 (arguments ("none")) (arguments ("to" ("o") ("o"))) (context)) 2 (parents 1)))) (proof invalid))
; a lemma is only cited
!(answers (lemma only (derivation (inference (sequent 0 (arguments @0) (arguments ("o")) (context (binding @0 ("Term")) (hypothesis 0 0 (arguments @0) (arguments ("o"))))) 0))) (lemma only invalid))
!(answers (lemma only (derivation (assumption (sequent 0 (arguments @0) (arguments ("o")) (context (binding @0 ("Term")) (hypothesis 0 0 (arguments @0) (arguments ("o"))))) 2))) (lemma only checked))
!(answers (ask v (type ("app" ("a") ("a")))) (asked refused (terms v 12)))
; a question has the same answers under any names, and pays nothing for a large one
!(answers (ask v (sequent (context (binding @4000000 ("Term")) (binding @70000 ("Term"))) (equal ("app" @4000000 @70000) ("app" @4000000 @70000)))) (asked answered (terms v 12)))
!(answers (ask v (sequent (context (binding @4000000 ("Term")) (binding @70000 ("Term"))) (equal ("app" @4000000 @70000) ("app" @70000 @4000000)))) (asked refused (terms v 12)))
!(answers (ask v (sequent (context (binding @4000000 ("Term")) (given (declared @4000000 (of v 2)))) (type ("app" @4000000 ("a"))))) (asked answered (terms v 12) ((of t 4))))
!(answers (ask v (sequent (context (binding @4000000 ("Term")) (given (declared @4000000 (of t 4)))) (type ("app" @4000000 ("a"))))) (asked refused (terms v 12)))
!(answers (ask v (sequent (context (binding @4000000 ("Term"))) (part ("app" @4000000 ("a"))))) (asked answered (terms v 12 (name 4000000)) (12) ((of t 1))))

; ---- The questions that are refused behind a question

; They have an order here only for the comparison, and each stands there once.
(: behind (-> Atom Atom Atom %Undefined%))
(= (behind $question $verdict $expected)
   (let* (($reply (tcalc:refusals (session) r $question)) ($said (index-atom $reply 1)) ($terms (cdr-atom $reply)) ($rest (cdr-atom $terms))
          ($questions (cdr-atom $rest)) ($more (subtraction-atom $questions $expected)) ($less (subtraction-atom $expected $questions)))
     (compared ($said $more $less) ($verdict () ()))))

!(answers (terms r 1 ((app "@tuple" "app" (of t 1) (of t 2)) (app "@tuple" "app" (of t 5) 1) (app "@tuple" "app" (of t 2) (of t 5))
                      (name 0) "Term" (app "@tuple" "app" 4 (of t 1)))) (terms r 7))
; it is refused as a whole, and as something that is declared
!(behind (type (of t 5)) refused ((type (of t 5)) (declared (of t 5))))
; the first premise fails, and the second one is not asked; then the first one holds and the second one fails
!(behind (type (of r 2)) refused ((type 2) (declared 2) (type (of t 5)) (declared (of t 5))))
!(behind (type (of r 3)) refused ((type 3) (declared 3) (type (of t 5)) (declared (of t 5))))
; one inference fails, and another one answers
!(behind (type (of t 3)) answered ((declared (of t 3))))
; the question about one value of the output is refused, and the question without it has an answer
!(behind (type (of t 3) ("to" ("o") ("o"))) refused ((declared (of t 3))))
!(behind (type (of t 5) (of t 4)) refused ((type (of t 5)) (declared (of t 5))))
; it is asked anew where the answer is known
!(answers (ask r (type (of r 2))) (asked refused (terms r 7)))
!(behind (type (of r 2)) refused ((type 2) (declared 2) (type (of t 5)) (declared (of t 5))))
; with names and assumptions
!(behind (sequent (context (binding @0 ("Term")) (given (declared @0 ("o")))) (type ("app" @0 ("a")))) refused
           ((sequent (context (binding 4 5) (given (declared 4 (of t 4)))) (type 6)) (sequent (context (binding 4 5) (given (declared 4 (of t 4)))) (declared 6))))
; nothing has ended in a search that comes to no end
!(behind (loop ("a")) incomplete ())
!(answers (refusals r (type ("o"))) refused)
!(answers (refusals r (nothing ("a"))) refused)

; ---- A new constructor, with all that is said about it

!(answers (ask v (type ("g"))) refused)
!(answers (extend (result-sort "g" "Term") ((declared ("g") ("to" ("o") ("o"))))) (extended "g"))
!(answers (ask v (type ("g"))) (asked answered (terms v 13) (2)))
!(answers (ask v (type ("app" ("g") ("a")))) (asked answered (terms v 13) ((of t 4))))
!(answers (line (said "g" 1)) (line (said "g" 1) (sequent (context) (declared ("g") ("to" ("o") ("o"))))))
!(answers (prove (type ("g") ("to" ("o") ("o"))) (derivation (inference (sequent 0 (arguments ("g")) (arguments ("to" ("o") ("o"))) (context)) (line (said "g" 1)))
                                                   (inference (sequent 1 (arguments ("g")) (arguments ("to" ("o") ("o"))) (context)) 2 (parents 1)))) (proof checked))
; nothing need be said, and then no question about it is answered
!(answers (extend (result-sort "silent" "Term") ()) (extended "silent"))
!(answers (ask v (type ("silent"))) (asked refused (terms v 13)))
; one that the program has, from its text or since
!(answers (extend (result-sort "a" "Term") ()) refused)
!(answers (extend (result-sort "g" "Term") ()) refused)
; a statement for all values of its names, and one with a hypothesis
!(answers (extend (telescope "twice" (Pi ("Term") (x. (result ("Term")))))
              ((sequent (context (binding @0 ("Term"))) (declared ("twice" @0) ("o"))))) (extended "twice"))
!(answers (ask v (type ("twice" ("f")))) (asked answered (terms v 13) ((of t 4))))
!(answers (extend (telescope "once" (Pi ("Term") (x. (result ("Term")))))
              ((sequent (context (binding @0 ("Term")) (given (declared @0 ("o")))) (declared ("once" @0) ("o"))))) (extended "once"))
!(answers (ask v (type ("once" ("a")))) (asked answered (terms v 13) ((of t 4))))
!(answers (ask v (type ("once" ("f")))) (asked refused (terms v 13)))
!(answers (prove (declared ("once" ("a")) ("o")) (derivation (inference (sequent 0 (arguments ("a")) (arguments ("o")) (context)) 0)
                                                   (inference (sequent 0 (arguments ("once" ("a"))) (arguments ("o")) (context)) (line (said "once" 1) ("a")) (parents 1)))) (proof checked))
!(answers (prove (declared ("once" ("f")) ("o")) (derivation (inference (sequent 0 (arguments ("a")) (arguments ("o")) (context)) 0)
                                                   (inference (sequent 0 (arguments ("once" ("f"))) (arguments ("o")) (context)) (line (said "once" 1) ("f")) (parents 1)))) (proof invalid))
; entries are terms, sorts or the whole type of the constructor
!(answers (terms v 13 ((app "@tuple" "Term") (name 0) (app "result" 13) (abstract 14 15) (app "Pi" 13 16))) (terms v 18))
!(answers (extend (telescope "third" (of v 17)) ((sequent (context (binding (of v 14) (of v 13))) (declared ("third" (of v 14)) (of t 4))))) (extended "third"))
!(answers (ask v (type ("third" ("a")))) (asked answered (terms v 18) ((of t 4))))
; a statement is about this constructor, whatever the values of its names are
!(answers (extend (result-sort "h" "Term") ((declared ("a") ("o")))) refused)
!(answers (extend (result-sort "h" "Term") ((sequent (context (binding @0 ("Term"))) (declared @0 ("o"))))) refused)
!(answers (extend (result-sort "h" "Term") ((sequent (context (binding @0 (Arrow ("Term") ("Term")))) (declared (@apply @0 ("h")) ("o"))))) refused)
; its sorts, its statements and their names are those of the program
!(answers (extend (result-sort "h" "Term") ((declared ("h") ("a")))) refused)
!(answers (extend (result-sort "h" "Term") ((declared ("h" ("a")) ("o")))) refused)
!(answers (extend (result-sort "h" "Term") ((declared ("h") @0))) refused)
!(answers (extend (result-sort "h" "Term") ((nothing ("h")))) refused)
!(answers (extend (result-sort "h" "Term") (declared ("h") ("o"))) refused)
!(answers (extend ("h" "Term") ()) refused)
!(answers (extend (result-sort ("h") "Term") ()) refused)
!(answers (extend (result-sort Arrow "Term") ()) refused)
; all or nothing: the first statement of these is right
!(answers (extend (result-sort "h" "Term") ((declared ("h") ("o")) (declared ("h") ("a")))) refused)
!(answers (ask v (type ("h"))) refused)
!(answers (line (said "h" 1)) (line (said "h" 1) none))
; an entry is made of the constructors that are there: what a definition stands for, read before its
; constructor, cannot mention it
!(answers (terms v 18 ((construct "h"))) refused)
!(answers (extend (result-sort "h" "Term") ((declared ("h") ("o")) (declared ("h") ("to" ("o") ("o"))))) (extended "h"))
!(answers (ask v (type ("h"))) (asked answered (terms v 18) ((of t 4)) (2)))
!(answers (terms v 18 ((construct "h"))) (terms v 19))
; no text of somebody else can do this
!(answers (submit theirs () "(extend (result-sort \"i\" \"Term\") ())") refused)
!(answers (extend (result-sort "i" "Term") ()) (extended "i"))

; a command: what it publishes, as entries
; A local search limit never spends the credit of a later request.
; On a failed attempt neither an atom nor a table entry is published.
!(answers (command (ask-command w (see (of t 3)) (budget 0))) ((fired incomplete (terms w 1))))
!(answers (command (ask-command w (see (of t 3)) (budget 1))) ((fired incomplete (terms w 1))))
!(answers (command (ask-command w (see (of t 3)) (budget -1))) refused)
!(answers (command (ask-command w (see (of t 3)) (budget 10 20))) refused)
!(answers (command (ask-command w (see (of t 3)) (budget extra))) refused)
!(answers (command (ask-command w (see (of t 3)) (extra 10))) refused)
!(answers (command (ask w (type (of t 3)) (budget 1))) ((asked incomplete (terms w 1))))
!(answers (command (ask w (type (of t 3)) (budget 1 in-order))) ((asked incomplete (terms w 1))))
!(answers (command (ask w (type (of t 3)) (budget 1 unknown))) refused)
!(answers (command (ask-command w (see (of t 3)) (budget 1 in-order))) ((fired incomplete (terms w 1))))
!(answers (command (refusals w (type (of t 3)) (budget 1 in-order))) refused)
!(answers (ask w (known (of t 3))) (asked refused (terms w 1)))
!(answers (ask w (known (of t 3))) (asked refused (terms w 1)))
!(answers (fire w (see (of t 3))) (fired published (terms w 1 (app "seen" (of t 3)) (app "typed" (of t 3) (of t 4))) 1 2))
!(answers (ask w (known (of t 3))) (asked answered (terms w 3)))
!(answers (fire w (see (of t 5))) (fired refused (terms w 3)))
!(answers (ask w (known (of t 5))) (asked refused (terms w 3)))
!(answers (fire w (see ("a"))) (fired published (terms w 3 (app "seen" (of t 1)) (app "typed" (of t 1) (of t 4))) 3 4))
!(answers (fire w (type ("a"))) refused)
!(answers (fire w (see)) refused)
!(answers (fire w (see ("a") ("o"))) refused)
!(answers (fire w (see $x)) refused)
; a command is asked for with the store of before: what it publishes does not answer its own premises
!(answers (fire w (claim ("f"))) (fired refused (terms w 5)))
!(answers (ask w (known ("f"))) (asked refused (terms w 5)))
!(answers (fire w (claim ("a"))) (fired published (terms w 5) 3))
; and it is no statement: nobody can say that one has succeeded
!(answers (given done (see ("a"))) refused)
!(answers (given done (sequent (context (given (see ("a")))) (known ("a")))) refused)
!(answers (extend (result-sort "j" "Term") ((see ("j")))) refused)
!(answers (prove (see ("a")) (derivation (inference (sequent 0 (arguments ("a")) (arguments ("o")) (context)) 0))) refused)
; it stays published, whatever is asked, proved or listed in between
!(answers (prove (known (of t 3)) (derivation (inference (sequent 4 (arguments (of t 3)) (context)) 8 (reads 2)))) (proof checked))
!(answers (prove (known (of t 5)) (derivation (inference (sequent 4 (arguments (of t 5)) (context)) 8 (reads 2)))) (proof invalid))
!(answers facts ((seen ("a")) (seen ("app" ("f") ("a"))) (typed ("app" ("f") ("a")) ("o")) (seen ("a")) (typed ("a") ("o")) (seen ("a"))))
!(answers (ask w (known (of t 3))) (asked answered (terms w 5)))
!(answers (command (query (known ("app" ("f") ("a"))))) ((answer known arguments (evidence 1)) (evidence 1 seen (parents)) (queried known answered)))

; ---- Entries that are given back

!(change-state! &session (let $program (application) (tcalc:open $program "")))
!(answers (terms t 1 ((app "@tuple" "a") (app "@tuple" "f") (app "@tuple" "app" 2 1) (app "@tuple" "o") (app "@tuple" "to" 4 4) (app "@tuple" "o"))) (terms t 7))
!(answers (given apart (known (of t 3))) (given apart))
!(answers (ask v (type (of t 1))) (asked answered (terms v 1) ((of t 4))))
!(answers (release t (2 4)) (released t))
; a value is told by an entry that stands, or by a new one
!(answers (ask v (type (of t 1))) (asked answered (terms v 1) ((of t 6))))
!(answers (ask v (type (of t 3))) (asked answered (terms v 1) ((of t 6))))
!(answers (ask v (type ("f"))) (asked answered (terms v 1) ((of t 5))))
!(answers (release t (6)) (released t))
!(answers (ask v (type (of t 1))) (asked answered (terms v 1 "o" (app "@tuple" 1)) (2)))
; what was made with an entry stays
!(answers (ask v (type ("f") (of t 5))) (asked answered (terms v 3)))
!(answers (line apart) (line apart (sequent (context) (known ("app" ("f") ("a"))))))
!(answers (ask v (known (of t 3))) (asked answered (terms v 3)))
; its number stands for nothing, wherever it is written
!(answers (terms t 7 ((app "@tuple" "to" 4 4))) refused)
!(answers (terms t 7 ((app "@tuple" "app" (app "@tuple" "app" 2 1) 1))) refused)
!(answers (terms v 3 ((app "@tuple" "to" (of t 6) 2))) refused)
!(answers (given other (known (of t 2))) refused)
!(answers (given other (sequent (context (given (known (of t 2)))) (known (of t 3)))) refused)
!(answers (ask v (type (of t 1) (of t 4))) refused)
!(answers (fire v (claim (of t 2))) refused)
!(answers (prove (declared ("f") (of t 5)) (derivation (inference (sequent 0 (arguments (of t 2)) (arguments (of t 5)) (context)) 1))) refused)
!(answers (prove (declared ("f") (of t 5)) (derivation (inference (sequent 0 (arguments ("f")) (arguments (of t 5)) (context)) 1))) (proof checked))
; no other entry gets it, and the term can be written again
!(answers (terms t 2 ((app "@tuple" "f"))) refused)
!(answers (terms t 7 ((app "@tuple" "f") (app "@tuple" "app" 7 1))) (terms t 9))
!(answers (ask v (known (of t 8))) (asked answered (terms v 3)))
; all of these or none
!(answers (release t (7 2)) refused)
!(answers (release t (7 7)) refused)
!(answers (release t (7 9)) refused)
!(answers (release t (7 0)) refused)
!(answers (release t (7 -1)) refused)
!(answers (release t (7 f)) refused)
!(answers (release t 7) refused)
!(answers (release nowhere (7)) refused)
!(answers (terms t 9 ((app "@tuple" "app" 7 8))) (terms t 10))
!(answers (release t ()) (released t))
; a table as a whole; the next entry has the next number
!(answers (release t (7 9 1 3 5 8)) (released t))
!(answers (release t (1)) refused)
!(answers (terms t 1 ((app "@tuple" "a"))) refused)
!(answers (terms t 10 ((app "@tuple" "a"))) (terms t 11))
!(answers (terms t 11 ((app "@tuple" "app" 9 10))) refused)
!(answers (ask v (type (of t 10))) (asked answered (terms v 3) (2)))
!(answers (command (query (known (of t 8)))) refused)
!(answers (command (query (known ("app" ("f") ("a"))))) ((answer known arguments (evidence 1)) (evidence 1 apart (parents)) (queried known answered)))
; the text of somebody else gives nothing back
!(answers (submit t (known ("a")) "(release t 10)") refused)
!(answers (submit t (known ("a")) "(terms t 11 (app \"@tuple\" \"app\" 10 10))") (terms t 12))

; ---- What a document claims is asked first, and only what is answered is published

; What is published answers all later questions, also the one whether it holds. So the reader of a document asks
; for a theorem before it publishes it, and for the type of a value before the constant exists that stands for it.
(: theorem (-> Atom Atom %Undefined%))
(= (theorem $name $claim)
   (case (tcalc:ask (session) claims $claim)
     (((asked answered $terms) (tcalc:given (session) $name $claim))
      ((asked $verdict $terms) (not-published $name $verdict)))))
(: definition (-> Atom Atom Atom %Undefined%))
(= (definition $name $value $type)
   (case (tcalc:ask (session) claims (type $value $type))
     (((asked answered $terms) (tcalc:extend (session) (result-sort $name "Term") ((declared ($name) $type))))
      ((asked $verdict $terms) (not-published $name $verdict))
      ((Error $form $message) (not-published $name error)))))

!(change-state! &session (let $program (application) (tcalc:open $program "")))
!(let $answer (theorem fa (type ("app" ("f") ("a")) ("o"))) (compared $answer (given fa)))
!(let $answer (theorem aa (type ("app" ("a") ("a")) ("o"))) (compared $answer (not-published aa refused)))
!(answers (line aa) (line aa none))
!(let $answer (theorem aa (type ("app" ("a") ("a")) ("o"))) (compared $answer (not-published aa refused)))
!(let $answer (definition "k" ("app" ("f") ("a")) ("o")) (compared $answer (extended "k")))
!(let $answer (definition "l" ("app" ("k") ("a")) ("o")) (compared $answer (not-published "l" refused)))
; a value cannot mention its constant, which is not there yet
!(let $answer (definition "l" ("app" ("f") ("l")) ("o")) (compared $answer (not-published "l" error)))
!(let $answer (definition "l" ("app" ("f") ("k")) ("o")) (compared $answer (extended "l")))
; the other way round everything holds
!(answers (given wrong (type ("app" ("a") ("a")) ("o"))) (given wrong))
!(let $answer (theorem aa (type ("app" ("a") ("a")) ("o"))) (compared $answer (given aa)))
!(answers (extend (result-sort "m" "Term") ((declared ("m") ("o")))) (extended "m"))
!(answers (ask claims (type ("app" ("f") ("m")) ("o"))) (asked answered (terms claims 1)))

; ---- A budget that is too small is no refusal

; what it ends is `incomplete` or an Error that names the budget, and it has changed nothing
!(change-state! &session (let $program (application) (tcalc:open $program "budget=6")))
; A larger per-command request cannot increase a small session budget.
!(answers (command (ask t (type ("app" ("f") ("a"))) (budget 40000))) ((asked incomplete (terms t 1))))
!(answers (command (ask-command t (see ("app" ("f") ("a"))) (budget 40000))) ((fired incomplete (terms t 1))))
!(let $answer (theorem fa (type ("app" ("f") ("a")) ("o"))) (compared $answer (not-published fa incomplete)))
!(answers (line fa) (line fa none))
!(answers (ask t (type ("app" ("a") ("a")))) (asked incomplete (terms t 1)))
!(answers (fire t (see ("app" ("f") ("a")))) (fired incomplete (terms t 1)))
!(answers (fire t (see ("app" ("a") ("a")))) (fired incomplete (terms t 1)))
!(answers facts ((seen ("a"))))
!(answers (command (fire see ("app" ("f") ("a")))) ((fired see incomplete)))
!(answers (command (query type ("app" ("f") ("a")))) ((queried type incomplete)))
!(answers (lemma fa (derivation (inference (sequent 0 (arguments ("a")) (arguments ("o")) (context)) 0)
                                (inference (sequent 1 (arguments ("a")) (arguments ("o")) (context)) 2 (parents 1)))) (lemma fa incomplete))
!(answers (line fa) (line fa none))
!(change-state! &session (let $program (application) (tcalc:open $program "budget=1")))
!(case (tcalc:given (session) fa (type ("app" ("f") ("a")) ("o")))
   (((Error $form $message) (compared $message "error: 1:1: the budget is too small to see that the judgment is formed")) ($x (wrong $x))))
!(case (tcalc:given (session) fa (type ("app" ("f") ("o")) ("o")))
   (((Error $form $message) (compared $message "error: 1:1: the budget is too small to see that the judgment is formed")) ($x (wrong $x))))
!(answers (line fa) (line fa none))
!(change-state! &session (let $program (application) (tcalc:open $program "budget=9")))
!(answers (given fa (type ("app" ("f") ("a")) ("o"))) (given fa))
!(answers (given fo (type ("app" ("f") ("o")) ("o"))) refused)

; ---- A step whose pattern takes members of a collection

(= (collecting)
   ((budget 20000) (step one) (native-binder lam)
    (result-sort "P" "Sort") (result-sort "T" "Sort")
    (result-sort "a" "P") (result-sort "b" "P") (result-sort "c" "P")
    (telescope "p" (Pi ("P") (x. (result ("T")))))
    (telescope "some" (Pi (HashBag ("P")) (x. (result ("T")))))
    (mode ok (in 0) (out) (sorts "T")) (family ok ok)
    (infer 0-b --- (ok ("p" ("b"))))
    (infer 1-some (($x ("P")) ($rest (HashBag ("P")))) (ok ("p" $x)) --- (ok ("some" ((HashBag "P") $x (@rest $rest)))))))
!(change-state! &session (let $program (collecting) (tcalc:open $program "")))
!(answers (ask m (ok ("some" ((HashBag "P") ("a") ("b") ("c"))))) (asked answered (terms m 1)))
!(answers (ask m (ok ("some" ((HashBag "P") ("a") ("c"))))) (asked refused (terms m 1)))
; the step says which member is meant, and which are left
(: some (-> Atom Atom Atom %Undefined%))
(= (some $site $bag $verdict)
   (let $answer (tcalc:prove (session) (ok ("some" $bag))
                   (derivation (inference (sequent 0 (arguments ("p" ("b"))) (context)) 0)
                               (inference (sequent 0 (arguments ("some" $bag)) (context)) $site (parents 1))))
      (compared $answer (proof $verdict))))
!(some (instance 1 (0 ("b")) (1 ((HashBag "P") ("a") ("c")))) ((HashBag "P") ("a") ("b") ("c")) checked)
!(some (instance 1 (0 ("b")) (1 ((HashBag "P") ("c") ("a")))) ((HashBag "P") ("a") ("b") ("c")) checked)
!(some (instance 1 (0 ("b")) (1 ((HashBag "P") ("a")))) ((HashBag "P") ("a") ("b") ("c")) invalid)
!(some (instance 1 (0 ("a")) (1 ((HashBag "P") ("b") ("c")))) ((HashBag "P") ("a") ("b") ("c")) invalid)
; one that does not say it is not wrong
!(some 1 ((HashBag "P") ("a") ("b") ("c")) undecided)
!(some (instance 1 (0 ("b"))) ((HashBag "P") ("a") ("b") ("c")) undecided)
!(some 0 ((HashBag "P") ("a") ("b") ("c")) invalid)

; ---- A proof that rests on an absence is right in its own context only

(= (absences)
   ((budget 20000) (step one) (native-binder lam)
    (result-sort "T" "Sort") (result-sort "N" "Sort") (result-sort "a" "T")
    (mode more (in 0) (out) (sorts "T")) (family more more)
    (mode ok (in 0) (out) (sorts "T")) (family ok ok)
    (mode below (in 0) (out) (sorts "T")) (mode beside (in 0) (out) (sorts "T")) (mode named (in 0) (out) (sorts "T"))
    (infer 0-never (($x ("T"))) (absent (more $x)) --- (ok $x))
    (infer 1-always (($x ("T"))) --- (ok $x))
    (infer 2-below (($x ("T"))) (with (more $x) (ok $x)) --- (below $x))
    (infer 3-beside (($x ("T"))) (ok $x) --- (beside $x))
    (infer 4-named (($x ("T"))) (fresh ($y ("N")) (ok $x)) --- (named $x))))
!(change-state! &session (let $program (absences) (tcalc:open $program "")))
; a lemma does not rest on one itself
!(answers (lemma never (derivation (inference (sequent 1 (arguments ("a")) (context)) 0))) (lemma never needs-obligations))
; three lemmas that use the hypothesis (ok $x): below another assumption, where it stands, and below a name
!(answers (lemma below (derivation
      (assumption (sequent 1 (arguments @0) (context (binding @0 ("T")) (given (ok @0)) (given (more @0)))) 2)
      (inference (sequent 2 (arguments @0) (context (binding @0 ("T")) (given (ok @0)))) 2 (parents 1))))
   (lemma below checked))
!(answers (lemma beside (derivation
      (assumption (sequent 1 (arguments @0) (context (binding @0 ("T")) (given (ok @0)))) 2)
      (inference (sequent 3 (arguments @0) (context (binding @0 ("T")) (given (ok @0)))) 3 (parents 1))))
   (lemma beside checked))
!(answers (lemma named (derivation
      (assumption (sequent 1 (arguments @0) (context (binding @0 ("T")) (given (ok @0)) (binding @1 ("N")))) 2)
      (inference (sequent 4 (arguments @0) (context (binding @0 ("T")) (given (ok @0)))) 4 (fresh 1 1) (parents 1))))
   (lemma named checked))
; and one that uses it for the first of them
!(answers (lemma through (derivation
      (assumption (sequent 1 (arguments @0) (context (binding @0 ("T")) (given (ok @0)))) 2)
      (inference (sequent 2 (arguments @0) (context (binding @0 ("T")) (given (ok @0)))) (line below @0) (parents 1))))
   (lemma through checked))
; the hypothesis by one of the first two inferences
(: cited (-> Atom Atom Atom Atom Atom %Undefined%))
(= (cited $judgment $number $label $inference $verdict)
   (let $answer (tcalc:prove (session) ($judgment ("a")) (derivation
         (inference (sequent 1 (arguments ("a")) (context)) $inference)
         (inference (sequent $number (arguments ("a")) (context)) (line $label ("a")) (parents 1))))
      (compared $answer (proof $verdict))))
!(cited below 2 below 0 undecided)
!(cited below 2 below 1 checked)
!(cited beside 3 beside 0 checked)
!(cited beside 3 beside 1 checked)
!(cited named 4 named 0 undecided)
!(cited named 4 named 1 checked)
!(cited below 2 through 0 undecided)
!(cited below 2 through 1 checked)

; ---- A hypothesis that is a sequent holds at all values of its names

!(change-state! &session (let $program (logic) (tcalc:open $program "")))
!(answers (given same (sequent (context (binding @0 ("P"))) (ok ("same" ("P") @0 @0)))) (given same))
!(answers (given gen (sequent (context (binding @0 (Arrow ("P") ("T"))) (given (sequent (context (binding @1 ("P"))) (ok (@apply @0 @1))))) (ok ("all" @0)))) (given gen))
!(answers (line gen) (line gen (sequent (context (binding @0 (Arrow "P" "T")) (given (sequent (context (binding @1 "P")) (ok (@apply @0 @1))))) (ok ("all" @0)))))
; its step has a new name: a step for one value, a name of another sort, no new name, a name that the conclusion has
!(answers (prove (ok ("all" (x. ("p" x)))) (derivation (inference (sequent 0 (arguments ("p" @0)) (context (binding @0 ("P")))) 0)
      (inference (sequent 0 (arguments ("all" (x. ("p" x)))) (context)) (line gen (x. ("p" x))) (fresh 0 1) (parents 1)))) (proof checked))
!(answers (prove (ok ("all" (x. ("p" x)))) (derivation (inference (sequent 0 (arguments ("p" ("a"))) (context (binding @0 ("P")))) 0)
      (inference (sequent 0 (arguments ("all" (x. ("p" x)))) (context)) (line gen (x. ("p" x))) (fresh 0 1) (parents 1)))) (proof invalid))
!(answers (prove (ok ("all" (x. ("p" ("a"))))) (derivation (inference (sequent 0 (arguments ("p" ("a"))) (context (binding @0 ("N")))) 0)
      (inference (sequent 0 (arguments ("all" (x. ("p" ("a"))))) (context)) (line gen (x. ("p" ("a")))) (fresh 0 1) (parents 1)))) (proof invalid))
!(answers (prove (ok ("all" (x. ("p" x)))) (derivation (inference (sequent 0 (arguments ("p" @0)) (context (binding @0 ("P")))) 0)
      (inference (sequent 0 (arguments ("all" (x. ("p" x)))) (context)) (line gen (x. ("p" x))) (parents 1)))) (proof invalid))
!(answers (lemma own (derivation (inference (sequent 0 (arguments ("same" ("P") @1 @1)) (context (binding @0 ("P")) (binding @1 ("P")))) (line same @1))
      (inference (sequent 0 (arguments ("all" (x. ("same" ("P") x x)))) (context (binding @0 ("P")))) (line gen (x. ("same" ("P") x x))) (fresh 1 1) (parents 1))))
   (lemma own checked))
!(answers (lemma not-new (derivation (inference (sequent 0 (arguments ("same" ("P") @0 @0)) (context (binding @0 ("P")))) (line same @0))
      (inference (sequent 0 (arguments ("all" (x. ("same" ("P") @0 x)))) (context (binding @0 ("P")))) (line gen (x. ("same" ("P") @0 x))) (fresh 0 1) (parents 1))))
   (lemma not-new invalid))
; a proof uses it at the values that the step gives: another conclusion, a value of another sort
!(answers (lemma at (derivation (inference (sequent 0 (arguments (@apply @0 ("a"))) (context (binding @0 (Arrow ("P") ("T")))
      (given (sequent (context (binding @1 ("P"))) (ok (@apply @0 @1)))))) (hypothesis 2 ("a"))))) (lemma at checked))
!(answers (lemma at-other (derivation (inference (sequent 0 (arguments (@apply @0 ("s" ("a")))) (context (binding @0 (Arrow ("P") ("T")))
      (given (sequent (context (binding @1 ("P"))) (ok (@apply @0 @1)))))) (hypothesis 2 ("a"))))) (lemma at-other invalid))
!(answers (lemma some-n (derivation (inference (sequent 0 (arguments ("absurd")) (context (given (sequent (context (binding @1 ("N"))) (ok ("absurd"))))))
      (hypothesis 1 ("a"))))) (lemma some-n invalid))
!(answers (lemma some-n (derivation (inference (sequent 0 (arguments ("absurd")) (context (given (sequent (context (binding @1 ("N"))) (ok ("absurd")))) (binding @0 ("N"))))
      (hypothesis 1 @0)))) (lemma some-n checked))
; no value, two values, an assumption that is no sequent, a sequent that is cited as if it had no names
!(answers (lemma bad (derivation (inference (sequent 0 (arguments ("absurd")) (context (given (sequent (context (binding @1 ("P"))) (ok ("absurd")))))) (hypothesis 1)))) refused)
!(answers (lemma bad (derivation (inference (sequent 0 (arguments ("absurd")) (context (given (sequent (context (binding @1 ("P"))) (ok ("absurd"))))))
      (hypothesis 1 ("a") ("a"))))) refused)
!(answers (lemma bad (derivation (inference (sequent 0 (arguments ("absurd")) (context (given (ok ("absurd"))))) (hypothesis 1)))) refused)
!(answers (lemma bad (derivation (assumption (sequent 0 (arguments ("absurd")) (context (given (sequent (context (binding @1 ("P"))) (ok ("absurd")))))) 1))) (lemma bad invalid))
; names that depend on one another, at a sort and a value of it
!(answers (lemma sorted (derivation (inference (sequent 0 (arguments ("same" ("P") ("a") ("a"))) (context (given (sequent (context (binding @1 "Sort") (binding @2 @1))
      (ok ("same" @1 @2 @2)))))) (hypothesis 1 ("P") ("a"))))) (lemma sorted checked))
!(answers (lemma missorted (derivation (inference (sequent 0 (arguments ("same" ("N") ("a") ("a"))) (context (given (sequent (context (binding @1 "Sort") (binding @2 @1))
      (ok ("same" @1 @2 @2)))))) (hypothesis 1 ("N") ("a"))))) (lemma missorted invalid))
; with hypotheses of its own, here induction: the step of each of them is a parent, for the same value
!(answers (lemma twice (derivation (contexts (context 0 (binding @0 (Arrow ("P") ("T"))) (given (ok (@apply @0 ("a"))))
         (given (sequent (context (binding @1 ("P")) (given (ok (@apply @0 @1)))) (ok (@apply @0 ("s" @1)))))))
      (assumption (sequent 0 (arguments (@apply @0 ("a"))) 1) 2)
      (inference (sequent 0 (arguments (@apply @0 ("s" ("a")))) 1) (hypothesis 3 ("a")) (parents 1))
      (inference (sequent 0 (arguments (@apply @0 ("s" ("s" ("a"))))) 1) (hypothesis 3 ("s" ("a"))) (parents 2)))) (lemma twice checked))
!(answers (lemma once (derivation (contexts (context 0 (binding @0 (Arrow ("P") ("T"))) (given (ok (@apply @0 ("a"))))
         (given (sequent (context (binding @1 ("P")) (given (ok (@apply @0 @1)))) (ok (@apply @0 ("s" @1)))))))
      (assumption (sequent 0 (arguments (@apply @0 ("a"))) 1) 2)
      (inference (sequent 0 (arguments (@apply @0 ("s" ("s" ("a"))))) 1) (hypothesis 3 ("s" ("a"))) (parents 1)))) (lemma once invalid))
!(answers (lemma none (derivation (contexts (context 0 (binding @0 (Arrow ("P") ("T"))) (given (ok (@apply @0 ("a"))))
         (given (sequent (context (binding @1 ("P")) (given (ok (@apply @0 @1)))) (ok (@apply @0 ("s" @1)))))))
      (inference (sequent 0 (arguments (@apply @0 ("s" ("a")))) 1) (hypothesis 3 ("a"))))) (lemma none invalid))
!(answers (line twice) (line twice (sequent (context (binding @0 (Arrow "P" "T")) (given (ok (@apply @0 ("a"))))
      (given (sequent (context (binding @1 "P") (given (ok (@apply @0 @1)))) (ok (@apply @0 ("s" @1)))))) (ok (@apply @0 ("s" ("s" ("a"))))))))
; the step for it can assume these hypotheses, or less, and nothing else
!(answers (prove (ok ("imp" ("absurd") ("same" ("P") ("s" ("s" ("a"))) ("s" ("s" ("a"))))))
      (derivation (inference (sequent 0 (arguments ("same" ("P") ("a") ("a"))) (context (given (ok ("absurd"))))) (line same ("a")))
      (inference (sequent 0 (arguments ("same" ("P") ("s" @0) ("s" @0))) (context (binding @0 ("P")) (given (ok ("same" ("P") @0 @0))))) (line same ("s" @0)))
      (inference (sequent 0 (arguments ("same" ("P") ("s" ("s" ("a"))) ("s" ("s" ("a"))))) (context (given (ok ("absurd"))))) (line twice (x. ("same" ("P") x x))) (fresh 0 1) (parents 1 2))
      (inference (sequent 0 (arguments ("imp" ("absurd") ("same" ("P") ("s" ("s" ("a"))) ("s" ("s" ("a")))))) (context)) 3 (parents 3)))) (proof checked))
!(answers (prove (ok ("same" ("P") ("s" ("s" ("a"))) ("s" ("s" ("a")))))
      (derivation (inference (sequent 0 (arguments ("same" ("P") ("a") ("a"))) (context)) (line same ("a")))
      (inference (sequent 0 (arguments ("same" ("P") ("s" @0) ("s" @0))) (context (binding @0 ("P")) (given (ok ("absurd"))))) (line same ("s" @0)))
      (inference (sequent 0 (arguments ("same" ("P") ("s" ("s" ("a"))) ("s" ("s" ("a"))))) (context)) (line twice (x. ("same" ("P") x x))) (fresh 0 1) (parents 1 2)))) (proof invalid))
; what can be said: its names stand for nothing outside and can cover one there, two of them can have one number, each is bound
; once and before it is used, and its hypotheses are judgments
!(answers (given out (sequent (context (given (sequent (context (binding @1 ("P"))) (ok ("p" @1))))) (ok ("p" @1)))) refused)
!(answers (given out (sequent (context (given (sequent (context (binding @1 ("P"))) (ok ("p" @1)))) (given (ok ("p" @1)))) (ok ("absurd")))) refused)
!(answers (given covers (sequent (context (binding @0 ("P")) (given (sequent (context (binding @0 ("P"))) (ok ("p" @0)))) (given (sequent (context (binding @0 ("N"))) (ok ("n" @0)))))
      (ok ("p" @0)))) (given covers))
!(answers (line covers) (line covers (sequent (context (binding @0 "P") (given (sequent (context (binding @1 "P")) (ok ("p" @1)))) (given (sequent (context (binding @1 "N")) (ok ("n" @1)))))
      (ok ("p" @0)))))
!(answers (given again (sequent (context (given (sequent (context (binding @1 ("P")) (binding @1 ("P"))) (ok ("p" @1))))) (ok ("absurd")))) refused)
!(answers (given late (sequent (context (given (sequent (context (given (ok ("p" @1))) (binding @1 ("P"))) (ok ("p" @1))))) (ok ("absurd")))) refused)
!(answers (given misformed (sequent (context (given (sequent (context (binding @1 ("N"))) (ok ("p" @1))))) (ok ("absurd")))) refused)
!(answers (given nested (sequent (context (given (sequent (context (given (sequent (context (binding @1 ("P"))) (ok ("p" @1))))) (ok ("absurd"))))) (ok ("absurd")))) refused)
!(answers (given plain (sequent (context (given (sequent (context) (ok ("absurd"))))) (ok ("p" ("a"))))) (given plain))
!(answers (line plain) (line plain (sequent (context (given (ok ("absurd")))) (ok ("p" ("a"))))))
; in a derivation by numbers, and with other numbers for the names
!(answers (lemma numbered (derivation (terms (name 5) "P" "a" "p" (app "@tuple" 4 1) (app "@tuple" 2) (app "@tuple" 3) (app "@tuple" 4 7))
      (contexts (context 0 (hypothesis 0 0 (arguments 5) (context (binding 1 6)))))
      (inference (sequent 0 (arguments 8) 1) (hypothesis 1 7)))) (lemma numbered checked))
!(answers (line numbered) (line numbered (sequent (context (given (sequent (context (binding @0 "P")) (ok ("p" @0))))) (ok ("p" ("a"))))))
!(answers (lemma renamed (derivation (inference (sequent 0 (arguments ("p" @2)) (context (given (sequent (context (binding @7 ("P"))) (ok ("p" @7)))) (binding @2 ("P")))) (hypothesis 1 @2))
      (inference (sequent 0 (arguments ("all" (x. ("p" x)))) (context (given (sequent (context (binding @1 ("P"))) (ok ("p" @1)))))) 5 (fresh 2 1) (parents 1)))) (lemma renamed checked))
; the proof of a lemma puts values for the names. So what holds of a new name and not at all values is no step for its
; hypothesis: 8 asks that two terms differ, 9 takes assumptions away. It is one for a line that is given and for an inference.
!(answers (prove (ok ("all" (x. ("imp" ("p" x) ("p" ("a")))))) (derivation (inference (sequent 0 (arguments ("imp" ("p" @0) ("p" ("a")))) (context (binding @0 ("P")))) 8)
      (inference (sequent 0 (arguments ("all" (x. ("imp" ("p" x) ("p" ("a")))))) (context)) (line gen (x. ("imp" ("p" x) ("p" ("a"))))) (fresh 0 1) (parents 1)))) (proof checked))
!(answers (prove (ok ("imp" ("p" ("a")) ("p" ("a")))) (derivation (inference (sequent 0 (arguments ("imp" ("p" @0) ("p" ("a")))) (context (binding @0 ("P")))) 8)
      (inference (sequent 0 (arguments ("imp" ("p" ("a")) ("p" ("a")))) (context)) (line at (x. ("imp" ("p" x) ("p" ("a"))))) (fresh 0 1) (parents 1)))) (proof undecided))
!(answers (prove (ok ("imp" ("p" ("s" ("a"))) ("p" ("a")))) (derivation (inference (sequent 0 (arguments ("imp" ("p" ("s" @0)) ("p" ("a")))) (context (binding @0 ("P")))) 8)
      (inference (sequent 0 (arguments ("imp" ("p" ("s" ("a"))) ("p" ("a")))) (context)) (line at (x. ("imp" ("p" ("s" x)) ("p" ("a"))))) (fresh 0 1) (parents 1)))) (proof checked))
!(answers (prove (ok ("imp" ("absurd") ("p" ("a")))) (derivation (inference (sequent 0 (arguments ("p" @0)) (context (binding @0 ("P")))) 0)
      (inference (sequent 0 (arguments ("imp" ("absurd") ("p" @0))) (context (binding @0 ("P")))) 9 (parents 1))
      (inference (sequent 0 (arguments ("imp" ("absurd") ("p" ("a")))) (context)) (line at (x. ("imp" ("absurd") ("p" x)))) (fresh 0 1) (parents 2)))) (proof undecided))
; so it is for all that this step rests on, and for nothing else in the derivation
!(answers (prove (ok ("imp" ("absurd") ("imp" ("p" ("a")) ("p" ("a"))))) (derivation (inference (sequent 0 (arguments ("imp" ("p" @0) ("p" ("a")))) (context (binding @0 ("P")))) 8)
      (inference (sequent 0 (arguments ("imp" ("absurd") ("imp" ("p" @0) ("p" ("a"))))) (context (binding @0 ("P")))) 3 (parents 1))
      (inference (sequent 0 (arguments ("imp" ("absurd") ("imp" ("p" ("a")) ("p" ("a"))))) (context)) (line at (x. ("imp" ("absurd") ("imp" ("p" x) ("p" ("a")))))) (fresh 0 1) (parents 2))))
   (proof undecided))
!(answers (prove (ok ("all" (x. ("imp" ("p" x) ("p" ("a")))))) (derivation (inference (sequent 0 (arguments ("imp" ("p" ("s" @0)) ("p" ("a")))) (context (binding @0 ("P")))) 8)
      (inference (sequent 0 (arguments ("imp" ("p" ("s" ("a"))) ("p" ("a")))) (context)) (line at (x. ("imp" ("p" ("s" x)) ("p" ("a"))))) (fresh 0 1) (parents 1))
      (inference (sequent 0 (arguments ("imp" ("p" @0) ("p" ("a")))) (context (binding @0 ("P")))) 8)
      (inference (sequent 0 (arguments ("all" (x. ("imp" ("p" x) ("p" ("a")))))) (context)) 5 (fresh 0 1) (parents 3))
      (inference (sequent 0 (arguments ("imp" ("imp" ("p" ("s" ("a"))) ("p" ("a"))) ("all" (x. ("imp" ("p" x) ("p" ("a"))))))) (context)) 3 (parents 4))
      (inference (sequent 0 (arguments ("all" (x. ("imp" ("p" x) ("p" ("a")))))) (context)) 4 (parents 5 2))))
   (proof checked))
; an atom of the store has no names: what is read from it holds at all values, as long as the store has it
!(answers (prove (ok ("p" ("s" ("a")))) (derivation (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context (binding @0 ("P")))) 7 (reads 1))
      (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) (line at (x. ("p" ("s" ("a"))))) (fresh 0 1) (parents 1)))) (proof checked))
!(answers (lemma read (derivation (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context (binding @0 ("P")))) 7 (reads 1))
      (inference (sequent 0 (arguments ("p" ("s" ("a")))) (context)) (line at (x. ("p" ("s" ("a"))))) (fresh 0 1) (parents 1)))) (lemma read needs-obligations))
; a question can use such a line, and has no such hypothesis itself
!(answers (ask q (ok ("all" (x. ("same" ("P") x x))))) (asked answered (terms q 1)))
!(answers (ask q (sequent (context (given (sequent (context (binding @1 ("P"))) (ok ("p" @1))))) (ok ("p" ("a"))))) refused)

; ---- A question looks for a value of each name of a line, also of one that nothing else settles

!(change-state! &session (let $program (absences) (tcalc:open $program "")))
!(answers (ask t (more ("a"))) (asked refused (terms t 1)))
; N has no object that can be written, but the question can have one among its names
!(answers (given some-n (sequent (context (binding @0 ("N"))) (more ("a")))) (given some-n))
!(answers (ask t (more ("a"))) (asked incomplete (terms t 1)))
!(answers (ask t (sequent (context (binding @5 ("N"))) (more ("a")))) (asked answered (terms t 1)))
!(answers (given some-t (sequent (context (binding @0 ("T"))) (more ("a")))) (given some-t))
!(answers (ask t (more ("a"))) (asked answered (terms t 1)))

; ---- A line can say more of a judgment than what the machine computes

; The machine finds what `next` and `after` say of a number in binary digits. The inference of `after` asks `next`.
(= (counting)
   ((budget 1000) (binary-digits ("Zero") "Even" "Odd") (mode next (in $a) (out $b)) (mode after (in $a) (out $b))
    (infer next-zero --- (next ("Zero") ("Odd" ("Zero")))) (infer next-even --- (next ("Even" $a) ("Odd" $a)))
    (infer next-odd (next $a $b) --- (next ("Odd" $a) ("Even" $b))) (infer after (next $a $b) --- (after $a $b))
    (compute (next $a) (next $a)) (compute (after $a) (next $a))))
!(change-state! &session (let $program (counting) (tcalc:open $program "")))
!(answers (ask t (next ("Zero") ("Odd" ("Zero")))) (asked answered (terms t 1)))
!(answers (ask t (next ("Zero") ("Even" ("Odd" ("Zero"))))) (asked refused (terms t 1)))
!(answers (ask t (after ("Zero") ("Even" ("Odd" ("Zero"))))) (asked refused (terms t 1)))
!(answers (given two (next ("Zero") ("Even" ("Odd" ("Zero"))))) (given two))
!(answers (ask t (next ("Zero") ("Even" ("Odd" ("Zero"))))) (asked answered (terms t 1)))
!(answers (ask t (after ("Zero") ("Even" ("Odd" ("Zero"))))) (asked answered (terms t 1)))
!(answers (ask t (after ("Zero") ("Odd" ("Zero")))) (asked answered (terms t 1)))
!(answers (ask t (after ("Zero") ("Odd" ("Odd" ("Zero"))))) (asked refused (terms t 1)))

; ---- A command says of which sorts its arguments are

(= (learning)
   ((budget 20000) (step one) (native-binder lam)
    (result-sort "a" "Term") (result-sort "b" "Term") (result-sort "o" "Type")
    (mode learn (in 0 1) (out) (sorts "Term" "Type"))
    (mode known (in 0) (out) (sorts "Term"))
    (admit learned (read (learn $x $t)) --- (seen $x))
    (admit noted (read (note $x)) --- (noted $x))
    (infer 0-known (($x ("Term"))) (read (seen $x)) --- (known $x))))

!(change-state! &session (let $program (learning) (tcalc:open $program "")))
!(answers (fire t (learn ("a") ("o"))) (fired published (terms t 1 "a" (app "@tuple" 1) (app "seen" 2)) 3))
!(answers (fire t (learn ("a") ("a"))) refused)
!(answers (fire t (learn ("o") ("o"))) refused)
!(answers (fire t (learn ("a" ("a")) ("o"))) refused)
!(answers (command (fire learn ("b") ("a"))) ((fired learn refused)))
!(answers facts ((seen ("a"))))
!(answers (ask t (known ("a"))) (asked answered (terms t 4)))
!(answers (ask t (known ("b"))) (asked refused (terms t 4)))
; nothing is said about the arguments of a command without sorts
!(answers (fire t (note ("a" ("a")))) (fired published (terms t 4 (app "@tuple" 1 2) (app "noted" 4)) 5))
; a command is a judgment without outputs and with the arguments of its request
(= (opened $mode)
   (case (tcalc:open ((budget 100) $mode (admit learned (read (learn $x)) --- (seen $x))) "")
     (((Error $form $message) refused) ($session opened))))
!(let $answer (opened (mode learn (in 0) (out))) (compared $answer opened))
!(let $answer (opened (mode learn (in 0 1) (out))) (compared $answer refused))
!(let $answer (opened (mode learn (in) (out 0))) (compared $answer refused))
!(let $answer (opened (mode learn (in 0) (out 1))) (compared $answer refused))
!(let $answer (opened (mode learn (in 0) (out) (first))) (compared $answer refused))

; ---- A store that is a set has an atom once, whatever forms it is written in

(= (keeping $store)
   ((budget 20000) (space $store) (has (set a b)) (has (set b a)) (has c)
    (mode kept (in 0) (out))
    (infer 0-kept (read (has $x)) --- (kept $x))
    (admit put (read (put $x)) --- (has $x))
    (admit both (read (both $x)) --- (has $x) (has $x))
    (admit drop (read (drop $x)) (take (has $x)) --- (dropped $x))))

!(change-state! &session (let $program (keeping set) (tcalc:open $program "")))
!(answers facts ((has (set a b)) (has c)))
; a derivation cites each place of the program that has the atom
!(answers (prove (kept (set a b)) (derivation (inference (sequent 0 (arguments (set a b)) arguments (context)) 0 (reads 1)))) (proof checked))
!(answers (prove (kept (set a b)) (derivation (inference (sequent 0 (arguments (set b a)) arguments (context)) 0 (reads 2)))) (proof checked))
!(answers (prove (kept (set a b)) (derivation (inference (sequent 0 (arguments (set a b)) arguments (context)) 0 (reads 3)))) (proof invalid))
; what is there already is not put again, and one command takes it
!(answers (fire t (put (set b a))) (fired published (terms t 1 (app "a") (app "b") (app "set" 1 2) (app "has" 3)) 4))
!(answers (fire t (both (set a b))) (fired published (terms t 5) 4 4))
!(answers facts ((has (set a b)) (has c)))
!(answers (command (query (kept (set b a)))) ((answer kept arguments (evidence 1)) (evidence 1 0-kept (parents)) (queried kept answered)))
!(answers (fire t (drop (set b a))) (fired published (terms t 5 (app "dropped" 3)) 5))
!(answers facts ((has c) (dropped (set a b))))
!(answers (fire t (drop (set a b))) (fired refused (terms t 6)))
!(answers (ask t (kept (set a b))) (asked refused (terms t 6)))
!(answers (prove (kept (set a b)) (derivation (inference (sequent 0 (arguments (set a b)) arguments (context)) 0 (reads 1)))) (proof invalid))
!(answers (prove (kept (set a b)) (derivation (inference (sequent 0 (arguments (set a b)) arguments (context)) 0 (reads 2)))) (proof invalid))
!(answers (fire t (put (set a b))) (fired published (terms t 6) 4))
!(answers (ask t (kept (set a b))) (asked answered (terms t 6)))
; it has the next number then, after the three atoms as they are written and the one that was dropped
!(answers (prove (kept (set a b)) (derivation (inference (sequent 0 (arguments (set a b)) arguments (context)) 0 (reads 5)))) (proof checked))
!(answers (prove (kept (set a b)) (derivation (inference (sequent 0 (arguments (set a b)) arguments (context)) 0 (reads 1)))) (proof invalid))
!(answers facts ((has c) (dropped (set a b)) (has (set a b))))

; one that is no set has it as often as it was written and put
!(change-state! &session (let $program (keeping multiset) (tcalc:open $program "")))
!(answers facts ((has (set a b)) (has (set a b)) (has c)))
!(answers (fire t (both (set b a))) (fired published (terms t 1 (app "a") (app "b") (app "set" 1 2) (app "has" 3)) 4 4))
!(answers facts ((has (set a b)) (has (set a b)) (has c) (has (set a b)) (has (set a b))))
!(answers (fire t (drop (set a b))) (fired published (terms t 5 (app "dropped" 3)) 5))
!(answers (fire t (drop (set a b))) (fired published (terms t 6) 5))
!(answers (fire t (drop (set a b))) (fired published (terms t 6) 5))
!(answers (ask t (kept (set a b))) (asked answered (terms t 6)))
!(answers (fire t (drop (set a b))) (fired published (terms t 6) 5))
!(answers (ask t (kept (set a b))) (asked refused (terms t 6)))
!(answers (fire t (drop (set a b))) (fired refused (terms t 6)))

; a derivation that is read again leaves the store as the commands have made it
!(answers (fire t (put d)) (fired published (terms t 6 (app "d") (app "has" 6)) 7))
!(answers (command (read-judgment (derivation (inference (sequent 0 (arguments d) arguments (context)) 0 (fresh 0 0) (parents) (reads 10) (members)))))
   ((judgment-proof checked (kept (arguments d) arguments))))
!(answers (command (read-judgment (derivation (inference (sequent 0 (arguments d) arguments (context)) 0 (fresh 0 0) (parents) (reads 3) (members)))))
   ((judgment-proof invalid)))
!(answers (ask t (kept d)) (asked answered (terms t 8)))

; ---- Another session has nothing of this one

!(change-state! &session (let $program (logic) (tcalc:open $program "")))
!(answers (line every) (line every none))
!(answers (terms t 1 ((app "@tuple" "a"))) (terms t 2))
!(answers (terms t 2 ((app "@tuple" "p" (of far 1000)))) refused)

; ---- New sorts

!(answers (ask t (ok ("p" ("b")))) refused)
!(answers (extend (result-sort "b" "P") ()) (extended "b"))
!(answers (ask t (ok ("p" ("b")))) (asked answered (terms t 2)))
!(answers (extend (telescope "list" (Pi "Sort" (A. (result "Sort")))) ()) (extended "list"))
!(answers (extend (telescope "nil" (Pi "Sort" (A. (result ("list" A))))) ()) (extended "nil"))
!(answers (extend (telescope "first" (Pi "Sort" (A. (Pi ("list" A) (x. (result ("P"))))))) ()) (extended "first"))
!(answers (ask t (ok ("p" ("first" ("N") ("nil" ("N")))))) (asked answered (terms t 2)))
!(answers (ask t (ok ("p" ("first" ("N") ("nil" ("P")))))) refused)
!(answers (ask t (ok ("p" ("first" ("list" ("N")) ("nil" ("list" ("N"))))))) (asked answered (terms t 2)))
!(answers (extend (result-sort "c" "Nothing") ()) refused)
!(answers (extend (result-sort "c" ("list")) ()) refused)
!(answers (extend (result-sort "c" ("list" ("a"))) ()) refused)
!(answers (extend (telescope "c" (Pi ("Nothing") (x. (result ("P"))))) ()) refused)

; a program that does not say what its sorts are has those that it uses
(= (unsorted)
   ((budget 20000) (step one) (native-binder lam)
    (result-sort "a" "T") (telescope "s" (Pi ("T") (x. (result ("T")))))
    (mode ok (in 0) (out) (sorts "T"))
    (infer 0-ok (($x ("T"))) --- (ok $x))))
!(change-state! &session (let $program (unsorted) (tcalc:open $program "")))
!(answers (extend (result-sort "b" "T") ()) (extended "b"))
!(answers (ask t (ok ("s" ("b")))) (asked answered (terms t 1)))
!(answers (extend (result-sort "c" "U") ()) refused)
!(answers (extend (result-sort "c" "Sort") ()) refused)
!(answers (extend (result-sort "c" ("a")) ()) refused)
!(answers (extend (telescope "c" (Pi ("U") (x. (result ("T"))))) ()) refused)
; what a built-in former makes of sorts is a sort
!(answers (extend (telescope "c" (Pi (HashBag "T") (x. (result ("T"))))) ()) (extended "c"))
!(answers (ask t (ok ("c" ((HashBag "T") ("a") ("b"))))) (asked answered (terms t 1)))
!(answers (ask t (ok ("c" ((HashBag "U") ("a"))))) refused)
!(answers (extend (telescope "d" (Pi (HashBag "U") (x. (result ("T"))))) ()) refused)
; but functions have a sort only where the program declares Arrow
!(answers (extend (telescope "d" (Pi (Arrow ("T") ("T")) (f. (result ("T"))))) ()) refused)
!(change-state! &session (let $program (logic) (tcalc:open $program "")))
!(answers (extend (telescope "d" (Pi (Arrow ("P") ("P")) (f. (result ("P"))))) ()) (extended "d"))
!(answers (terms t 1 ((app "@tuple" "a"))) (terms t 2))
!(answers (ask t (ok ("p" ("d" (x. ("s" x)))))) (asked answered (terms t 2)))
!(answers (ask t (ok ("p" ("d" (x. ("p" x)))))) refused)
!(answers (extend (telescope "e" (Pi (Arrow ("P") ("U")) (f. (result ("P"))))) ()) refused)

; ---- Sorts that are computed

; "at" takes a sort for each object of P, an object, and a member of the sort for that one
!(change-state! &session (let $program (logic) (tcalc:open $program "")))
!(answers (extend (telescope "list" (Pi ("P") (n. (result "Sort")))) ()) (extended "list"))
!(answers (extend (telescope "nil" (Pi ("P") (n. (result ("list" n))))) ()) (extended "nil"))
!(answers (extend (telescope "at" (Pi (Arrow ("P") "Sort") (F. (Pi ("P") (n. (Pi (@apply F n) (x. (result ("T"))))))))) ()) (extended "at"))
!(answers (extend (telescope "bt" (Pi (Arrow ("P") "Sort") (F. (Pi ("N") (n. (Pi (@apply F n) (x. (result ("T"))))))))) ()) refused)
!(answers (extend (telescope "bt" (Pi (Arrow ("P") ("P")) (F. (Pi ("P") (n. (Pi (@apply F n) (x. (result ("T"))))))))) ()) refused)
!(answers (extend (telescope "of" (Pi (Pi "Sort" (A. (Arrow A "Sort"))) (F. (result (@apply F ("P") ("a")))))) ()) (extended "of"))
!(answers (extend (telescope "bf" (Pi (Pi "Sort" (A. (Arrow A "Sort"))) (F. (result (@apply F ("N") ("a")))))) ()) refused)
!(answers (given nils (ok ("at" (n. ("list" n)) ("a") ("nil" ("a"))))) (given nils))
!(answers (given lins (ok ("at" (n. ("list" n)) ("a") ("nil" ("s" ("a")))))) refused)
; an entry with parts that fit: the function stays a part, since the sort of a later one is only its value
!(answers (terms e 1 ((construct "a") (construct "P") (lam 2 (construct "list" (bound 0 2))) (construct "nil" 1) (construct "at" 3 1 4))) (terms e 6))
!(answers (given nils-again (ok (of e 5))) (given nils-again))
!(answers (line nils-again) (line nils-again (sequent (context) (ok ("at" (lam ("list" ^0)) ("a") ("nil" ("a")))))))
!(answers (terms e 6 ((construct "s" 1) (construct "at" 3 6 4))) refused)
!(answers (terms e 6 ((construct "at" 1 4))) refused)
; the sort that a variable comes with is computed as well
!(answers (terms e 6 ((name 0 (app "@apply" 3 1)) (construct "at" 3 1 6) (construct "at" 3 (construct "s" 1) (name 0 (app "@apply" 3 (construct "s" 1)))))) (terms e 9))
!(answers (terms e 9 ((construct "at" 3 (construct "s" 1) 6))) refused)

; ---- Entries that leave out what sorts show

; "same" has a sort and two objects of it, and an object shows the sort
!(change-state! &session (let $program (logic) (tcalc:open $program "")))
!(answers (terms c 1 ((construct "a") (construct "s" 1) (construct "same" 1 2) (construct "P"))) (terms c 5))
!(answers (given c-same (ok (of c 3))) (given c-same))
!(answers (line c-same) (line c-same (sequent (context) (ok ("same" ("P") ("a") ("s" ("a")))))))
!(answers (terms c 5 ((construct "same" 4 1 2))) refused)
!(answers (terms c 5 ((construct "same" 1))) refused)
; the parts fit together, and the constructor is one of the program
!(answers (terms c 5 ((construct "same" 1 3))) refused)
!(answers (terms c 5 ((construct "s" 3))) refused)
!(answers (terms c 5 ((construct "nobody" 1))) refused)
!(answers (terms c 5 ((construct))) refused)
; a variable comes with its sort: a name, or an index below its binder
!(answers (terms c 5 ((name 3 4) (construct "same" 5 5) (construct "all" (abstract 5 6)) (construct "all" (lam 4 (construct "same" (bound 0 4) (bound 0 4)))))) (terms c 9))
!(answers (given c-all (ok (of c 7))) (given c-all))
!(answers (line c-all) (line c-all (sequent (context) (ok ("all" (lam ("same" ("P") ^0 ^0)))))))
!(answers (given c-all-again (ok (of c 8))) (given c-all-again))
!(answers (line c-all-again) (line c-all-again (sequent (context) (ok ("all" (lam ("same" ("P") ^0 ^0)))))))
!(answers (terms c 9 ((construct "all" (abstract (name 3 (construct "N")) 6)))) refused)
!(answers (terms c 9 ((construct "all" (lam (bound 0))))) refused)
!(answers (terms c 9 ((construct "s" (name 3)))) refused)
!(answers (terms c 9 ((name 3 1))) refused)
; what the sort of a variable is here decides nothing: a judgment has its own context
!(answers (given c-name (sequent (context (binding @3 ("P"))) (ok (of c 6)))) (given c-name))
!(answers (given c-other (sequent (context (binding @3 ("N"))) (ok (of c 6)))) refused)
; a field that no part shows is written, or it stands in the sort of the whole term
!(answers (extend (telescope "map" (Pi "Sort" (A. (Pi "Sort" (B. (result "Sort")))))) ()) (extended "map"))
!(answers (extend (telescope "constant" (Pi "Sort" (A. (Pi "Sort" (B. (Pi B (b. (result ("map" A B))))))))) ()) (extended "constant"))
!(answers (terms c 9 ((construct "constant" 4 1) (construct "map" 4 4) (construct-at 10 "constant" 1) (construct "same" 9 11))) (terms c 13))
!(answers (given c-constant (ok (of c 12))) (given c-constant))
!(answers (line c-constant) (line c-constant (sequent (context) (ok ("same" ("map" ("P") ("P")) ("constant" ("P") ("P") ("a")) ("constant" ("P") ("P") ("a")))))))
!(answers (terms c 13 ((construct "constant" 1))) refused)
!(answers (terms c 13 ((construct-at 10 "constant" 4 1))) refused)
!(answers (terms c 13 ((construct-at 10 "constant" 3))) refused)
!(answers (terms c 13 ((construct-at 4 "constant" 1))) refused)

; ---- The sort of an equation is the sort of the place where it is used

; Every text is a term of T and a term of U, and what "x" stands for is said at each of the two.
(= (places)
   ((budget 20000) (step one) (native-binder lam) (object-signature (String "T") (String "U"))
    (result-sort "T" "Sort") (result-sort "U" "Sort") (result-sort "All" "Sort")
    (result-sort "N" "Sort") (result-sort "0" "N") (telescope "Vec" (Pi "N" (n. (result "Sort"))))
    (telescope "f" (Pi "N" (n. (result ("Vec" n))))) (telescope "g" (Pi "N" (n. (result ("Vec" n)))))
    (telescope "all" (Pi (Pi "N" (n. ("Vec" n))) (f. (result "All"))))
    (mode stands (in 0 1) (out 2) (telescope (Pi "Sort" (A. (Pi A (x. (Pi A (y. (result "stands")))))))))
    (mode equal (in 0 1 2) (out) (telescope (Pi "Sort" (A. (Pi A (x. (Pi A (y. (result "equal")))))))))
    (infer 0-in-T --- (stands ("T") "x" "y"))
    (infer 1-in-U --- (stands ("U") "x" "z"))
    (infer 2-below (($n "N")) --- (stands ("Vec" $n) ("f" $n) ("g" $n)))
    (infer 3-equal (($A "Sort") ($a $A) ($b $A)) (prove $A $a = $b) --- (equal $A $a $b))
    (equation "Means" (at $A $a = $b (when (relation "stands" (sorts "Sort" $A $A) $A $a $b))))))

!(change-state! &session (let $program (places) (tcalc:open $program "")))
!(answers (ask t (equal ("T") "x" "y")) (asked answered (terms t 1)))
!(answers (ask t (equal ("U") "x" "z")) (asked answered (terms t 1)))
!(answers (ask t (equal ("T") "x" "z")) (asked incomplete (terms t 1)))
; a proof cites what is said at the sort of its place
!(answers (prove (equal ("T") "x" "y") (derivation (inference (sequent 0 (arguments ("T") "x" "y") (context)) 0)
    (computed (sequent 2 (arguments "T" "x" = "y") arguments (context)) 4 (prove "T" "x" = "y" (witness (forward "Means" (at) "y" (premises (judgment 1))))) (parents 1))
    (inference (sequent 1 (arguments ("T") "x" "y") (context)) 3 (parents 2)))) (proof checked))
!(answers (prove (equal ("T") "x" "z") (derivation (inference (sequent 0 (arguments ("U") "x" "z") (context)) 1)
    (computed (sequent 2 (arguments "T" "x" = "z") arguments (context)) 4 (prove "T" "x" = "z" (witness (forward "Means" (at) "z" (premises (judgment 1))))) (parents 1))
    (inference (sequent 1 (arguments ("T") "x" "z") (context)) 3 (parents 2)))) (proof invalid))
; below a binder the sort can name the bound variable, and what is said has to be said of this one
!(answers (prove (equal ("All") ("all" (n. ("f" n))) ("all" (n. ("g" n)))) (derivation (inference (sequent 0 (arguments ("Vec" @0) ("f" @0) ("g" @0)) (context (binding @0 "N"))) 2)
    (computed (sequent 2 (arguments "All" ("all" (n. ("f" n))) = ("all" (n. ("g" n)))) arguments (context)) 4 (prove "All" ("all" (n. ("f" n))) = ("all" (n. ("g" n))) (witness (forward "Means" (at 0 0) ("all" (n. ("g" n))) (premises (judgment 1))))) (parents 1))
    (inference (sequent 1 (arguments ("All") ("all" (n. ("f" n))) ("all" (n. ("g" n)))) (context)) 3 (parents 2)))) (proof checked))
!(answers (prove (equal ("All") ("all" (n. ("f" n))) ("all" (n. ("g" n)))) (derivation (inference (sequent 0 (arguments ("Vec" ("0")) ("f" ("0")) ("g" ("0"))) (context)) 2)
    (computed (sequent 2 (arguments "All" ("all" (n. ("f" n))) = ("all" (n. ("g" n)))) arguments (context)) 4 (prove "All" ("all" (n. ("f" n))) = ("all" (n. ("g" n))) (witness (forward "Means" (at 0 0) ("all" (n. ("g" n))) (premises (judgment 1))))) (parents 1))
    (inference (sequent 1 (arguments ("All") ("all" (n. ("f" n))) ("all" (n. ("g" n)))) (context)) 3 (parents 2)))) (proof invalid))
; what is given answers, too
!(answers (given before (stands ("T") "y" "w")) (given before))
!(answers (ask t (equal ("T") "x" "w")) (asked answered (terms t 1)))
!(answers (ask t (equal ("U") "x" "w")) (asked incomplete (terms t 1)))
; a new constant with the name of the text is another term, of its own sort
!(answers (extend (result-sort "V" "Sort") ()) (extended "V"))
!(answers (extend (result-sort "v" "V") ()) (extended "v"))
!(answers (extend (result-sort "x" "V") ((stands ("V") ("x") ("v")))) (extended "x"))
!(answers (ask t (equal ("V") ("x") ("v"))) (asked answered (terms t 1)))
!(answers (ask t (equal ("T") "x" "w")) (asked answered (terms t 1)))
!(answers (ask t (equal ("U") "x" "z")) (asked answered (terms t 1)))
!(answers (ask t (equal ("U") "x" "w")) (asked incomplete (terms t 1)))
!(answers (ask t (equal ("V") "x" ("v"))) refused)
!(answers (ask t (equal ("T") ("x") "y")) refused)

; In source order the first premise here never finishes. With its local
; allowance the later inference answers. No result or schedule crosses
; between requests, even when the input is exactly the same.
(= (turns)
   "(budget 500) (mode climb (in $n) (first)) (infer climb (climb (\"s\" $n)) --- (climb $n))
    (mode answer (in $n) (first (early 12))) (infer early (climb $n) --- (answer $n))
    (infer later --- (answer (\"a\"))) (admit found (read (say $n)) (answer $n) --- (said $n))")
!(change-state! &session (let $program (turns) (tcalc:open $program "")))
!(answers (command (ask t (answer ("a")) (budget 500))) ((asked answered (terms t 1))))
!(answers (command (ask t (answer ("a")) (budget 500 in-order))) ((asked incomplete (terms t 1))))
!(answers (command (ask t (answer ("a")))) ((asked answered (terms t 1))))
!(answers (command (ask-command t (say ("a")) (budget 500 in-order))) ((fired incomplete (terms t 1))))
!(answers facts ())
!(answers (fire t (say ("a"))) (fired published (terms t 1 "a" (app "@tuple" 1) (app "said" 2)) 3))
!(answers facts ((said ("a"))))

; ---- An entry is a value: the members of a set or a bag have no order

(= (differences $budget) (tcalc:open ((budget $budget) (mode apart (in $x $y)) (infer apart (check (/= $x $y)) --- (apart $x $y))) ""))
!(change-state! &session (differences 10000))
!(answers (terms t 1 ((app "a") (app "b") (app "set" 1 2) (app "set" 2 1) (app "set" 1 (app "c")) (app "bag" 1 2 1) (app "bag" 1 1 2) (app "bag" 1 2)))
   (terms t 9))
!(answers (prove (apart (of t 3) (of t 4)) (derivation (inference (sequent 0 (arguments (of t 3) (of t 4)) arguments (context)) 0))) (proof invalid))
!(answers (prove (apart (of t 3) (of t 5)) (derivation (inference (sequent 0 (arguments (of t 3) (of t 5)) arguments (context)) 0))) (proof checked))
!(answers (prove (apart (of t 6) (of t 7)) (derivation (inference (sequent 0 (arguments (of t 6) (of t 7)) arguments (context)) 0))) (proof invalid))
!(answers (prove (apart (of t 6) (of t 8)) (derivation (inference (sequent 0 (arguments (of t 6) (of t 8)) arguments (context)) 0))) (proof checked))
!(answers (prove (apart (set a b) (set b a)) (derivation (inference (sequent 0 (arguments (of t 3) (of t 4)) arguments (context)) 0))) (proof invalid))
!(answers (prove (apart (set b a) (set c a)) (derivation (inference (sequent 0 (arguments (set a b) (of t 5)) arguments (context)) 0))) (proof checked))

; also where the first set comes in a question, a lemma or a proof
(= (comparing) (tcalc:open ((budget 10000) (mode apart (in $x $y)) (mode same (in $x $y))
                            (infer apart (check (apart $x $y)) --- (apart $x $y)) (infer same --- (same $x $x))) ""))
!(change-state! &session (comparing))
!(answers (ask t (sequent (context (binding @0 (Item))) (same (set a @0) (set @0 a)))) (asked answered (terms t 1)))
!(change-state! &session (comparing))
!(answers (ask t (sequent (context (binding @0 (Item))) (apart (set a @0) (set @0 a)))) (asked refused (terms t 1)))
!(change-state! &session (comparing))
!(answers (lemma swapped (derivation (inference (sequent 1 (arguments (set a @0) (set @0 a)) arguments (context (binding @0 (Item)))) 1))) (lemma swapped checked))
!(change-state! &session (comparing))
!(answers (lemma swapped (derivation (inference (sequent 0 (arguments (set a @0) (set @0 a)) arguments (context (binding @0 (Item)))) 0))) (lemma swapped invalid))
!(change-state! &session (comparing))
!(answers (prove (same (set a b) (set b a)) (derivation (inference (sequent 1 (arguments (set b a) (set b a)) arguments (context)) 1))) (proof checked))
!(change-state! &session (comparing))
!(answers (prove (apart (set a b) (set b a)) (derivation (inference (sequent 0 (arguments (set a b) (set b a)) arguments (context)) 0))) (proof invalid))

; ---- What an entry has to walk through is paid from the budget

; the name 0 stands in entry 12 below 0 to 11 binders, and that is where it is looked for
(= (pairs)
   ((name 0) (app "pair" 1 (lam 1)) (app "pair" 2 (lam 2)) (app "pair" 3 (lam 3)) (app "pair" 4 (lam 4)) (app "pair" 5 (lam 5))
    (app "pair" 6 (lam 6)) (app "pair" 7 (lam 7)) (app "pair" 8 (lam 8)) (app "pair" 9 (lam 9)) (app "pair" 10 (lam 10)) (app "pair" 11 (lam 11))))
!(change-state! &session (differences 1000))
!(let $entries (pairs) (answers (terms t 1 $entries) (terms t 13)))
!(answers (terms t 13 ((abstract 1 12) (at 13 (app "a")))) (terms t 15))
!(change-state! &session (differences 40))
!(let $entries (pairs) (answers (terms t 1 $entries) (terms t 13)))
!(answers (terms t 13 ((abstract 1 2) (at 13 (app "a")))) (terms t 15))
!(answers (terms t 15 ((abstract 1 12))) refused)

; ---- Control characters in a text

; They come to a session as they are, in its program and in a question, so none of them is the letter that writes it.
(= (outcome $s $goal) (case (tcalc:ask $s t $goal) (((asked $outcome $table) $outcome) ($other $other))))
(= (apart $control $letter)
   (let* (($s (tcalc:open ((mode is (in $a) (out)) (infer is --- (is $control)) (mode eq (in $a $b) (out)) (infer eq --- (eq $x $x))) ""))
          ($said ((outcome $s (is $control)) (outcome $s (is $letter)) (outcome $s (eq $control $control)) (outcome $s (eq $control $letter)))))
      (compared $said (answered refused answered refused))))
!(apart "\x00" "0")
!(apart "\x08" "b")
!(apart "\x09" "t")
!(apart "\x0a" "n")
!(apart "\x0c" "f")
!(apart "\x0d" "r")
!(apart "\x1b" "e")
!(apart "\x7f" "x")

; ---- An atom that is not read

; no question is answered then, and no atom is told, the second time as little as the first
!(change-state! &session (tcalc:open ((budget 1000) (mode p (in $a) (out)) (infer p (read (fact $x)) --- (p $x)) (fact a) (fact $u) (fact b)) ""))
(: unread (-> Atom %Undefined%))
(= (unread $operation)
   (case (perform (session) $operation)
     (((Error $form $message) (compared $message "error: could not read the entry store as closed terms")) ($answer (wrong $answer)))))
!(unread facts)
!(unread (ask t (p b)))
!(unread (ask t (p b)))
!(unread facts)
!(change-state! &session (tcalc:open ((budget 1000) (mode p (in $a) (out)) (infer p (read (fact $x)) --- (p $x)) (fact a) (fact b)) ""))
!(answers facts ((fact a) (fact b)))
!(answers (ask t (p b)) (asked answered (terms t 1)))

!(change-state! &session closed)
!(answers (line every) refused)
!(case (tcalc:open ((budget 10) (infer)) "") (((Error $form $message) right) ($session (wrong $session expected refused))))
