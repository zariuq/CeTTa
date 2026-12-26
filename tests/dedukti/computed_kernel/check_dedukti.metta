; The command tools/check_dedukti.metta: its exit status and what it prints. Run it in its own
; directory, with the compiled definition and the cetta that runs the command as its arguments.
!(import! &self "../../proof_checkers/commands.metta")
!(test (command "check_dedukti.metta" (PROGRAM "first.dk" "turn.dk"))
       (1 ("(\"first.dk\" (Checked (Accepted 3) (asked 3)))"
           "(\"turn.dk\" (Checked (Refused \"round\" 0 (Circle \"turn\")) (asked 0)))" "")))
; There is one line for a file, and it has only printable characters, whatever the names are.
!(test (case (command "check_dedukti.metta" (PROGRAM "a\r\n\x1b[2Kb.dk"))
         (((3 ($line "")) (str:is-all-in print $line)) ($other $other)))
       true)
; 0 is a right file, 1 a wrong one, 2 one of which nothing is known, and 3 is no verdict. The worst file
; counts.
!(test (statuses "check_dedukti.metta" (
          ("a right file" 0 (PROGRAM "first.dk"))
          ("a wrong file" 1 (PROGRAM "turn.dk"))
          ("a right file after a wrong one" 1 (PROGRAM "turn.dk" "first.dk"))
          ("a file that is left undecided" 2 (PROGRAM "undecided.dk"))
          ("a budget that is enough" 0 ("--budget" "1000000" PROGRAM "first.dk"))
          ("a budget that is not enough to read" 2 ("--budget" "1" PROGRAM "first.dk"))
          ("a budget that is not enough" 2 ("--reader" "parser" "--budget" "1" PROGRAM "first.dk"))
          ("a limit after a wrong file" 2 ("--reader" "parser" "--budget" "1" PROGRAM "turn.dk" "first.dk"))
          ("a budget that is no number" 3 ("--budget" "much" PROGRAM "first.dk"))
          ("a right file, read by a parser" 0 ("--reader" "parser" PROGRAM "first.dk"))
          ("a wrong file, read by a parser" 1 ("--reader" "parser" PROGRAM "turn.dk"))
          ("a file that is no module, read by a parser" 3 ("--reader" "parser" PROGRAM "check_dedukti.metta"))
          ("a reader that is not there" 3 ("--reader" "none" PROGRAM "first.dk"))
          ("an option that is not there" 3 ("--color" "1000000" PROGRAM "first.dk"))
          ("a program that is not there" 3 ("none.tcalc" "first.dk"))
          ("a program that is none" 3 ("first.dk" "first.dk"))
          ("a file that is not there" 3 (PROGRAM "none.dk"))
          ("a file that is no module" 3 (PROGRAM "check_dedukti.metta"))
          ("no file" 3 (PROGRAM))
          ("nothing" 3 ())))
       (20 ()))
; A value has the type of its constant, or another one. A module is looked for in the folders that the
; options name, and nothing is known of a file whose module is not found.
(= (other $value $arguments)
   (let $text (str:concat "B : Type. a : first.A. b : B. def c : first.A := " $value)
     (command-on "check_dedukti.metta" "check_dedukti.dk" $text $arguments)))
!(test (other "a." ("--folder" "." PROGRAM FILE)) 0)
!(test (other "b." ("--folder" "." PROGRAM FILE)) 1)
!(test (other "a." ("--folder" "../computed_kernel/" "--budget" "1000000" PROGRAM FILE)) 0)
!(test (other "a." (PROGRAM FILE)) 2)
