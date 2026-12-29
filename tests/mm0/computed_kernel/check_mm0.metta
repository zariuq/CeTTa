; The command tools/check_mm0.metta: its exit status and what it prints. Run it in its own
; directory, with the compiled definition (runtime/checkers/mm0.tcalc) and the cetta that runs
; the command as its arguments.
!(import! &self "../../proof_checkers/commands.metta")
!(test (command "check_mm0.metta" (PROGRAM "small.mmu" "check_mm0.metta"))
       (1 ("(\"small.mmu\" (Checked (Accepted 34) (asked 16) (theorems 16) (axioms 7) (defs 4)))"
           "(\"check_mm0.metta\" (Checked (Invalid 1 (NoToken 1 1)) (asked 0) (theorems 0) (axioms 0) (defs 0)))" "")))
; 0 is a right library, 1 a wrong one, 2 one that met a limit or is undecided, and 3 is no verdict.
; The worst file counts.
!(test (statuses "check_mm0.metta" (
          ("a right library" 0 (PROGRAM "small.mmu"))
          ("a wrong library" 1 (PROGRAM "check_mm0.metta"))
          ("a right library after a wrong one" 1 (PROGRAM "check_mm0.metta" "small.mmu"))
          ("a budget that is enough" 0 ("--budget" "10000000" PROGRAM "small.mmu"))
          ("a budget that is not enough" 2 ("--budget" "1" PROGRAM "small.mmu"))
          ("a limit after a wrong library" 2 ("--budget" "1" PROGRAM "check_mm0.metta" "small.mmu"))
          ("a budget that is no number" 3 ("--budget" "much" PROGRAM "small.mmu"))
          ("a right library, read by a parser" 0 ("--reader" "parser" PROGRAM "small.mmu"))
          ("a wrong library, read by a parser" 1 ("--reader" "parser" PROGRAM "check_mm0.metta"))
          ("a reader that is not there" 3 ("--reader" "none" PROGRAM "small.mmu"))
          ("an option that is not there" 3 ("--color" "1000000" PROGRAM "small.mmu"))
          ("a program that is not there" 3 ("none.tcalc" "small.mmu"))
          ("a program that is none" 3 ("small.mmu" "small.mmu"))
          ("a library that is not there" 3 (PROGRAM "none.mmu"))
          ("no library" 3 (PROGRAM))
          ("nothing" 3 ())))
       (16 ()))
; Every library is checked, however many there are: also a wrong one behind 300 right ones.
(= (times $n $x) (if (== $n 0) () (let $more (times (- $n 1) $x) (cons $x $more))))
!(test (let* (($right (times 300 FILE)) ($arguments (append (cons PROGRAM $right) ("check_mm0.metta"))))
         (command-on "check_mm0.metta" "check_mm0_many.mmu" "(sort wff)\n" $arguments))
       1)
; A theorem proved by ? (sorry) is invalid (exit 1), while its proved twin is accepted (exit 0).
(= (with-proof $pf)
   (let $text (str:concat "(sort wff strict provable)\n(term a () (wff ()))\n(axiom ax () () (a))\n(theorem g () () (a) () " (str:concat $pf ")\n"))
     (command-on "check_mm0.metta" "check_mm0_sorry.mmu" $text (PROGRAM FILE))))
!(test (with-proof "(ax ())") 0)
!(test (with-proof "?") 1)
; Valid MM0 construct not read here ((output string)) exits 2 (NotRead), never 1 (Invalid).
!(test (command-on "check_mm0.metta" "check_mm0_io.mmu" "(sort string strict free)\n(output string)\n" (PROGRAM FILE)) 2)
