; The command tools/check_mm0_spec.metta: its exit status and what it prints. Run it in its own directory, with the
; compiled definition (runtime/checkers/mm0.tcalc) and the cetta that runs the command as its arguments.
!(import! &self "../../proof_checkers/commands.metta")
!(test (command "check_mm0_spec.metta" (PROGRAM "small.mm0" "small.mmu" "small.mm0" "notations.mmu"))
       (1 ("((\"small.mm0\" \"small.mmu\") (Checked (Accepted 34) (asked 16) (specified 32) (theorems 16) (axioms 7) (defs 4)))"
           "((\"small.mm0\" \"notations.mmu\") (Checked (Refused 5 \"int\" (Expected Term \"im\" (specification 8))) (asked 0) (specified 32) (theorems 0) (axioms 0) (defs 0)))" "")))
; 0 is a proof file that proves its specification, 1 one that does not, 2 one that met a limit or has something that is
; not read, and 3 is no verdict. The worst pair counts.
!(test (statuses "check_mm0_spec.metta" (
          ("a right pair" 0 (PROGRAM "small.mm0" "small.mmu"))
          ("another right pair" 0 (PROGRAM "notations.mm0" "notations.mmu"))
          ("two right pairs" 0 (PROGRAM "small.mm0" "small.mmu" "notations.mm0" "notations.mmu"))
          ("another proof file" 1 (PROGRAM "small.mm0" "notations.mmu"))
          ("a right pair after a wrong one" 1 (PROGRAM "small.mm0" "notations.mmu" "small.mm0" "small.mmu"))
          ("a wrong pair after a right one" 1 (PROGRAM "small.mm0" "small.mmu" "small.mm0" "notations.mmu"))
          ("the two files are exchanged" 1 (PROGRAM "small.mmu" "small.mm0"))
          ("a budget that is enough" 0 ("--budget" "10000000" PROGRAM "small.mm0" "small.mmu"))
          ("a budget that is not enough" 2 ("--budget" "1" PROGRAM "small.mm0" "small.mmu"))
          ("a budget that is no number" 3 ("--budget" "much" PROGRAM "small.mm0" "small.mmu"))
          ("a right pair, read by parsers" 0 ("--reader" "parser" PROGRAM "small.mm0" "small.mmu"))
          ("another proof file, read by parsers" 1 ("--reader" "parser" PROGRAM "small.mm0" "notations.mmu"))
          ("a reader that is not there" 3 ("--reader" "none" PROGRAM "small.mm0" "small.mmu"))
          ("an option that is not there" 3 ("--color" "1000000" PROGRAM "small.mm0" "small.mmu"))
          ("a program that is not there" 3 ("none.tcalc" "small.mm0" "small.mmu"))
          ("a program that is none" 3 ("small.mmu" "small.mm0" "small.mmu"))
          ("a specification that is not there" 3 (PROGRAM "none.mm0" "small.mmu"))
          ("a proof file that is not there" 3 (PROGRAM "small.mm0" "none.mmu"))
          ("a specification without a proof file" 3 (PROGRAM "small.mm0"))
          ("a second specification without a proof file" 3 (PROGRAM "small.mm0" "small.mmu" "notations.mm0"))
          ("no files" 3 (PROGRAM))
          ("nothing" 3 ())))
       (22 ()))

; Imports. A file stands for its statements, once, where the first import of it is.
(= (importing $specification $proofs)
   (command-on "check_mm0_spec.metta" "check_mm0_spec_import.mm0" $specification (PROGRAM FILE $proofs)))
(= (small $before $behind)
   (let $here "import \"../tests/mm0/computed_kernel/small.mm0\";\n"
     (importing (str:join "" ($before $here $behind)) "small.mmu")))
!(test (small "" "") 0)
!(test (small "-- a comment\n" "import \"../tests/mm0/computed_kernel/small.mm0\"; -- again\n") 0)
!(test (small "" "theorem again: $ tru $;\n") 1)
!(test (small "import \"none.mm0\";\n" "") 3)
; An import that comes back to a file that is open: some programs leave it out, others stop.
!(test (small "import \"check_mm0_spec_import.mm0\";\n" "") 2)
