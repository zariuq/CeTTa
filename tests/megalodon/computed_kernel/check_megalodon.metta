; The command tools/check_megalodon.metta: its exit status and what it prints. Run it in its own directory,
; with the compiled definition and the cetta that runs the command as its arguments.
!(import! &self "../../proof_checkers/commands.metta")
!(test (command "check_megalodon.metta" (PROGRAM "small.sexpr" "check_megalodon.metta"))
       (1 ("(\"small.sexpr\" (Checked (Accepted 18) (asked 5) (theorems 4) (axioms (\"Subq_ref\")) (admitted ())))"
           "(\"check_megalodon.metta\" (Checked (Refused 1 (NoToken 1 1)) (asked 0) (theorems 0) (axioms ()) (admitted ())))" "")))
; 0 is a right document, 1 a wrong one, 2 one of which nothing is known, and 3 is no verdict. The worst one
; counts.
!(test (statuses "check_megalodon.metta" (
          ("a right document" 0 (PROGRAM "small.sexpr"))
          ("a wrong document" 1 (PROGRAM "check_megalodon.metta"))
          ("a budget that is enough" 0 ("--budget" "1000000" PROGRAM "small.sexpr"))
          ("a budget that is not enough" 2 ("--budget" "50" PROGRAM "small.sexpr"))
          ("a right document, read by a parser" 0 ("--reader" "parser" PROGRAM "small.sexpr"))
          ("a wrong document, read by a parser" 1 ("--reader" "parser" PROGRAM "check_megalodon.metta"))
          ("ordinary parameters have no type variables" 1 (PROGRAM "mathdata_choice.sexpr"))
          ("monomorphic parameters" 1 ("--parameters" "monomorphic" PROGRAM "mathdata_choice.sexpr"))
          ("a type scheme" 0 ("--parameters" "polymorphic" PROGRAM "mathdata_choice.sexpr"))
          ("a type scheme via the parser" 0 ("--reader" "parser" "--parameters" "polymorphic" PROGRAM "mathdata_choice.sexpr"))
          ("unknown parameter policy" 3 ("--parameters" "any" PROGRAM "mathdata_choice.sexpr"))
          ("repeated parameter policy" 3 ("--parameters" "monomorphic" "--parameters" "polymorphic" PROGRAM "mathdata_choice.sexpr"))
          ("a reader that is not there" 3 ("--reader" "none" PROGRAM "small.sexpr"))
          ("a document that is not there" 3 (PROGRAM "none.sexpr"))
          ("a program that is none" 3 ("small.sexpr" "small.sexpr"))
          ("no document" 3 (PROGRAM))))
       (16 ()))
; The last theorem is proved by another one than the axiom.
(= (proved-by $cited)
   (let* (($text (fs:read-text "small.sexpr")) ($parts (str:split "(KNOWN \"Subq_ref\")" $text)) ($changed (str:join $cited $parts)))
     (command-on "check_megalodon.metta" "check_megalodon.sexpr" $changed (PROGRAM FILE))))
!(test (proved-by "(KNOWN \"Subq_ref\")") 0)
!(test (proved-by "(PTPAP (KNOWN \"eq_ref\") (SET))") 1)
!(test (proved-by "(KNOWN \"eq_ref\")") 1)
