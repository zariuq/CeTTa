; The command tools/check_hol_light.metta: its exit status and what it prints. Run it in its own directory,
; with the compiled definition and the cetta that runs the command as its arguments.
!(import! &self "../../proof_checkers/commands.metta")
!(test (command "check_hol_light.metta" (PROGRAM "small.txt" "check_hol_light.metta"))
       (1 ("(\"small.txt\" (Checked (Accepted 115) (asked 24) (theorems 17) (axioms (\"ETA_AX\")) (definitions 4) (type-definitions 4) (declared ())))"
           "(\"check_hol_light.metta\" (Checked (Invalid 1 (NoToken 1 20)) (asked 0) (theorems 0) (axioms ()) (definitions 0) (type-definitions 0) (declared ())))" "")))
; 0 is a right record, 1 a wrong one, 2 one of which nothing is known, and 3 is no verdict. The worst one counts.
!(test (statuses "check_hol_light.metta" (
          ("a right record" 0 (PROGRAM "small.txt"))
          ("a wrong record" 1 (PROGRAM "check_hol_light.metta"))
          ("a budget that is enough" 0 ("--budget" "1000000" PROGRAM "small.txt"))
          ("a budget that is not enough to read" 2 ("--budget" "20" PROGRAM "small.txt"))
          ("a budget that is not enough" 2 ("--reader" "lines" "--budget" "20" PROGRAM "small.txt"))
          ("a right record, read by a parser" 0 ("--reader" "parser" PROGRAM "small.txt"))
          ("a wrong record, read by a parser" 1 ("--reader" "parser" PROGRAM "check_hol_light.metta"))
          ("a right record, read by its signs" 0 ("--reader" "lines" PROGRAM "small.txt"))
          ("a wrong record, read by its signs" 1 ("--reader" "lines" PROGRAM "check_hol_light.metta"))
          ("a reader that is not there" 3 ("--reader" "none" PROGRAM "small.txt"))
          ("a record that is not there" 3 (PROGRAM "none.txt"))
          ("a program that is none" 3 ("small.txt" "small.txt"))
          ("no record" 3 (PROGRAM))))
       (13 ()))
; A record of which a part is left out.
(= (without $part)
   (let* (($text (fs:read-text "small.txt")) ($parts (str:split $part $text)) ($changed (str:join "" $parts)))
     (command-on "check_hol_light.metta" "check_hol_light.txt" $changed (PROGRAM FILE))))
!(test (without "no such part") 0)
!(test (without "n|26|\"COPY\"\n") 1)
!(test (without "\nz|114") 1)
