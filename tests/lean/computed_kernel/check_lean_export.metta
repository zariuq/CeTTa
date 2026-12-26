; The command tools/check_lean_export.metta: its exit status and what it prints. Run it in its own
; directory, with the compiled definition and the cetta that runs the command as its arguments.
!(import! &self fs)
!(import! &self str)
!(import! &self proc)
!(import! &self system)
!(import! &self "../statements/changes.metta")
!(bind! &arguments (new-state ()))
!(let* (((cons $first (cons $second ())) (system:args))
        ($program (str:concat $first "")) ($cetta (str:concat $second "")))
   (change-state! &arguments ($program $cetta)))
; The exit status of the command with these arguments, and the lines that it prints. PROGRAM stands
; for the compiled definition.
(= (check $arguments)
   (let* ((($program $cetta) (get-state &arguments))
          ($given (map-atom $arguments $x (if (== $x PROGRAM) $program $x)))
          ($all (append ($cetta "--no-results" "--lang" "petta" "../../../tools/check_lean_export.metta") $given))
          ((proc:result (proc:exited $status) $_cause $printed $_errors $_capture) (proc:run $all ()))
          ($lines (str:split "\n" $printed)))
     ($status $lines)))
!(test (check (PROGRAM "files/theorems.ndjson"))
       (0 ("(Checked (Stated 3) (asked 3) (computed 0) (axioms (\"P\")) (aside ()))" "")))
!(test (check (PROGRAM "files/theorems.ndjson" "second" "third"))
       (0 ("(Checked (Stated 3) (asked 3) (computed 0) (axioms (\"P\")) (aside ()))"
           "(Rests \"second\" (\"P\"))" "(NotDeclared \"third\")" "")))

; 0 is a right file, 1 a wrong one, 2 a limit or a question that is not decided, and 3 is no verdict.
(= (statuses) (
   ("a right file" 0 (PROGRAM "files/theorems.ndjson"))
   ("a right file in the format 3.1" 0 (PROGRAM "../statements/files/older.ndjson"))
   ("a budget that is enough" 0 ("--budget" "1000000" PROGRAM "files/theorems.ndjson"))
   ("a budget that is not enough" 2 ("--budget" "1" PROGRAM "files/theorems.ndjson"))
   ("a budget that is no number" 3 ("--budget" "much" PROGRAM "files/theorems.ndjson"))
   ("a reader that is none" 3 ("--reader" "none" PROGRAM "files/theorems.ndjson"))
   ("a file that is not there" 3 (PROGRAM "files/none.ndjson"))
   ("a program that is not there" 3 ("none.tcalc" "files/theorems.ndjson"))
   ("a program that is none" 3 ("Conversion.lean" "files/theorems.ndjson"))
   ("no file" 3 (PROGRAM))
   ("nothing" 3 ())))
(= (status-of-each)
   (let* (($table (statuses)) (($what $status $given) (superpose $table)) (($is $_lines) (check $given)))
     (if (== $is $status) right ($what $is))))
!(test (tally (collapse (status-of-each))) (11 ()))
; A cetta that does not stand beside the folder lib names the file that the command then lacks. The libraries that the
; command imports are found all the same: they are looked for in the present folder too.
(= (by-a-cetta-elsewhere $file)
   (let* ((($program $cetta) (get-state &arguments)) ($root (system:runtime-root))
          ($elsewhere (str:concat $root "/runtime/lean/elsewhere"))
          ($command (str:join " && " ("cd \"$1\"" "mkdir -p \"$2\"" "cp \"$3\" \"$2/cetta\""
             "\"$2/cetta\" --no-results --lang petta tools/check_lean_export.metta \"$4\" \"$5\"")))
          ((proc:result (proc:exited $status) $_cause $printed $_errors $_capture)
           (proc:run ("/bin/sh" "-c" $command "sh" $root $elsewhere $cetta $program $file) ()))
          ($_removed (fs:remove (str:concat $elsewhere "/cetta"))) ($_gone (fs:remove-directory $elsewhere)))
     ($status $printed)))
!(test (let* ((($status $printed) (by-a-cetta-elsewhere "tests/lean/computed_kernel/files/theorems.ndjson"))
              ((Checked (Undecided 0 0 (NoFile $file $_why)) $_asked $_computed $_axioms $_aside) (sread $printed)))
         ($status (str:ends-with $file "/elsewhere/lib/lean_session.tcalc")))
       (3 true))
; The same for a file with this text.
(= (check-text $text)
   (let* (($file (str:concat (system:runtime-root) "/runtime/lean/check_lean_export.ndjson"))
          ($_written (fs:write $file $text)) ($said (check (PROGRAM $file))) ($_removed (fs:remove $file)))
     $said))
(= (status-of $text) (let ($status $_lines) (check-text $text) $status))
(= (text-of $lines) (let $text (str:join "\n" $lines) (str:concat $text "\n")))
; The second theorem cites itself; or its line is not all there.
!(test (let* (($lines (fs:read-lines "files/theorems.ndjson")) ($text (text-of $lines))) (status-of $text)) 0)
!(test (let* (($lines (fs:read-lines "files/theorems.ndjson"))
              ($new (changed $lines ((14 "thm" "value" 3)))) ($text (text-of $new)))
         (status-of $text))
       1)
; It proves another statement than it says.
!(test (let* (($lines (fs:read-lines "files/theorems.ndjson"))
              ($new (changed $lines ((14 "thm" "type" 1)))) ($text (text-of $new)))
         (status-of $text))
       1)
!(test (let* (($lines (fs:read-lines "files/theorems.ndjson")) ($text (text-of $lines))
              ($n (- (str:byte-length $text) 9)) ($cut (str:byte-slice $text 0 $n)))
         (status-of $cut))
       3)
; The two rules of Or.rec are exchanged, each with the name of the other one: in the format 3.1 a recursor
; into Prop has rules, and they are asked like all others.
!(test (let* (($lines (fs:read-lines "../statements/files/older.ndjson"))
              ($new (changed $lines ((204 "inductive" "recs" 0 "rules" 0 "rhs" 158)
                                     (204 "inductive" "recs" 0 "rules" 1 "rhs" 152))))
              ($text (text-of $new)))
         (status-of $text))
       1)
; The verdict stands on one line that a terminal shows as it is, whatever the names are: here the axiom has a
; line break in its name, a delete, and a character that turns the direction of writing.
!(test (let* (($lines (fs:read-lines "files/theorems.ndjson")) ($name (str:from-codepoints (80 10 127 8238 81)))
              ($new (changed $lines ((2 "str" "str" $name)))) ($text (text-of $new)))
         (check-text $text))
       (0 ("(Checked (Stated 3) (asked 3) (computed 0) (axioms (\"P\\n\\x7f\\xe2\\x80\\xaeQ\")) (aside ()))" "")))
; Classical.choice, line 151, is declared after the lines that mention the constructors of Or and before
; the declaration of Or, line 204. So the file is read a second time, and each axiom is named once.
!(test (let* (($lines (fs:read-lines "../statements/files/older.ndjson"))
              ($choice (index-atom $lines 150)) ($or (index-atom $lines 203))
              ($both (str:join "\n" ($choice $or))) ($later (with-text $lines 204 $both))
              ($new (without $later 150)) ($text (text-of $new))
              (($status (cons $line $_end)) (check-text $text))
              ((Checked $verdict $_asked $_computed $axioms $_aside) (sread $line)))
         ($status $verdict $axioms))
       (0 (Stated 7) (axioms ("propext" "Classical.choice"))))
; With --progress each question is announced, by its number and the line of the file.
!(test (let ($status $lines) (check ("--progress" PROGRAM "files/theorems.ndjson"))
         (let ($first $second $third $_verdict $_end) $lines ($status $first $second $third)))
       (0 "(Asking 0 4)" "(Asking 1 13)" "(Asking 2 14)"))

; What reads the lines makes no difference: a program of the calculus or a parser, both made from the grammar of JSON
; texts, or the JSON library. The answers that are not the same as without the option.
(= (by-each-reader $file)
   (let* (($usual (check (PROGRAM $file))) ($reader (superpose ("transform" "parser" "json")))
          ($said (check ("--reader" $reader PROGRAM $file))))
     (if (== $said $usual) (empty) ($file $reader $said))))
!(test (collapse (by-each-reader (superpose ("files/theorems.ndjson" "../statements/files/older.ndjson"
                                             "../statements/files/nested.ndjson" "../statements/files/records.ndjson"))))
       ())
; A line that is no JSON text. By the grammar it is said where it goes wrong.
(= (with-a-wrong-line $reader)
   (let* (($lines (fs:read-lines "files/theorems.ndjson")) ($new (with-text $lines 3 "{\"in\":2,}")) ($text (text-of $new))
          ($file (str:concat (system:runtime-root) "/runtime/lean/check_lean_export.ndjson")) ($_written (fs:write $file $text))
          (($status (cons $line $_end)) (check ("--reader" $reader PROGRAM $file))) ($_removed (fs:remove $file))
          ((Checked $verdict $_asked $_computed $_axioms $_aside) (sread $line)))
     ($status $verdict)))
!(test (map-atom ("transform" "parser" "json") $reader (with-a-wrong-line $reader))
       ((1 (Refused 0 3 (NoParse 3 9 (expected Text)))) (1 (Refused 0 3 (NoParse 3 9 (expected Text)))) (1 (Refused 0 3 Form))))
