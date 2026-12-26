; What the commands share that check files (lib/checker_session.metta), except how they read a text (reading.metta): the
; parsers beside the programs, the lines of a source, and what a verdict says. The argument is the folder with the compiled
; programs. What this test writes is in the folder runtime, and it removes it again.
!(import! &self "../../lib/checker_session.metta")
!(import! &self "../../lib/mg_source.metta")
!(import! &self "../../lib/dk_source.metta")
!(import! &self "../../lib/mm0_source.metta")

; The parsers beside the programs are those that the readers look for: they have the language of the parser that
; a reader compiles.
(= (language $parser)
   (let* (((cons ParserInfoV1 (cons $name $_more)) (langdef:parser-info $parser))
          ($_closed (langdef:close-parser $parser)))
     $name))
(= (beside $program)
   (let* (((cons $folder ()) (system:args)) ($file (str:join "" ($folder "/" $program ".parser"))))
     (language (langdef:load-parser-artifact $file))))
!(test (== (beside "megalodon") (language (mg:source-parser))) true)
!(test (== (beside "dedukti") (language (dk:source-parser))) true)
!(test (== (beside "mm0") (language (mm0:source-parser))) true)
!(test (== (beside "mm0") (language (mg:source-parser))) false)

; ---- The lines of a source. A line comes without its end, from a file as from a list.
(= (written) (str:join "/" ((system:runtime-root) "runtime" "session_test.txt")))
!(bind! &seen (new-state ()))
(= (see $line) (let* (($all (get-state &seen)) ($_kept (change-state! &seen (cons $line $all)))) true))
(= (seen $source)
   (let* (($_none (change-state! &seen ())) ($done (checker:each-line $source see)) ($lines (get-state &seen)))
     ($done $lines)))
(= (seen-in $text) (let* (($file (written)) ($_written (fs:write $file $text))) (seen (File $file))))
!(test (seen (Lines ("a" "" "b"))) (done ("b" "" "a")))
!(test (seen-in "a\n\nb\n") (done ("b" "" "a")))
!(test (seen-in "a\n\nb") (done ("b" "" "a")))
!(test (seen-in "") (done ()))
; Every line is whole, however long it is and wherever it lies in the file. A file is read in parts, and their size is
; mostly a power of two.
(= (doubled $text $times) (if (== $times 0) $text (let $twice (str:concat $text $text) (doubled $twice (- $times 1)))))
!(bind! &long (new-state (doubled "x" 17)))
(= (long $bytes) (str:byte-slice (get-state &long) 0 $bytes))
(= (as-written $lines)
   (let* (($text (str:join "\n" $lines)) (($done $seen) (seen-in $text)) ($again (reverse $seen))) (== ($done $again) (done $lines))))
!(test (collapse (let* (($part (superpose (4096 8192 16384 32768 65536))) ($more (superpose (-3 -2 -1 0 1)))
                        ($bytes (+ $part $more)) ($x (long $bytes)))
                   (if (as-written ("a" $x "" "b" $x "c")) (empty) $bytes)))
       ())
(= (numbered $n $lines)
   (if (== $n 0) $lines
       (let* (($left (- $n 1)) ($number (str:number->string $left)) ($x (long 100)) ($line (str:concat $number $x)))
         (numbered $left (cons $line $lines)))))
!(test (let $lines (numbered 1000 ()) (as-written $lines)) true)
!(test (case (let $_removed (fs:remove (written)) (seen (File (written))))
         ((((NoFile $_file $_why) ()) no-file)))
       no-file)
; It ends with the first line for which DO does not answer true, or not exactly once.
(= (say $line) (case $line (("none" (empty)) ("twice" (superpose (true true))) ("stop" (Stopped here)) ($_ (see $line)))))
(= (said $source)
   (let* (($_none (change-state! &seen ())) ($end (checker:each-line $source say)) ($lines (get-state &seen))) ($end $lines)))
(= (said-in $lines) (let* (($file (written)) ($text (str:join "\n" $lines)) ($_written (fs:write $file $text))) (said (File $file))))
!(test (said-in ("a" "stop" "b")) ((Stopped here) ("a")))
!(test (said-in ("a" "b" "stop")) ((Stopped here) ("b" "a")))
!(test (said-in ("a" "twice" "b")) (NoAnswer ("a")))
!(test (said-in ("a" "none" "b")) (NoAnswer ("a")))
!(test (collapse (let* (($end (superpose ("stop" "twice" "none"))) ($lines ("a" $end "b"))
                        ($file (said-in $lines)) ($list (said (Lines $lines))))
                   (if (== $file $list) (empty) $end)))
       ())
; What a reader learns that has to know how the file ends: the text behind the last line end, all answers for a line, or
; that a line has too many bytes with its end.
(= (whole $text $longest)
   (let* (($_none (change-state! &seen ())) ($file (written)) ($_written (fs:write $file $text))
          ($end (checker:whole-lines $file $longest say)) ($lines (get-state &seen)))
     ($end $lines)))
!(test (whole "a\n\nb\n" 100) ((Rest "") ("b" "" "a")))
!(test (whole "a\n\nb" 100) ((Rest "b") ("" "a")))
!(test (whole "" 100) ((Rest "") ()))
!(test (whole "a\nstop\nb" 100) ((Other ((Stopped here))) ("a")))
!(test (whole "a\ntwice\nb" 100) ((Other (true true)) ("a")))
!(test (whole "a\nnone\nb" 100) ((Other ()) ("a")))
!(test (whole "abc\nabcd\nab" 5) ((Rest "ab") ("abcd" "abc")))
!(test (whole "abc\nabcd\nab" 4) (TooLong ("abc")))
!(test (whole "abc\nabcd" 4) ((Rest "abcd") ("abc")))
!(test (whole "abc\nabcde" 4) (TooLong ("abc")))
!(test (let* (($x (long 40000)) ($text (str:join "\n" ("a" $x "b" "c"))) (($end ($b $y $a)) (whole $text 40001))) ($end $b $a (== $x $y)))
       ((Rest "c") "b" "a" true))
!(test (let* (($x (long 40000)) ($text (str:join "\n" ("a" $x "b" "c")))) (whole $text 40000)) (TooLong ("a")))

!(fs:remove (written))

; ---- The verdict when a check has ended, and the exit status that it gives.
(= (ended $why)
   (let* (($verdict (checker:verdict (12) $why)) ($checked (checker:checked $verdict ()))
          ($status (checker:status $checked)))
     ($status $verdict)))
!(test (ended (NotAdmitted a)) (1 (Refused 12 (NotAdmitted a))))
!(test (ended (NoProof a undecided)) (2 (Undecided 12 (NoProof a undecided))))
!(test (ended (NotTaken a)) (2 (Undecided 12 (NotTaken a))))
!(test (ended (Limited budget)) (2 (Limit 12 budget)))
!(test (ended (NotRead a)) (2 (NotRead 12 a)))
; These say nothing about the file, so none of them is a refusal, whoever gives them on.
!(test (ended NoAnswer) (3 NoAnswer))
!(test (ended (NoAnswer 7)) (3 (NoAnswer 7)))
!(test (ended (NoFile "a file" "is not there")) (3 (NoFile "a file" "is not there")))
!(test (ended (NoProgram "is none")) (3 (NoProgram "is none")))
; A limit that a session meets has a name: 2 to the power of 2 ^ 70 has more digits than a number can have.
(= (powers)
   (str:join "\n" ("(binary-digits (\"Zero\") \"Even\" \"Odd\")" "(mode power (in $a $b) (out $c))"
                   "(infer power-zero --- (power $a (\"Zero\") (\"Odd\" (\"Zero\"))))"
                   "(compute (power $a $b) (power $a $b))")))
(= (evens $n $x) (if (== $n 0) $x (evens (- $n 1) ("Even" $x))))
(= (power-of-two $exponent)
   (let* (($_begun (checker:begin)) ($text (powers)) ($_open (checker:open $text ())))
     (case (checker:ask-about "a power" (power ("Even" ("Odd" ("Zero"))) $exponent)) (((Yes $_parts) yes) ($why $why)))))
!(test (let $n (evens 70 ("Odd" ("Zero"))) (power-of-two $n)) (Limited number))
!(test (let $n (evens 7 ("Odd" ("Zero"))) (power-of-two $n)) yes)

; ---- Each file has its verdict, also if the check of it has no answer or two, and the files behind it are checked.
(= (unsure $program $file) (case $file (("right" (checker:checked (Accepted 0) ())) ("twice" (superpose (1 2))))))
!(test (let* (($_begun (checker:begin)) ($files ("none" "twice" "right")))
         (map-atom $files $file (checker:check-by unsure "program" $file)))
       ((Checked NoAnswer (asked 0)) (Checked NoAnswer (asked 0)) (Checked (Accepted 0) (asked 0))))
!(test (checker:files unsure "program" ("none" "right") 0) 3)

; ---- The line that is printed for an answer. Whatever a name is, the line has only printable characters, and it
; can be read again.
(= (is-shown $name)
   (let* (($answer (names ($name "a  b") 7)) ($line (checker:line $answer)) ($again (parse $line)))
     (and (str:is-all-in print $line) (== $again $answer))))
; The code points that go wrong: characters that a terminal obeys, that end a line, that change the direction of
; the writing, or that cannot be seen. Each stands between others, a quotation mark and a backslash among them.
!(test (collapse (let* (($c (superpose (0 7 8 9 10 11 12 13 27 31 127 128 133 155 159 160 173 8203 8232 8233 8238
                                        8294 65279)))
                        ($name (str:from-codepoints (97 $c 34 92 $c 110))))
                   (if (is-shown $name) (empty) $c)))
       ())
!(test (is-shown "") true)
; A name that is no text in UTF-8.
!(test (is-shown (str:from-bytes (97 255 13 34 195 98))) true)
; Every other character stays as it is, beside one of these, too.
!(test (checker:line ("∀x. é λ 😀" (b "c\"d\\")  7)) "(\"∀x. é λ 😀\" (b \"c\\\"d\\\\\") 7)")
!(test (checker:line ("λ\ré")) "(\"λ\\ré\")")
