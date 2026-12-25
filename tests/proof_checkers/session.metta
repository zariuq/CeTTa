; What the commands share that check files (lib/checker_session.metta): the parser that is stored beside a
; program, and what a verdict says. The argument is the folder with the compiled programs. What this test
; writes is in the folder runtime, and it removes it again.
!(import! &self "../../lib/checker_session.metta")
!(import! &self "../../lib/mg_source.metta")
!(import! &self "../../lib/dk_source.metta")
!(import! &self "../../lib/mm0_source.metta")
!(import! &self proc)

; ---- The stored parser. There are two grammars, which differ in one word: they read "say one" and "say two".
(= (place $name) (str:join "/" ((system:runtime-root) "runtime" $name)))
(= (module) (place "session_test.module"))
(= (stored) (place "session_test.parser"))
(= (write-grammar $word)
   (let $text (str:join "\n" ("Module Small {" "  Theory Words() {" "    Empty Terms {"
                              (str:join "" ("      Said . Sentence ::= \"say\" \"" $word "\" ;"))
                              "      Twice . Pair ::= Sentence Sentence ;"
                              "      Alone . Few ::= Sentence ;" "      Only . Few ::= Sentence ;" "    }" "  }" "}" ""))
     (fs:write (module) $text)))
(= (store $theory $category) (checker:store-parser (stored) (module) $theory $category))
; What is so when this is done: whether the parser that is stored fits the grammar, and the words that a
; session reads.
(= (after $done)
   (let* (($fits (case (checker:stored-parser (stored) (module) "Words" "Sentence")
                   ((none none) ($p (let $_closed (langdef:close-parser $p) fits)))))
          ($parser (checker:source-parser (module) "Words" "Sentence"))
          ($words (collapse (let* (($word (superpose ("one" "two"))) ($text (str:concat "say " $word))
                                   ((Tree $_tree) (checker:read $parser $text 1)))
                              $word)))
          ($_closed (langdef:close-parser $parser)))
     ($fits $words)))
; The program is not there, and its place says where the parser is.
!(test (case (checker:definition (place "session_test.tcalc")) (((NoProgram $_why) none))) none)
!(test (after (write-grammar "one")) (none ("one")))
!(test (after (store "Words" "Sentence")) (fits ("one")))
; The grammar changes. The parser of the old one is still there, and nothing is read by it.
!(test (after (write-grammar "two")) (none ("two")))
!(test (after (store "Words" "Sentence")) (fits ("two")))
!(test (after (write-grammar "one")) (none ("one")))
!(test (after (write-grammar "two")) (fits ("two")))
; A parser for other texts of the same grammar is none for these, and neither is one that is cut off, or that
; has another byte in it, or a file that is none. The session reads the texts in each case.
(= (shell $command)
   (let (proc:result $end $_cause $_printed $_errors $_capture) (proc:run ("/bin/sh" "-c" $command "sh" (stored)) ())
     $end))
!(test (after (store "Words" "Pair")) (none ("two")))
!(test (after (store "Words" "Sentence")) (fits ("two")))
!(test (after (shell "cp \"$1\" \"$1.whole\"; head -c 5000 \"$1.whole\" >\"$1\"")) (none ("two")))
!(test (after (shell "cp \"$1.whole\" \"$1\"")) (fits ("two")))
!(test (after (shell "printf Z | dd of=\"$1\" bs=1 seek=5000 conv=notrunc 2>/dev/null")) (none ("two")))
!(test (after (fs:write (stored) "")) (none ("two")))
!(test (after (let $text (fs:read-text (module)) (fs:write (stored) $text))) (none ("two")))
!(test (after (shell "mv \"$1.whole\" \"$1\"")) (fits ("two")))
!(test (after (fs:remove (stored))) (none ("two")))
; A text with two trees is not read, and nothing is known of it.
!(test (let* (($parser (checker:source-parser (module) "Words" "Few")) ($said (checker:read $parser "say two" 1))
              ($_closed (langdef:close-parser $parser)))
         $said)
       (NotRead Ambiguous))
; Without such a category, or without the grammar, no parser is stored.
(= (is-stored $answer) (case $answer ((true true) ((NotStored $_why) false))))
!(test (is-stored (store "Words" "Nothing")) false)
!(test (let $_removed (fs:remove (module)) (is-stored (store "Words" "Sentence"))) false)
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

; ---- Why a text is not read: the line and the column where it goes wrong, and what could stand there. The text begins
; with line 7 of its file, and a column is a character, whatever its number of bytes. How many rows of a table (TEXT WHY)
; came out as they say, and those that did not.
(= (reasons $parser $table)
   (let* (($wrong (collapse (let* ((($text $why) (superpose $table)) ($read (checker:read $parser $text 7))
                                   ($said (case $read (((Tree $_tree) read) ($_ $read)))))
                              (if (== $said $why) (empty) ($text $said)))))
          ($_closed (langdef:close-parser $parser)) ($n (- (size-atom $table) (size-atom $wrong))))
     ($n $wrong)))
(= (libraries) (
   ("(sort wff)" read)
   ("(sort wff" (NoParse 7 10 (expected ")" "free" "provable" "pure" ...)))
   ("(sort wff)\n\n(sort -- é\n  wff nat)" (NoParse 10 7 (expected ")" "free" "provable" "pure" ...)))
   ("(sort wff) -- é\n  )" (NoParse 8 3 (expected End "(")))
   ("(sort (wff))" (NoParse 7 7 (expected Name "axiom" "def" "free" ...)))
   ("(sort [wff])" (NoToken 7 7))))
!(test (let* (($parser (mm0:source-parser)) ($table (libraries))) (reasons $parser $table)) (6 ()))
(= (records) (
   ("(QED)" read)
   ("(QED) )" (NoParse 7 7 (expected End)))
   ("(AXIOM \"é\" )" (NoParse 7 12 (expected Text)))
   ("(AXIOM \"é\" \"é\" \"1\")" (NoParse 7 16 (expected Number)))))
!(test (let* (($parser (mg:source-parser)) ($table (records))) (reasons $parser $table)) (4 ()))
; A byte that is no text in UTF-8.
!(test (let* (($byte (str:from-bytes (255))) ($text (str:join "" ("(sort wff)\n(sort é" $byte ")")))
              ($parser (mm0:source-parser)) ($table (($text (NotRead (NoText 8 8))))))
         (reasons $parser $table))
       (1 ()))

; ---- The lines of a source. A line comes without its end, from a file as from a list.
!(bind! &seen (new-state ()))
(= (see $line) (let* (($all (get-state &seen)) ($_kept (change-state! &seen (cons $line $all)))) true))
(= (seen $source)
   (let* (($_none (change-state! &seen ())) ($done (checker:each-line $source see)) ($lines (get-state &seen)))
     ($done $lines)))
(= (seen-in $text) (let* (($file (module)) ($_written (fs:write $file $text))) (seen (File $file))))
!(test (seen (Lines ("a" "" "b"))) (done ("b" "" "a")))
!(test (seen-in "a\n\nb\n") (done ("b" "" "a")))
!(test (seen-in "a\n\nb") (done ("b" "" "a")))
!(test (seen-in "") (done ()))
!(test (case (let $_removed (fs:remove (module)) (seen (File (module))))
         ((((NoFile $_file $_why) ()) no-file)))
       no-file)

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
