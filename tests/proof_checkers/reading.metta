; How the commands that check files read a text by a grammar (lib/checker_session.metta): what is stored beside a program,
; the tree of a text, and why a text has none. The arguments are the folder with the compiled programs and what reads the
; texts, parser or transform. The answers are the same for both. What this test writes is in the folder runtime, and it
; removes it again.
!(import! &self "../../lib/checker_session.metta")
!(import! &self "../../lib/mg_source.metta")
!(import! &self "../../lib/dk_source.metta")
!(import! &self "../../lib/mm0_source.metta")
!(import! &self "../../lib/json_source.metta")
!(import! &self json)
!(import! &self proc)
!(test (let* ((($_folder $reader) (system:args)) ($name (checker:text $reader))) (checker:use-reader $name)) true)
!(test (checker:use-reader "a reader") false)
; A session of the calculus needs no closing: it ends with the last use of it.
(= (close $parser) (case $parser (((checker:Reading $_session) true) ($_ (langdef:close-parser $parser)))))

; ---- What is stored. There are two grammars, which differ in one word: they read "say one" and "say two".
(= (place $name) (str:join "/" ((system:runtime-root) "runtime" $name)))
(= (module) (place "reading_test.module"))
(= (stored) (place (if (checker:by-transform) "reading_test.reader" "reading_test.parser")))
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
                   ((none none) ($p (let $_ended (close $p) fits)))))
          ($parser (checker:source-parser (module) "Words" "Sentence"))
          ($words (collapse (let* (($word (superpose ("one" "two"))) ($text (str:concat "say " $word))
                                   ((Tree $_tree) (checker:read $parser $text 1)))
                              $word)))
          ($_closed (close $parser)))
     ($fits $words)))
; The program is not there, and its place says where the parser is.
!(test (case (checker:definition (place "reading_test.tcalc")) (((NoProgram $_why) none))) none)
!(test (after (let $_emptied (fs:write (stored) "") (write-grammar "one"))) (none ("one")))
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
!(test (after (shell "cp \"$1\" \"$1.whole\"; head -c 1000 \"$1.whole\" >\"$1\"")) (none ("two")))
!(test (after (shell "cp \"$1.whole\" \"$1\"")) (fits ("two")))
!(test (after (shell "printf Z | dd of=\"$1\" bs=1 seek=1000 conv=notrunc 2>/dev/null")) (none ("two")))
!(test (after (fs:write (stored) "")) (none ("two")))
!(test (after (let $text (fs:read-text (module)) (fs:write (stored) $text))) (none ("two")))
!(test (after (shell "mv \"$1.whole\" \"$1\"")) (fits ("two")))
!(test (after (fs:remove (stored))) (none ("two")))
; A text with two trees is not read, and nothing is known of it.
!(test (let* (($parser (checker:source-parser (module) "Words" "Few")) ($said (checker:read $parser "say two" 1))
              ($_closed (close $parser)))
         $said)
       (NotRead Ambiguous))
; Without such a category, or without the grammar, no parser is stored.
(= (is-stored $answer) (case $answer ((true true) ((NotStored $_why) false))))
!(test (is-stored (store "Words" "Nothing")) false)
!(test (let $_removed (fs:remove (module)) (is-stored (store "Words" "Sentence"))) false)
; What should be read by such a parser ends with the file that is missing, so nothing is said about the text.
(= (missing $answer) (case $answer (((NoFile $file $_why) (== $file (module))) ($_ $answer))))
!(test (let* (($parser (checker:source-parser (module) "Words" "Sentence")) ($said (checker:read $parser "say two" 1)))
         (missing $said))
       true)
!(test (let* (($parser (checker:source-parser (module) "Words" "Sentence")) ($text "a : Type.")
              ((dk:parse-failed $answer) (dk:text-lines $parser $text)) ($said (checker:parsed $answer $text 1)))
         (missing $said))
       true)

; ---- The tree of a text. What is stored beside this program is used now, if it reads the grammar of the program.
(= (beside $program)
   (let* ((($folder $_reader) (system:args)) ($_program (checker:definition (str:join "" ($folder "/" $program ".tcalc")))))
     true))
(= (tree $parser $text) (let* (((Tree $tree) (checker:read $parser $text 1)) ($_closed (close $parser))) $tree))
!(test (let $_beside (beside "megalodon")
         (tree (mg:source-parser) "(PRIM 007 \"a\" \"\" (SET) 12)"))
       (MgPrimitive 7 "a" "" (MgSet) 12))
; What a string means that has a backslash in it, and characters of more than one byte.
(= (opened $written)
   (let* (($_beside (beside "megalodon")) ($text (str:join "" ("(DELTA \"" $written "\")"))) ($tree (tree (mg:source-parser) $text)))
     $tree))
!(test (opened "é λ 😀") (MgOpened "é λ 😀"))
!(test (opened "a\\\"b\\\\c") (MgOpened "a\"b\\c"))
!(test (opened "\\n\\t\\r\\f") (MgOpened "\n\t\r\x0c"))
!(test (opened "\\\\n\\\\") (MgOpened "\\n\\"))

; ---- Why a text is not read: the line and the column where it goes wrong, and what could stand there. The text begins
; with line 7 of its file, and a column is a character, whatever its number of bytes. How many texts of a table
; (TEXT WHY) came out as they say, and those that did not.
(= (reasons $parser $table)
   (let* (($wrong (collapse (let* ((($text $why) (superpose $table)) ($read (checker:read $parser $text 7))
                                   ($said (case $read (((Tree $_tree) read) ($_ $read)))))
                              (if (== $said $why) (empty) ($text $said)))))
          ($_closed (close $parser)) ($n (- (size-atom $table) (size-atom $wrong))))
     ($n $wrong)))
(= (libraries) (
   ("(sort wff)" read)
   ("(sort wff" (NoParse 7 10 (expected ")" "free" "provable" "pure" ...)))
   ("(sort wff)\n\n(sort -- é\n  wff nat)" (NoParse 10 7 (expected ")" "free" "provable" "pure" ...)))
   ("(sort wff) -- é\n  )" (NoParse 8 3 (expected End "(")))
   ("(sort (wff))" (NoParse 7 7 (expected Name "axiom" "def" "free" ...)))
   ("(sort [wff])" (NoToken 7 7))))
!(test (let* (($_beside (beside "mm0")) ($parser (mm0:source-parser)) ($table (libraries))) (reasons $parser $table)) (6 ()))
(= (records) (
   ("(QED)" read)
   ("(QED) )" (NoParse 7 7 (expected End)))
   ("(AXIOM \"é\" )" (NoParse 7 12 (expected Text)))
   ("(AXIOM \"é\" \"é\" \"1\")" (NoParse 7 16 (expected Number)))))
!(test (let* (($_beside (beside "megalodon")) ($parser (mg:source-parser)) ($table (records))) (reasons $parser $table)) (4 ()))
; A byte that is no text in UTF-8.
!(test (let* (($byte (str:from-bytes (255))) ($text (str:join "" ("(sort wff)\n(sort é" $byte ")")))
              ($_beside (beside "mm0")) ($parser (mm0:source-parser)) ($table (($text (NotRead (NoText 8 8))))))
         (reasons $parser $table))
       (1 ()))

; ---- A text of Dedukti is read in parts that end with an entry. What is said of it is what is said of the whole text, also
; where it goes wrong. How many texts are so, and the others.
(= (in-parts $parser $texts)
   (let* (($wrong (collapse (let* (($text (superpose $texts)) ($parts (dk:text-lines $parser $text))
                                   ($whole (dk:parsed (checker:parse $parser (str:concat $text "\n")))))
                              (if (== $parts $whole) (empty) ($text $parts $whole)))))
          ($_closed (close $parser)) ($n (- (size-atom $texts) (size-atom $wrong))))
     ($n $wrong)))
(= (theories) (
   "" "(; a. b ;)" "A : Type." "A : Type. a : A." "A : Type.\na : A.\r\nb : A.\tc : A.   d : A."
   "A : Type.(; a. ;)a : A.(; b. ;) b : A." "A : Type . a : m.b . c : m . b."
   "#PRINT \"a. b\". a : A." "{|a. b|} : A. b : {|a. b|}. c : m.{|a. b|}. d : {|m. n|}.c."
   "[x] f x --> x. [x] g x --> x [y, z] g y --> f y. [] g a --> a. a : A."
   ; and these go wrong, at the end of a part, at its beginning, in it, and at the end of the text
   "a : . b : A." "a : A. . b : A." "(; é ;) a : A.\n(; λ ;) b A. c : A." "a : A. b : é. c : A." "[x. y] f x --> x. a : A."
   "a : A. [x,] f x --> x. b : A."
   "a : A. b : A" "a : A. b : A.c : A." "a : A. (; é ;)"))
!(test (let* (($_beside (beside "dedukti")) ($parser (dk:source-parser)) ($texts (theories))) (in-parts $parser $texts)) (19 ()))
!(test (let* (($byte (str:from-bytes (255))) ($text (str:join "" ("a : A.\n(; é " $byte " ;) b : A.")))
              ($_beside (beside "dedukti")) ($parser (dk:source-parser)) ((dk:parse-failed $answer) (dk:text-lines $parser $text))
              ($said (checker:parsed $answer $text 1)) ($_closed (close $parser)))
         $said)
       (NotRead (NoText 2 6)))

; ---- JSON texts, whose tree is made a value. It is the one that json:parse gives. How many texts are so, and the others.
(= (json-parser) (let $_beside (beside "lean") (json:source-parser)))
(= (same-values $parser $texts)
   (let* (($wrong (collapse (let* (($text (superpose $texts)) ($read (json:read $parser $text 1)) ($value (json:parse $text)))
                              (if (== $read (Value $value)) (empty) ($text $read)))))
          ($_closed (close $parser)) ($n (- (size-atom $texts) (size-atom $wrong))))
     ($n $wrong)))
(= (json-texts) (
   "{}" "[]" " null " "true" "false" "0" "-0" "120" "-2.5e-3" "1E+2" "1.0" "123456789012345678901234567890"
   "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"Nat\"}}" "{\"a\" : 1, \"a\" : 2,\n\t\"\" : [[], {}]}" "[true,false,null,[1,[2]]]"
   "\"\"" "\"é→𝄞\"" "\"a\\u0041\\n\\\\b\\\"\\/\\b\\f\\r\\t\"" "\"\\\\\"" "\"\\\\\\\\n\"" "\"\\\\u0041\"" "\"\\uD834\\uDD1e!\"" "\"\\u0000\"" "\"\x7f\""))
!(test (let* (($parser (json-parser)) ($texts (json-texts))) (same-values $parser $texts)) (24 ()))
; A number that is too large here stays as it is written.
!(test (let* (($parser (json-parser)) ($read (json:read $parser "[1E400]" 1)) ($_closed (close $parser))) $read)
       (Value (JsonArray ((JsonNumeral "1E400")))))
; Texts that are none, for each of which json:parse finds no value either. The last ones have a control character in a
; string and between two words, and half of a pair of units.
(= (no-json) (
   ("" (NoParse 7 1 (expected Number Text "[" "{" ...))) ("7 8" (NoParse 7 3 (expected End))) ("01" (NoParse 7 2 (expected End)))
   ("+1" (NoToken 7 1)) ("1." (NoToken 7 2)) (".5" (NoToken 7 1)) ("NaN" (NoToken 7 1)) ("'a'" (NoToken 7 1)) ("tru" (NoToken 7 1))
   ("[1,]" (NoParse 7 4 (expected Number Text "[" "{" ...))) ("[1 2]" (NoParse 7 4 (expected "," "]")))
   ("{\"a\":1,}" (NoParse 7 8 (expected Text))) ("{\"a\" 1}" (NoParse 7 6 (expected ":")))
   ("[1,\n 2" (NoParse 8 3 (expected "," "]"))) ("[]]" (NoParse 7 3 (expected End)))
   ("\"a" (NoToken 7 1)) ("\"a\tb\"" (NoToken 7 1)) ("\"\\x\"" (NoToken 7 1)) ("\"\\u12G4\"" (NoToken 7 1))
   ("[\"a\x01b\"]" (NoToken 7 4)) ("[\x0b]" (NoToken 7 2))
   ("\"\\uD834\"" (NoValue 7)) ("\"\\uDD1E\"" (NoValue 7)) ("\"\\uD834x\\uDD1E\"" (NoValue 7)) ("\"\\uD834\\n\"" (NoValue 7))))
!(test (let* (($parser (json-parser))
              ($wrong (collapse (let* ((($text $why) (superpose (no-json))) ($read (json:read $parser $text 7)))
                                  (if (== $read $why) (empty) ($text $read)))))
              ($_closed (close $parser)))
         $wrong)
       ())
!(test (collapse (let* ((($text $_why) (superpose (no-json)))) (case (json:parse $text) (((JsonFailureV1 $_1 $_2 $_3 $_4) (empty)) ($_ $text))))) ())
