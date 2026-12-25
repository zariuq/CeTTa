; What the programs share that check files of other provers.
;
; Such a program has a reader for the files of one language and a compiled definition of its logic. It
; opens a session of the calculus with this definition, puts to it what a file states, one entry after
; the other, and tells the session an entry for the later ones when its question is answered. This file
; has the session and the command around it. It knows no language. It is written for PeTTa; a reader can use
; checker:source-parser in HE and in Prime, too.
;
; A session. Each operation gives true, or what is written behind it:
;   (checker:begin)                         a check begins: nothing is asked yet
;   (checker:open DEFINITION ADDITIONS)     a new session with the text of the definition and a list of
;                                           further texts of the calculus; (NoProgram WHY).
;                                           (checker:definition PROGRAM) is the text of such a file
;   (checker:enter TABLE FIRST ENTRIES)     the table goes on with these entries
;   (checker:extend CONSTRUCTOR STATEMENTS) a new constructor and all that is said about it
;   (checker:given LABEL STATEMENT)         a statement that is taken as it stands
;   (checker:prove WHAT LABEL DERIVATION)   the last line of a derivation, if it is right
;   (checker:ask-about WHAT QUESTION)       (Yes PARTS), where PARTS are the values that were found, as
;                                           numbers of entries of the table t
;   (checker:release TABLE NUMBERS)         nothing mentions these entries of the table any more
; tcalc.metta says what tables, constructors, statements, derivations and questions are. What is not
; right ends in one of these ways, and only the first two of them say that it is wrong:
;   (NotAdmitted WHAT)     the question is refused, or the derivation is none: there is no proof
;   (NotFormed WHY)        a part of it is no term of the logic
;   (NoProof WHAT END)     the search ended without a proof, and it does not show that there is none: it
;                          takes the first answer to some of its questions, and a second search, for every
;                          answer, was too long. END is what the machine says, undecided or
;                          needs-obligations
;   (Limited NAME)         it met a limit: budget, with which a larger budget may help, or memory, depth,
;                          size or number
;   (NotTaken WHY)         the program does not know such a question
; So nothing may be concluded from an end that is not one of the first two, and also not the contrary of
; what was asked.
;
; Why something cannot be written is kept, the first reason that was found: (checker:is-wrong WHY). Then
; checker:ask-about and checker:prove do not ask and give wrong. (checker:wrong) is the reason or none, and
; (checker:begin-entry) forgets it.
;
; Reading:
;   (checker:source-parser MODULE THEORY CATEGORY)   a parser for this category of a grammar, a theory of
;                                           a module. MODULE is its place in langdef, for instance
;                                           "dedukti/DkSyntax.module", or begins with /. The parser is the
;                                           one that is stored beside the program, in NAME.parser for
;                                           NAME.tcalc. If there is none, then the grammar is compiled,
;                                           which gives the same parser and takes longer
;   (checker:store-parser FILE MODULE THEORY CATEGORY)    compiles the grammar and writes the parser into
;                                           FILE: true or (NotStored WHY)
;   (checker:stored-parser FILE MODULE THEORY CATEGORY)   the parser in FILE, or none if FILE has no parser
;                                           that was made from the grammar as it stands now
;   (checker:read PARSER TEXT LINE)         (Tree TREE), or why the text has none, which begins with this
;                                           line of its file. A node of the tree is (LABEL PART ...) with the
;                                           label that it has in the grammar, a list is (PART ...), an
;                                           integer is a number, a string is what stands between its
;                                           quotation marks, another token is its text
;   (checker:parsed ANSWER TEXT LINE)       the same for what a parser has answered, with the tree as it is.
;                                           (NoParse LINE COLUMN (expected ...)) says where in the file the
;                                           text cannot go on as it does, and what could stand there
;                                           (checker:expected). (NoToken LINE COLUMN) says that nothing in
;                                           the language is written like that. (NotRead (NoText LINE COLUMN))
;                                           says that this byte is no text in UTF-8. Lines and columns begin
;                                           with 1, and a column is a character
;   (checker:each-line SOURCE DO)           DO answers true for each line of the source, one after the
;                                           other: then this is done. Otherwise it is what DO answers first
;                                           instead of true, NoAnswer if it does not answer exactly once, or
;                                           (NoFile FILE WHY). The source is (File FILE) or (Lines LINES). A
;                                           line comes without its end
;
; What a check answers is (Checked VERDICT (asked N) ...), with the number of the questions and proofs.
; The first word of the VERDICT gives the exit status:
;   Accepted           0   all that the file states is right
;   Refused            1   something in it is wrong
;   Undecided, Limit   2   nothing is known: a search ended without a proof, or a question met a limit
;   NotRead            2   nothing is known: the file has something that is not read here
;   others             3   there is no verdict: the definition is no program, or the file cannot be read
; (checker:verdict PLACE WHY) is the verdict when a check has ended for this reason. PLACE is a list of
; parts that say where. A reason of a reader is (NotRead WHAT), or it says what is wrong. NoAnswer,
; (NoProgram WHY) and (NoFile FILE WHY) say nothing about the file and stay as they are.
!(import! &self (library lib_module))
!(import! &self tcalc)
!(import! &self system)
!(import! &self str)
!(import! &self fs)
!(bind! &checker:session (new-state none))
; The work that one question may take, and how much of it a second search for every answer, where the one for
; first answers has left the question open.
!(bind! &checker:budget (new-state 1000000000))
!(bind! &checker:second-budget (new-state 100000))
!(bind! &checker:asked (new-state 0))
!(bind! &checker:wrong (new-state none))
; The entries of the table t that answers have brought, (Entry N FORM).
!(bind! &checker:entries (new-space))
; The file beside the program that may hold the parser of the language.
!(bind! &checker:parser-file (new-state none))

; ---- The session.
(= (checker:begin)
   (let* (($_asked (change-state! &checker:asked 0)) ($_wrong (change-state! &checker:wrong none))) true))
(= (checker:definition $program)
   (let* (($file (checker:beside $program)) ($_file (change-state! &checker:parser-file $file)))
     (case (fs:read-text $program) (((Error $_call $why) (NoProgram $why)) ($definition $definition)))))
(= (checker:beside $program)
   (let* (($n (- (str:byte-length $program) 6))
          ($name (if (str:ends-with $program ".tcalc") (str:byte-slice $program 0 $n) $program)))
     (str:concat $name ".parser")))
(= (checker:open $definition $additions)
   (case $definition
     (((NoProgram $_why) $definition)
      ($_ (let* (($_entries (checker:empty &checker:entries (Entry $_n $_form))) ($most (get-state &checker:budget))
                 ($more (get-state &checker:second-budget)) ($budget (repr (budget $most (again $more))))
                 ($all (cons $definition (append $additions ($budget))))
                 ($text (str:join "\n" $all)))
            (case (tcalc:open $text "")
              (((Error $_call $why) (NoProgram $why))
               ($session (let $_open (change-state! &checker:session $session) true)))))))))
(= (checker:empty $space $pattern) (let $_removed (collapse (remove-atom $space $pattern)) true))
(= (checker:enter $table $first $entries)
   (let $s (get-state &checker:session) (checker:told terms (tcalc:terms $s $table $first $entries))))
(= (checker:extend $constructor $statements)
   (let $s (get-state &checker:session) (checker:told extended (tcalc:extend $s $constructor $statements))))
(= (checker:given $label $statement)
   (let $s (get-state &checker:session) (checker:told given (tcalc:given $s $label $statement))))
(= (checker:release $table $numbers)
   (let $s (get-state &checker:session) (checker:told released (tcalc:release $s $table $numbers))))
; WORD is the first word of the answer when it is done.
(= (checker:told $word $answer)
   (case $answer (((cons $word $_parts) true) ((Error $_call $why) (checker:stopped $why)) ($_ (NotTaken $answer)))))

; What the machine says when it does not answer.
(= (checker:stopped $why)
   (let $limit (checker:among $why (checker:limits))
     (if (== $limit none) (if (== (checker:among $why (checker:unformed)) none) (NotTaken $why) (NotFormed $why))
         (Limited $limit))))
(= (checker:limits)
   (("the budget is too small" budget) ("out of memory" memory) ("memory ran out" memory)
    ("a term nests deeper than the stack that can be had" depth)
    ("one step goes through more terms than it may" size) ("a number has more digits than one can have here" number)))
(= (checker:unformed)
   (("this constructor has no declaration" constructor) ("this constructor takes " parts)
    (", expected " sort) (" cannot have the sort " sort) ("the judgment is not formed" judgment)
    ("the judgment has a name that no binding declares" name) ("the context is not formed" context)
    ("a name here needs a context that declares it" name) ("a term here has no loose index" index)))
(= (checker:among $why $texts)
   (case $texts
     ((() none)
      ((cons ($text $name) $more) (if (< (str:find-index $text $why) 0) (checker:among $why $more) $name)))))

; ---- Questions and proofs.
(= (checker:count) (change-state! &checker:asked (+ 1 (get-state &checker:asked))))
(= (checker:ask-about $what $question)
   (if (== (get-state &checker:wrong) none)
       (let* (($_n (checker:count)) ($s (get-state &checker:session)))
         (case (tcalc:ask $s t $question)
           (((cons asked (cons answered (cons (cons terms (cons t (cons $first $entries))) $answers)))
             (let $_kept (checker:keep $entries $first)
               (case $answers ((() (Yes ())) ((cons $parts $_others) (Yes $parts))))))
            ((cons asked (cons $end $_more)) (checker:ended $what $end))
            ((Error $_call $why) (checker:stopped $why))))) wrong))
(= (checker:prove $what $label $derivation)
   (if (== (get-state &checker:wrong) none)
       (let* (($_n (checker:count)) ($s (get-state &checker:session)))
         (case (tcalc:lemma $s $label $derivation)
           (((lemma $_label checked) true) ((lemma $_label $end) (checker:ended $what $end))
            ((Error $_call $why) (checker:stopped $why))))) wrong))
(= (checker:ended $what $end)
   (case $end
     ((refused (NotAdmitted $what)) (invalid (NotAdmitted $what)) (incomplete (Limited budget))
      ($_ (NoProof $what $end)))))
(= (checker:keep $entries $n)
   (case $entries
     ((() true)
      ((cons $e $more) (let $_kept (add-atom &checker:entries (Entry $n $e)) (checker:keep $more (+ $n 1)))))))
(= (checker:entry $n) (match &checker:entries (Entry $n $e) $e))

(= (checker:begin-entry) (change-state! &checker:wrong none))
(= (checker:wrong) (get-state &checker:wrong))
(= (checker:is-wrong $why)
   (let $_first (if (== (get-state &checker:wrong) none) (change-state! &checker:wrong $why) true) wrong))

; ---- Reading.
(= (checker:source-parser $module $theory $category)
   (let $file (get-state &checker:parser-file)
     (case (if (== $file none) none (checker:stored-parser $file $module $theory $category))
       ((none (checker:compiled-parser $module $theory $category)) ($parser $parser)))))
(= (checker:store-parser $file $module $theory $category)
   (let* (($parser (checker:compiled-parser $module $theory $category)) ($stored (langdef:freeze-parser $parser $file))
          ($_closed (langdef:close-parser $parser)))
     (case $stored (((ParserArtifactV1 $_digest $_size) true) ($why (NotStored $why))))))
(= (checker:stored-parser $file $module $theory $category)
   (let* (($parser (langdef:load-parser-artifact-checked $file)) ($info (langdef:parser-info $parser)))
     (case $info
       (((cons ParserInfoV1 (cons $made $_more))
         (if (== $made (checker:grammar-name $module $theory $category)) $parser
             (let $_closed (langdef:close-parser $parser) none)))
        ($_ none)))))
(= (checker:grammar-path $module)
   (if (str:starts-with $module "/") $module (str:join "/" ((system:runtime-root) "langdef" $module))))
; The language of a parser is named by its grammar: the theory, the category, and the digest of the text that
; they are in. A stored parser keeps the name, so it says what it was made from.
(= (checker:grammar-name $module $theory $category)
   (let* (($text (fs:read-text (checker:grammar-path $module))) ($digest (str:sha256 $text)))
     (str:join " " ($theory $category $digest))))
(= (checker:compiled-parser $module $theory $category)
   (let* (($path (checker:grammar-path $module)) ($name (checker:grammar-name $module $theory $category))
          ($reader (langdef:load-baked-parser "module-core-reader")) ($read (module:read-file $reader "grammar" $path))
          ($_closed (langdef:close-parser $reader))
          ($whole (module:assemble $read $theory LNil LNil OriginViewV1 "grammar"))
          ($language (module:language $whole $name $category (SyntaxLexicalPolicyV1 bnfc-documented)))
          ($syntax (module:language-syntax $language)))
     (langdef:compile-parser $syntax auto)))
(= (checker:read $parser $text $line)
   (case (checker:parsed (langdef:parser-parse-text $parser $text) $text $line)
     (((Tree $tree) (let $plain (checker:plain $tree) (Tree $plain))) ($why $why))))
; A text that the grammar does not have is wrong. If the parser does not come to an end, or finds several trees, then
; nothing is known of the text.
(= (checker:parsed $answer $text $line)
   (case $answer
     (((ParserAcceptedV1 (cons $tree ()) $_span) (Tree $tree)) ((ParserAcceptedV1 $_trees $_span) (NotRead Ambiguous))
      ((ParserRejectedV1 $_character $byte $tokens)
       (let* ((($n $column) (checker:place $text $line $byte)) ($words (checker:expected $tokens)))
         (NoParse $n $column (cons expected $words))))
      ((ParserLexicalRejectedV1 $_character $byte $_why)
       (let ($n $column) (checker:place $text $line $byte) (NoToken $n $column)))
      ((ParserFailureV1 $why)
       (case (str:split "invalid UTF-8 at byte offset " $why)
         ((("" $byte)
           (let ($n $column) (checker:place $text $line (str:string->number $byte)) (NotRead (NoText $n $column))))
          ($_ (NotRead $answer)))))
      ($_ (NotRead $answer)))))
; A reader may have put a line end behind the text, so the place can be behind it. If the line is no text in UTF-8, then
; a column is a byte.
(= (checker:place $text $line $byte)
   (let* (($end (min $byte (str:byte-length $text))) ($lines (str:split "\n" (str:byte-slice $text 0 $end)))
          ($more (- (size-atom $lines) 1)) ($n (+ $line $more)) ($last (index-atom $lines $more))
          ($before (case (str:codepoint-count $last)
                     (((Error $_call $_why) (str:byte-length $last)) ($characters $characters))))
          ($column (+ $before 1)))
     ($n $column)))
; For a person to read: End for the end of the text, Name, Number, Formula and Text for all that are written so, then
; the signs of the language and then its words, which have letters (the property 31), both as texts. If there are more
; than four, the first four, and ... behind them.
(= (checker:expected $tokens)
   (let* (($visible (exclude-item (pp-span-terminal pp-trivia) $tokens))
          ($ranked (msort (unique-atom (map-atom $visible $token (checker:ranked $token)))))
          ($words (map-atom $ranked $r (index-atom $r 1))))
     (case $words (((cons $a (cons $b (cons $c (cons $d (cons $_e $_more))))) ($a $b $c $d ...)) ($_ $words)))))
(= (checker:ranked $token)
   (case $token
     (((pp-span-terminal (pp-keyword $characters))
       (let* (($text (checker:characters $characters)) ($rank (if (str:props-any 31 $text) 2 1))) ($rank $text)))
      ; The name of a token in the grammar says of what kind it is.
      ((pp-span-terminal ($_token $name))
       (let $kind (checker:among $name (("Number" Number) ("Integer" Number) ("Formula" Formula) ("Text" Text)
                                        ("String" Text) ("" Name)))
         (0 $kind)))
      ($_ (0 End)))))
(= (checker:plain (LbnfAstNodeV1 $_category $label $_span $parts))
   (let* (($head (str:string->symbol $label)) ($tail (checker:plain-parts $parts))) (cons $head $tail)))
(= (checker:plain (LbnfAstListV1 $_category $_span $parts)) (checker:plain-parts $parts))
(= (checker:plain (LbnfAstTokenV1 $_category $kind $value $_position $_span $raw))
   (case $kind
     ((TokenIntegerV1 (let $digits (checker:characters $raw) (str:string->number $digits)))
      (TokenStringV1 (checker:characters $value)) ($_ (checker:characters $raw)))))
(= (checker:plain-parts LNil) ())
(= (checker:plain-parts (LCons $part $more))
   (let* (($x (checker:plain $part)) ($rest (checker:plain-parts $more))) (cons $x $rest)))
(= (checker:characters $text) (let $codes (checker:codes $text) (str:from-codepoints $codes)))
(= (checker:codes (bnf-v1:text-nil)) ())
(= (checker:codes (bnf-v1:text-cons $c $more)) (let $rest (checker:codes $more) (cons $c $rest)))

; Each line is one alternative, and an alternative that is over leaves nothing behind. So a long file needs
; no memory for the way through it.
(= (checker:each-line $source $do)
   (case $source
     (((File $file)
       (case (fs:with-open-read $file (checker:lines $file $do))
         (((fs:failed $_kind $_call $_path $_number $_progress $why) (NoFile $file $why)) ($end $end))))
      ((Lines $lines)
       (case (collapse (once (let $line (superpose $lines) (checker:until-other $do $line))))
         ((() done) ((cons $end ()) $end)))))))
(= (checker:lines $file $do $open)
   (case (collapse (once (let $_more (checker:again) (checker:next-line $file $do $open)))) (((cons $end ()) $end))))
(= (checker:again) true)
(= (checker:again) (checker:again))
; No answer if there is one more line and DO answers true for it.
(= (checker:next-line $file $do $open)
   (case (fs:read-line $open 4294967296)
     (((fs:record $line $_before) (let $text (checker:without-end $line) (checker:until-other $do $text)))
      ((fs:end $_bytes) done)
      ((fs:failed $_kind $_call $_path $_number $_progress $why) (NoFile $file $why)))))
(= (checker:without-end $line)
   (if (str:ends-with $line "\n") (str:byte-slice $line 0 (- (str:byte-length $line) 1)) $line))
(= (checker:until-other $do $line)
   (case (collapse ($do $line)) (((true) (empty)) ((cons $end ()) $end) ($_ NoAnswer))))

; ---- The verdict.
; The answer of a check with this verdict. PARTS are further parts that a language has.
(= (checker:checked $verdict $parts)
   (let $n (get-state &checker:asked) (cons Checked (cons $verdict (cons (asked $n) $parts)))))
(= (checker:verdict $place $why)
   (case $why
     (((Limited $name) (checker:at Limit $place $name)) ((NotRead $what) (checker:at NotRead $place $what))
      ((NoProof $_what $_end) (checker:at Undecided $place $why)) ((NotTaken $_text) (checker:at Undecided $place $why))
      (NoAnswer $why) ((NoAnswer $_line) $why) ((NoProgram $_text) $why) ((NoFile $_file $_text) $why)
      ($_ (checker:at Refused $place $why)))))
(= (checker:at $word $place $what) (let $parts (append $place ($what)) (cons $word $parts)))
(= (checker:status $checked)
   (case $checked
     (((cons Checked (cons (cons $word $_what) $_parts))
       (case $word ((Accepted 0) (Refused 1) (Undecided 2) (Limit 2) (NotRead 2) ($_ 3))))
      ($_ 3))))

; The command. (checker:run USAGE CHECK) reads the arguments [OPTION VALUE]... PROGRAM FILE..., prints for
; each file a line (FILE CHECKED) with what (CHECK PROGRAM FILE) answers, and ends with the status of the
; worst line. An option is taken by an equation for (checker:option NAME VALUE) that answers true. A
; language can add equations for options of its own. If the output cannot be written, cetta ends with 1
; itself: this status is a refusal only if its line is there.
(= (checker:run $usage $check)
   (case (collapse (catch (checker:main $usage $check (system:args))))
     (((cons $status ()) (system:exit $status)) ($_ (system:exit 3)))))
(= (checker:main $usage $check $arguments)
   (case $arguments
     (((cons $first (cons $second $more))
       (let* (($name (checker:text $first)) ($value (checker:text $second)))
         (if (str:starts-with $name "--")
             (case (collapse (checker:option $name $value))
               (((cons true $_) (checker:main $usage $check $more)) ($_ (checker:usage $usage))))
             (checker:files $check $name (cons $second $more) 0))))
      ($_ (checker:usage $usage)))))
; An argument is a symbol.
(= (checker:text $argument) (str:concat $argument ""))
(= (checker:usage $usage) (let $_said (system:write stderr (str:concat $usage "\n")) 3))
; --budget N: a question may take as much work as N says.
(= (checker:option "--budget" $value)
   (if (and (not (== $value "")) (== (str:trim-chars "0123456789" "both" $value) ""))
       (let* (($n (str:string->number $value)) ($_budget (change-state! &checker:budget $n))) true) false))
(= (checker:files $check $program $files $worst)
   (case $files
     ((() $worst)
      ((cons $argument $more)
       (let* (($file (checker:text $argument)) ($checked (checker:check-by $check $program $file))
              ($line (checker:line ($file $checked))) ($_said (system:write stdout (str:concat $line "\n")))
              ($status (checker:status $checked)))
         (checker:files $check $program $more (if (> $status $worst) $status $worst)))))))

; A check that does not answer once gives no verdict of its file. The files behind this one are checked all the same.
(= (checker:check-by $check $program $file)
   (case (collapse ($check $program $file)) (((cons $checked ()) $checked) ($_ (checker:checked NoAnswer ())))))

; What is printed for an answer is one line, and a terminal shows it as it is, whatever the names in a file
; are. A character that is not printable is written byte by byte, as in a string of MeTTa. So parse makes the
; answer of the line again.
(= (checker:line $answer)
   (let* (($text (repr $answer)) ($words (str:split " " $text)) ($shown (map-atom $words $word (checker:shown $word))))
     (str:join " " $shown)))
(= (checker:shown $word)
   (case (checker:has-unprintable $word)
     ((false $word)
      (true (let* (($characters (str:codepoints $word))
                   ($shown (map-atom $characters $c (if (checker:has-unprintable $c) (checker:shown-bytes $c) $c))))
              (str:join "" $shown)))
      ; The word is no text in UTF-8.
      ($_ (checker:shown-bytes $word)))))
; The bits of the general categories Zs, Zl, Zp, Cc, Cf, Cs, Co and Cn. The spaces are between the words.
(= (checker:has-unprintable $text) (str:props-any 1069547520 $text))
(= (checker:shown-bytes $text)
   (let* (($bytes (str:byte-values $text))
          ($shown (map-atom $bytes $b
                    (let $one (str:from-bytes ($b)) (if (and (< 32 $b) (< $b 127)) $one (str:escape metta $one))))))
     (str:join "" $shown)))
