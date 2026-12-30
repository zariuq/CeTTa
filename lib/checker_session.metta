; What the programs share that check files of other provers.
;
; Such a program has a reader for the files of one language and a compiled definition of its logic. It
; opens a session of the calculus with this definition, puts to it what a file states, one entry after
; the other, and tells the session an entry for the later ones when its question is answered. This file
; has the session, the reading of texts by a grammar, and the command around it. It knows no language. It
; is written for PeTTa; a reader can use checker:source-parser in HE and in Prime, too.
;
; A session. Each operation gives true, or what is written behind it:
;   (checker:begin)                         a check begins: nothing is asked yet
;   (checker:open DEFINITION ADDITIONS)     a session or (NoProgram WHY).
;                                           (checker:definition PROGRAM) reads a .tcalc program with
;                                           its .signature, or a self-contained .inferences.tcalc file.
;   (checker:own-text PATH)                 the text of a file that the checker itself needs. PATH begins
;                                           with /, or it is a place in the folder that has the lib and the
;                                           langdef of this cetta. (NoFile FILE WHY) if it cannot be read
;   (checker:enter TABLE FIRST ENTRIES)     the table goes on with these entries
;   (checker:extend CONSTRUCTOR STATEMENTS) a new constructor and all that is said about it
;   (checker:given LABEL STATEMENT)         a statement that is taken as it stands
;   (checker:prove WHAT LABEL DERIVATION)   the last line of a derivation, if it is right
;   (checker:ask-about WHAT QUESTION)       (Yes PARTS), where PARTS are the values that were found, as
;                                           numbers of entries of the table t
;   (checker:release TABLE NUMBERS)         nothing mentions these entries of the table any more
; tcalc.metta says what tables, constructors, statements, derivations and questions are. What is not
; right ends in one of these ways, and only the first two of them say that it is wrong:
;   (NotAdmitted WHAT)     the search ended without a proof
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
;   (checker:source-parser MODULE THEORY CATEGORY)   what reads the texts of this category of a grammar, a
;                                           theory of a module. MODULE is its place in langdef, for instance
;                                           "dedukti/DkSyntax.module", or begins with /. It is made from the
;                                           grammar alone, a parser or a program (checker:use-reader). What is
;                                           stored beside the program of the logic is taken, NAME.parser or
;                                           NAME.reader for NAME.tcalc. If there is none, then the grammar is
;                                           compiled, which gives the same and takes longer. If the module cannot
;                                           be read, it is (NoFile FILE WHY), and every text that is read by it
;                                           comes to the same
;   (checker:use-reader NAME)               what reads the texts from now on: parser, a parser of this cetta, or
;                                           transform, a session of the calculus with a program that derives the
;                                           trees of the texts (lib/tcalc_gslt_texts.metta). Both say the same
;                                           of a text. It is true, or false for another NAME. It is a directive of
;                                           its own, since it loads a library
;   (checker:syntax MODULE THEORY CATEGORY)  the grammar itself, as langdef:compile-parser and gslt:compile-texts
;                                           take it
;   (checker:store-parser FILE MODULE THEORY CATEGORY)    compiles the grammar and writes into FILE what
;                                           checker:source-parser finds there: true or (NotStored WHY)
;   (checker:stored-parser FILE MODULE THEORY CATEGORY)   what is in FILE, or none if FILE has nothing that
;                                           was made from the grammar as it stands now
;   (checker:read PARSER TEXT LINE)         (Tree TREE), or why the text has none, which begins with this
;                                           line of its file. A node of the tree is (LABEL PART ...) with the
;                                           label that it has in the grammar, a list is (PART ...), an
;                                           integer is a number, a string is what stands between its
;                                           quotation marks, another token is its text.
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
;   (checker:whole-lines FILE LONGEST DO)   the same for a reader that has to know how the file ends. It is
;                                           (Rest TEXT) when DO answers true for each line that has an end, and
;                                           TEXT is what stands behind the last one. (Other ANSWERS) has all
;                                           that DO answers for a line, if this is not true once. TooLong says
;                                           that a line with its end has more than LONGEST bytes. LONGEST is at
;                                           most 2147483647, so that two such texts can be joined
;
; What a check answers is (Checked VERDICT (asked N) ...), with the number of the questions and proofs.
; The first word of the VERDICT gives the exit status:
;   Accepted           0   all that the file states is right
;   Invalid            1   something in it is wrong
;   Undecided, Limit   2   nothing is known: a search ended without a proof, or a question met a limit
;   NotRead            2   nothing is known: the file has something that is not read here
;   others             3   there is no verdict: the definition is no program, or the file cannot be read
; (checker:verdict PLACE WHY) is the verdict when a check has ended for this reason. PLACE is a list of
; parts that say where. A reason of a reader is (NotRead WHAT), or it says what is wrong. NoAnswer,
; (NoProgram WHY) and (NoFile FILE WHY) say nothing about the file and stay as they are.
!(import! &self (library lib_module))
!(import! &self (library tcalc_texts)) ; tcalc comes with it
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
; What reads the files of the language, "parser" or "transform", and the path of the program without its ending:
; there stands what is stored for this.
!(bind! &checker:reader (new-state "parser"))
!(bind! &checker:beside (new-state none))

; ---- The session.
(= (checker:begin)
   (let* (($_asked (change-state! &checker:asked 0)) ($_wrong (change-state! &checker:wrong none))) true))
; The file name selects the protocol. A missing signature never switches
; a Transform client to the declaration reader.
(= (checker:definition $program)
   (let* (($indexed (str:ends-with $program ".inferences.tcalc"))
          ($suffix (if $indexed ".inferences.tcalc" ".tcalc"))
          ($n (- (str:byte-length $program) (str:byte-length $suffix)))
          ($_name (change-state! &checker:beside (if (str:ends-with $program ".tcalc") (str:byte-slice $program 0 $n) $program))))
     (case (fs:read-text $program)
       (((Error $_call $why) (NoProgram $why))
        ($text (if $indexed (inferences $text)
                   (case (fs:read-text (str:concat $program ".signature"))
                     (((Error $_path $problem) (NoProgram $problem))
                      ($table (typed $text $table))))))))))
(= (checker:own-path $path) (if (str:starts-with $path "/") $path (str:join "/" ((system:runtime-root) $path))))
(= (checker:own-text $path)
   (let $file (checker:own-path $path)
     (case (fs:read-text $file) (((Error $_call $why) (NoFile $file $why)) ($text $text)))))
; A Transform program handles requests. A separate table describes
; external terms and ports, including declarations made by the reader.
(= (checker:parts ()) (() ()))
(= (checker:parts (cons $part $more))
   (let ($code $data) (checker:parts $more)
     (case $part
       (((Declaration $signature $clauses) ((cons $clauses $code) (cons $signature $data)))
        ($type ($code (cons $type $data)))))))
(= (checker:configured (typed $body $table) $additions $budget)
   (let* ((($code $data) (checker:parts $additions))
          ($program (str:join "\n" (cons $body (append $code ($budget)))))
          ($signature (str:join "\n" (cons $table $data))))
     (typed $program $signature)))
(= (checker:configured (inferences $body) $additions $budget)
   (str:join "\n" (cons $body (append $additions ($budget)))))
(= (checker:open $definition $additions)
   (case $definition
     (((NoProgram $_why) $definition)
      ((typed $_code $_data) (checker:start $definition $additions))
      ((inferences $_body) (checker:start $definition $additions))
      ($other (NoProgram "expected a typed program or inference declarations")))))
(= (checker:start $definition $additions)
   (let* (($_entries (checker:empty &checker:entries (Entry $_n $_form))) ($most (get-state &checker:budget))
          ($more (get-state &checker:second-budget)) ($budget (repr (budget $most (again $more))))
          ($program (checker:configured $definition $additions $budget)))
     (case (tcalc:open $program "")
       (((Error $_call $why) (NoProgram $why))
        ($session (if (== (get-metatype $session) Grounded)
                      (let $_open (change-state! &checker:session $session) true)
                      (NoProgram (NotTaken $session))))))))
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
            ((Error $_call $why) (checker:stopped $why))
            ($other (NotTaken $other))))) wrong))
(= (checker:prove $what $label $derivation)
   (if (== (get-state &checker:wrong) none)
       (let* (($_n (checker:count)) ($s (get-state &checker:session)))
         (case (tcalc:lemma $s $label $derivation)
           (((lemma $_label checked) true) ((lemma $_label $end) (checker:ended $what $end))
            ((Error $_call $why) (checker:stopped $why))
            ($other (NotTaken $other))))) wrong))
(= (checker:ended $what $end)
   (case $end
     ((empty (NotAdmitted $what)) (invalid (NotAdmitted $what)) (refused (NotAdmitted $what))
      (incomplete (Limited budget))
      (undecided (NoProof $what undecided)) (needs-obligations (NoProof $what needs-obligations))
      ($_ (NotTaken $end)))))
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
   (case (checker:own-text (checker:grammar-path $module))
     (((NoFile $path $why) (NoFile $path $why))
      ($_text
       (let $name (get-state &checker:beside)
         (case (if (== $name none) none
                   (let $file (str:concat $name (if (checker:by-transform) ".reader" ".parser"))
                     (checker:stored-parser $file $module $theory $category)))
           ((none (checker:compiled-parser $module $theory $category)) ($parser $parser))))))))
(= (checker:use-reader $name)
   (case $name
     (("parser" (let $_reader (change-state! &checker:reader $name) true))
      ("transform" (let* (($_loaded (import! &self (library tcalc_gslt_texts))) ($_reader (change-state! &checker:reader $name))) true))
      ($_ false))))
(= (checker:by-transform) (== (get-state &checker:reader) "transform"))
(= (checker:store-parser $file $module $theory $category)
   (if (checker:by-transform)
       (case (checker:compiled-program $module $theory $category)
         (((gslt:invalid $why $what) (NotStored (gslt:invalid $why $what)))
          ((gslt:no-reading $declaration) (NotStored $declaration))
          ($program (let* (($name (checker:grammar-name $module $theory $category)) ($text (checker:named-program $name $program)))
                      (case (fs:write $file $text) (((Error $_call $why) (NotStored $why)) ($_written true)))))))
       (let $parser (checker:compiled-parser $module $theory $category)
         (case $parser
           (((SyntaxGSLTInvalidV1 $_why $_what) (NotStored $parser))
            ((SyntaxGSLTIncompleteV1 $_limit $_detail) (NotStored $parser))
            ($_ (let* (($stored (langdef:freeze-parser $parser $file)) ($_closed (langdef:close-parser $parser)))
                  (case $stored (((ParserArtifactV1 $_digest $_size) true) ($why (NotStored $why)))))))))))
(= (checker:stored-parser $file $module $theory $category)
   (if (checker:by-transform)
       (case (fs:read-text $file)
         (((Error $_call $_why) none)
          ($text (let* (($start (+ (str:find-index "\n" $text) 1)) ($end (str:byte-length $text))
                        ($program (str:byte-slice $text $start $end)) ($name (checker:grammar-name $module $theory $category)))
                   (if (== $text (checker:named-program $name $program)) (checker:reading $program) none)))))
       (let* (($parser (langdef:load-parser-artifact-checked $file)) ($info (langdef:parser-info $parser)))
         (case $info
           (((cons ParserInfoV1 (cons $made $_more))
             (if (== $made (checker:grammar-name $module $theory $category)) $parser
                 (let $_closed (langdef:close-parser $parser) none)))
            ($_ none))))))
(= (checker:grammar-path $module)
   (if (str:starts-with $module "/") $module (checker:own-path (str:concat "langdef/" $module))))
; The language of a parser is named by its grammar: the theory, the category, and the digest of the text that
; they are in. A stored parser keeps the name, so it says what it was made from. A stored program has a first line with
; the name and with the digest of all that follows, so a file that was changed or cut off is none.
(= (checker:grammar-name $module $theory $category)
   (let* (($text (fs:read-text (checker:grammar-path $module))) ($digest (str:sha256 $text)))
     (str:join " " ($theory $category $digest))))
(= (checker:compiled-parser $module $theory $category)
   (if (checker:by-transform)
       (let $program (checker:compiled-program $module $theory $category) (checker:reading $program))
       (let $syntax (checker:syntax $module $theory $category) (langdef:compile-parser $syntax auto))))
(= (checker:named-program $name $program)
   (let $digest (str:sha256 $program) (str:join "" ("; chart 1 " $name " " $digest "\n" $program))))
(= (checker:compiled-program $module $theory $category)
   (let $syntax (checker:syntax $module $theory $category) (gslt:text-plan $syntax)))
; A session that reads texts. A text is one question to it.
(= (checker:reading $program)
   (case $program
     (((gslt:invalid $why $what) $program)
      ((gslt:no-reading $declaration) (NoProgram $declaration))
      ($_ (let* (($most (get-state &checker:budget)) ($budget (repr (budget $most))) ($text (str:join "\n" ($budget $program))))
            (case (tcalc:open $text "") (((Error $_call $why) (NoProgram $why)) ($session (checker:Reading $session)))))))))
(= (checker:syntax $module $theory $category)
   (let* (($path (checker:grammar-path $module)) ($name (checker:grammar-name $module $theory $category))
          ($reader (langdef:load-baked-parser "module-core-reader")) ($read (module:read-file $reader "grammar" $path))
          ($_closed (langdef:close-parser $reader))
          ($whole (module:assemble $read $theory LNil LNil OriginViewV1 "grammar"))
          ($language (module:language $whole $name $category (SyntaxLexicalPolicyV1 bnfc-documented))))
     (module:language-syntax $language)))
(= (checker:read $parser $text $line)
   (let $answer (checker:parse $parser $text) (checker:parsed $answer $text $line)))
; What the parser answers itself. CeTTa's parser says in a text which byte is none in UTF-8, and a session says (NoText BYTE).
(= (checker:parse $parser $text)
   (case $parser
     (((checker:Reading $session) (tcalc:read-text $session $text checker:token))
      ((NoFile $_file $_why) $parser) ((NoProgram $_text) $parser) ((gslt:invalid $_why $_what) $parser)
      ($_ (case (langdef:parser-parse-text $parser $text)
            (((ParserFailureV1 $why)
              (case (str:split "invalid UTF-8 at byte offset " $why)
                ((("" $byte) (let $n (str:string->number $byte) (NoText $n))) ($_other (ParserFailureV1 $why)))))
             ($answer $answer)))))))
; A text that the grammar does not have is wrong. If the parser does not come to an end, or finds several trees, then
; nothing is known of the text.
(= (checker:parsed $answer $text $line)
   (case $answer
     (((ParserAcceptedV1 (cons $tree ()) $_span) (let $plain (checker:plain $tree) (Tree $plain)))
      ((ParserRejectedV1 $_character $byte $tokens) (checker:no-parse $text $line $byte $tokens))
      ((ParserLexicalRejectedV1 $_character $byte $_why) (checker:no-token $text $line $byte))
      ((ParserAcceptedV1 $_trees $_span) (NotRead Ambiguous))
      ((NoFile $_file $_why) $answer)
      ; and as tcalc:read-text answers
      ((Tree $_tree) $answer)
      ((NoTree $byte $words) (checker:no-parse $text $line $byte $words))
      ((NoWord $byte) (checker:no-token $text $line $byte))
      ((Trees $_trees) (NotRead Ambiguous))
      ((NoText $byte) (checker:no-text $text $line $byte))
      ((NoAnswer incomplete) (Limited budget))
      ((NoAnswer $why)
       (let $limit (checker:among (repr $why) (checker:limits)) (if (== $limit none) (NotRead $answer) (Limited $limit))))
      ((NoProgram $_text) $answer)
      ($_ (NotRead $answer)))))
(= (checker:no-parse $text $line $byte $tokens)
   (let* ((($n $column) (checker:place $text $line $byte)) ($words (checker:expected $tokens)))
     (NoParse $n $column (cons expected $words))))
(= (checker:no-token $text $line $byte) (let $at (checker:place $text $line $byte) (cons NoToken $at)))
(= (checker:no-text $text $line $byte) (let $at (checker:place $text $line $byte) (NotRead (cons NoText $at))))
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
     (((pp-span-terminal (pp-keyword $characters)) (let $text (checker:characters $characters) (checker:ranked (Word $text))))
      ((pp-span-terminal ($_token $name)) (checker:ranked (Token $name)))
      ((Word $text) (let $rank (if (str:props-any 31 $text) 2 1) ($rank $text)))
      ; The name of a token in the grammar says of what kind it is.
      ((Token $name)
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
; The same for a token that a session has found.
(= (checker:token $kind $text)
   (case $kind (("Integer" (str:string->number $text)) ("String" (checker:string-value $text)) ($_ $text))))
; What stands between the quotation marks. A backslash before n, r, t and f is a line end, a return, a tabulator and a
; form feed. Before a quotation mark or a backslash it is this character, and it stands before no other one.
(= (checker:string-value $written)
   (let* (($n (- (str:byte-length $written) 1)) ($inside (str:byte-slice $written 1 $n))
          ((cons $first $escaped) (str:split "\\" $inside)) ($more (checker:unescaped $escaped)))
     (str:join "" (cons $first $more))))
(= (checker:unescaped $pieces)
   (case $pieces
     ((() ())
      ((cons "" (cons $plain $pieces-behind)) (let $more (checker:unescaped $pieces-behind) (cons "\\" (cons $plain $more))))
      ((cons $piece $pieces-behind)
       (let* (($n (str:byte-length $piece)) ($behind (str:byte-slice $piece 1 $n))
              ($sign (case (str:byte-slice $piece 0 1) (("n" 10) ("r" 13) ("t" 9) ("f" 12) ($_ none))))
              ($value (if (== $sign none) $piece (let $c (str:from-codepoints ($sign)) (str:concat $c $behind))))
              ($more (checker:unescaped $pieces-behind)))
         (cons $value $more))))))
(= (checker:characters $text) (let $codes (checker:codes $text) (str:from-codepoints $codes)))
(= (checker:codes (bnf-v1:text-nil)) ())
(= (checker:codes (bnf-v1:text-cons $c $more)) (let $rest (checker:codes $more) (cons $c $rest)))

(= (checker:each-line $source $do)
   (case $source
     (((File $file)
       (case (checker:whole-lines $file 2147483647 $do)
         (((Rest "") done) ((Rest $line) (checker:each-line (Lines ($line)) $do))
          ((Other $answers) (checker:only $answers))
          (TooLong (NoFile $file "a line has more than 2147483647 bytes")) ($none $none))))
      ((Lines $lines)
       (case (collapse (once (let $line (superpose $lines) (checker:until-other $do $line))))
         ((() done) ((cons $end ()) $end)))))))
(= (checker:until-other $do $line)
   (case (collapse ($do $line)) (((true) (empty)) ($answers (checker:only $answers)))))
(= (checker:only $answers) (case $answers (((cons $end ()) $end) ($_ NoAnswer))))
; One answer after the other, as many as are asked for.
(= (checker:again) true)
(= (checker:again) (checker:again))
; The file is read in parts, since a call for each line would cost more than all else that is done for a short one.
; What stands behind the last line end of a part begins the next part, which has at least as many bytes: so a long line
; is not joined from many parts. No part is longer than a line may be: so only the first line of what is joined can be
; too long. Nothing is left to do for a line when the next one has its turn: so a long file needs no memory for the way
; through it.
(= (checker:whole-lines $file $longest $do)
   (case (fs:with-open-read $file (checker:next-part $longest $do ""))
     (((fs:failed $_kind $_call $_path $_number $_progress $why) (NoFile $file $why)) ($end $end))))
(= (checker:next-part $longest $do $begun $open)
   (case (fs:read-chunk $open (min $longest (max 16384 (str:byte-length $begun))))
     (((fs:chunk $text $_before)
       (let* (($all (str:concat $begun $text)) ($lines (str:split "\n" $all)) ((cons $first $more) $lines)
              ($bytes (str:byte-length $first)))
         (if (< $longest (if (== $more ()) $bytes (+ $bytes 1))) TooLong
             (checker:next-line $longest $do $lines $open))))
      ((fs:end $_bytes) (Rest $begun))
      ($failed $failed))))
(= (checker:next-line $longest $do $lines $open)
   (case $lines
     (((cons $begun ()) (checker:next-part $longest $do $begun $open))
      ((cons $line $more)
       (case (collapse ($do $line))
         (((true) (checker:next-line $longest $do $more $open)) ($answers (Other $answers))))))))

; ---- The verdict.
; The answer of a check with this verdict. PARTS are further parts that a language has.
(= (checker:checked $verdict $parts)
   (let $n (get-state &checker:asked) (cons Checked (cons $verdict (cons (asked $n) $parts)))))
(= (checker:verdict $place $why)
   (case $why
     (((Limited $name) (checker:at Limit $place $name)) ((NotRead $what) (checker:at NotRead $place $what))
      ((NoProof $_what $_end) (checker:at Undecided $place $why)) ((NotTaken $_text) (checker:at Undecided $place $why))
      (NoAnswer $why) ((NoAnswer $_line) $why) ((NoProgram $_text) $why) ((NoFile $_file $_text) $why)
      ($_ (checker:at Invalid $place $why)))))
(= (checker:at $word $place $what) (let $parts (append $place ($what)) (cons $word $parts)))
(= (checker:status $checked)
   (case $checked
     (((cons Checked (cons (cons $word $_what) $_parts))
       (case $word ((Accepted 0) (Invalid 1) (Undecided 2) (Limit 2) (NotRead 2) ($_ 3))))
      ($_ 3))))

; The command has two directives. (checker:options) takes the options from the arguments [OPTION VALUE]... PROGRAM FILE...
; and keeps the others. An option is taken by an equation for (checker:option NAME VALUE) that answers true. A language
; can add equations for options of its own, and if there is a grammar of its files, one for --reader. An option can load a
; library, which serves only the directives behind this one.
; (checker:run USAGE CHECK) prints for each file a line (FILE CHECKED) with what (CHECK PROGRAM FILE) answers, and ends
; with the status of the worst line. If the output cannot be written, cetta ends with 1 itself: this status is a negative verdict
; only if its line is there.
!(bind! &checker:arguments (new-state wrong))
(= (checker:options)
   (let $_taken (collapse (catch (let $all (map-atom (system:args) $a (checker:text $a)) (checker:take-options $all)))) true))
(= (checker:take-options $arguments)
   (case $arguments
     (((cons $name (cons $value $more))
       (if (str:starts-with $name "--")
           (case (collapse (checker:option $name $value)) (((cons true $_) (checker:take-options $more)) ($_ wrong)))
           (change-state! &checker:arguments $arguments)))
      ($_ wrong))))
(= (checker:run $usage $check)
   (case (collapse (catch (checker:main $usage $check (get-state &checker:arguments))))
     (((cons $status ()) (system:exit $status)) ($_ (system:exit 3)))))
(= (checker:main $usage $check $arguments)
   (case $arguments (((cons $program $files) (checker:files $check $program $files 0)) ($_ (checker:usage $usage)))))
; An argument is a symbol.
(= (checker:text $argument) (str:concat $argument ""))
(= (checker:usage $usage) (let $_said (system:write stderr (str:concat $usage "\n")) 3))
; Both integers must fit the Transform reader. The second pass
; can spend at most the unspent part of the first budget. Zero
; disables that pass without changing how a negative verdict is justified.
(= (checker:set-budget $cell $minimum $value)
   (if (and (not (== $value "")) (== (str:trim-chars "0123456789" "both" $value) ""))
       (let $n (str:string->number $value)
         (if (and (>= $n $minimum) (<= $n 9223372036854775807))
             (let $_set (change-state! $cell $n) true) false))
       false))
(= (checker:option "--budget" $value) (checker:set-budget &checker:budget 1 $value))
(= (checker:option "--retry-budget" $value) (checker:set-budget &checker:second-budget 0 $value))
(= (checker:files $check $program $files $worst)
   (case $files
     ((() $worst)
      ((cons $file $more)
       (let* (($checked (checker:check-by $check $program $file)) ($line (checker:line ($file $checked)))
              ($_said (system:write stdout (str:concat $line "\n"))) ($status (checker:status $checked)))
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
