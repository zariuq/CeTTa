; A word of a grammar can be a name wherever the grammar cannot go on with the
; word: ParserSoftKeywordV1 says so for one word, langdef:words-as-names for all.
!(import! &self grammars.metta)

(= (words:answer $parsed)
   (case $parsed
     (((ParserAcceptedV1 ($only) $span) (words:tree $only))
      ((ParserRejectedV1 $scalar $byte $expected) (rejected-at $scalar))
      ($other $other))))
(= (words:ask $syntax $route $input)
   (let* (($parser (langdef:compile-parser $syntax $route))
          ($parsed (langdef:parser-parse-text $parser $input))
          ($answer (words:answer $parsed))
          ($_ (langdef:close-parser $parser)))
     $answer))
; Both parsers give the same answer, which is shown once.
(= (words:check $syntax $input)
   (let* (($a (words:ask $syntax general $input)) ($b (words:ask $syntax predictive $input)))
     (println! (if (== $a $b) ($input $a) ($input general $a predictive $b)))))
; The parser that also gives the evidence of a reading
(= (words:evidence $syntax $input)
   (let* (($parser (langdef:load-syntax-gslt-parser $syntax))
          ($parsed (langdef:parse-authored-text-evidence $parser $input 2000))
          ($_ (langdef:close-authored-parser $parser)))
     (case $parsed
       (((LangDef:AuthoredParseEvidenceAccepted $name $binding $text $digest $forest ($only))
         (let $tree (words:tree $only) (println! ($input $tree))))
        ($other (println! ($input $other)))))))

(= (words:let) (words:syntax "Let . E ::= \"let\" Ident \"=\" E \"in\" E ; Var . E ::= Ident ; entrypoints E ;" "E"))
(= (words:rows)
   (words:syntax "Rows . F ::= [R] ; Size . R ::= \"rows\" M Ident ; Call . R ::= Ident \"(\" Ident \")\" ; None . M ::= ; Some . M ::= \"nonempty\" ; terminator R \";\" ; entrypoints F ;" "F"))

!(let* (($plain (words:let)) ($syntax (langdef:words-as-names $plain)))
   (words:check $syntax "let let = in in x"))
!(let* (($plain (words:let)) ($syntax (langdef:words-as-names $plain)))
   (words:check $syntax "let in = let x = y in z in in"))
!(let* (($plain (words:let)) ($syntax (langdef:words-as-names $plain)))
   (words:check $syntax "in"))
!(let* (($plain (words:let)) ($syntax (langdef:words-as-names $plain)))
   (words:evidence $syntax "let let = in in x"))
; Where the grammar can take the word, it is the word.
!(let* (($plain (words:let)) ($syntax (langdef:words-as-names $plain)))
   (words:check $syntax "let let = in in let"))
!(let* (($plain (words:let)) ($syntax (langdef:words-as-names $plain)))
   (words:check $syntax "let"))
!(let* (($plain (words:rows)) ($syntax (langdef:words-as-names $plain)))
   (words:check $syntax "rows nonempty a; nonempty(rows); rows rows; a(nonempty);"))
!(let* (($plain (words:rows)) ($syntax (langdef:words-as-names $plain)))
   (words:check $syntax "rows nonempty;"))
; Only the word that is declared so, and none by itself
!(let* (($plain (words:let)) ($syntax (words:one "in" $plain)))
   (words:check $syntax "let x = in in in"))
!(let* (($plain (words:let)) ($syntax (words:one "in" $plain)))
   (words:check $syntax "let let = in in x"))
!(let $plain (words:let) (words:check $plain "in"))
