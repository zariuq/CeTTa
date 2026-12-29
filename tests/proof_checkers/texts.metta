; A page of syntax as a program of the calculus (lib/tcalc_gslt_texts.metta), and the texts that are read in a session
; with it (lib/tcalc_texts.metta). The trees of a text are those of CeTTa's parser for the same page, and a text without a
; tree goes wrong at the same place. This is tested for the pages that say how the files of Dedukti, Megalodon, MM0 and
; Lean, which are JSON texts, are written, with a text for each page that uses every production, and with many texts that
; differ from it by one character.
; For a small page the answers are written out here.
!(import! &self "../../lib/checker_session.metta")
!(import! &self "../../lib/tcalc_gslt_texts.metta")
!(import! &self (library tcalc_texts))

; A session projects complete terminal states. The auxiliary atom is
; still present in an ordinary observation, inputs are local to the
; call and an unselected state contributes an empty row.
(= (projected $s $query)
   (case (tcalc:command $s $query)
     ((($_ $row (explored (states $_1) (work $_2) (finished true) (cycle false))) $row)
      (($_ $one $two (explored (states $_1) (work $_2) (finished true) (cycle false))) (msort ($one $two)))
      (($_ (explored (states $_1) (work $_2) (finished $done) (cycle $cyclic))) ($done $cyclic)))))
!(bind! &sample (new-state
   (tcalc:open "(step one) (native-binder lam)
      (transform send (take (msg $x)) (make (got $x) (keep $x)))
      (transform call (take (invoke-case $body)) (make (got (@apply $body argument))))" "")))
!(test (projected (get-state &sample) (observe got ((msg a) (msg a) (msg b)))) (projection (got a) (got a) (got b)))
!(test (projected (get-state &sample) (observe got ((invoke-case (x. (name x)))))) (projection (got (name argument))))
!(test (projected (get-state &sample) (observe got ((other c)))) (projection))
!(test (projected (get-state &sample) (msg d)) (outcome (got d) (keep d)))
!(test (projected (get-state &sample) (put (observe got ((msg a))))) (outcome (observe got ((msg a)))))
!(test (let $s (tcalc:open "(step one) (transform one (take (p)) (make (got 1)))
                        (transform two (take (p)) (make (other 2)))" "")
         (projected $s (observe got ((p))))) (msort ((projection) (projection (got 1)))))
!(test (let $s (tcalc:open "(step one) (budget 1) (transform one (take (p)) (make (got 1)))" "")
         (projected $s (observe got ((p))))) (false false))
!(test (let $s (tcalc:open "(step one) (transform one (take (p)) (make (p)))" "")
         (projected $s (observe got ((p))))) (true true))

; ---- What one page says of a text, by the parser and by the program. ----
; Both answer as tcalc:read-text does, with (token KIND TEXT) for a token. Several trees, and the words that could stand at
; a place, have an order here.
!(bind! &parser (new-state none))
!(bind! &session (new-state none))
(= (file $name) (checker:own-path (str:concat "tests/proof_checkers/texts/" $name)))
(= (use $module $theory $category)
   (let* (($syntax (checker:syntax $module $theory $category)) ($program (gslt:compile-texts $syntax))
          ($_1 (change-state! &parser (langdef:compile-parser $syntax auto))) ($_2 (change-state! &session (tcalc:open $program ""))))
     true))
(= (done) (let $_closed (langdef:close-parser (get-state &parser)) true))

(= (by-program $text) (ordered (tcalc:read-text (get-state &session) $text token)))
(= (ordered $answer)
   (case $answer
     (((Trees $trees) (let $all (msort $trees) (Trees $all)))
      ((NoTree $place $words) (let $all (msort $words) (NoTree $place $all)))
      ($_ $answer))))

(= (by-parser $text)
   (ordered (case (langdef:parser-parse-text (get-state &parser) $text)
     (((ParserAcceptedV1 ($tree) $_) (let $one (parsed $tree) (Tree $one)))
      ((ParserAcceptedV1 $trees $_) (let $all (map-atom $trees $tree (parsed $tree)) (Trees $all)))
      ((ParserRejectedV1 $_ $place $words)
       (let* (($visible (exclude-item (pp-span-terminal pp-trivia) $words)) ($all (map-atom $visible $word (looked-for $word)))) (NoTree $place $all)))
      ((ParserLexicalRejectedV1 $_1 $place $_2) (NoWord $place))
      ($other $other)))))
(= (parsed (LbnfAstNodeV1 $_ $name $_2 $parts)) (let* (($label (str:string->symbol $name)) ($trees (all-parsed $parts))) (cons $label $trees)))
(= (parsed (LbnfAstListV1 $_ $_2 $parts)) (all-parsed $parts))
(= (parsed (LbnfAstTokenV1 $kind $_ $_2 $_3 $_4 $raw)) (let $text (checker:characters $raw) (token $kind $text)))
(= (all-parsed LNil) ())
(= (all-parsed (LCons $part $more)) (let* (($tree (parsed $part)) ($trees (all-parsed $more))) (cons $tree $trees)))
(= (looked-for $word)
   (case $word
     (((pp-span-terminal (pp-keyword $characters)) (let $text (checker:characters $characters) (Word $text)))
      ((pp-span-terminal ($_ $kind)) (Token $kind))
      ($_ End))))

; ---- A small page. ----
(= (small $text) (let* (($one (by-program $text)) ($other (by-parser $text))) (if (== $one $other) $one (differ $one $other))))
!(test (use (file "Small.module") "Programs" "Program") true)
; What is left out stands between the words. A longer word goes before a shorter one, and `print` before a name.
!(test (small "x = 1 ; {- - -} print x1,\n printed; -- the end")
       (Tree (Program ((Assign (token "Name" "x") (Number (token "Digits" "1")))
                       (Print ((Variable (token "Name" "x1")) (Variable (token "Name" "printed"))))))))
!(test (small "") (Tree (Program ())))
; The levels of expressions, with brackets that leave no trace.
!(test (small "é = 1 + 2 * (n + 3) + n;")
       (Tree (Program ((Assign (token "Name" "é")
         (Plus (Plus (Number (token "Digits" "1"))
                     (Times (Number (token "Digits" "2")) (Plus (Variable (token "Name" "n")) (Number (token "Digits" "3")))))
               (Variable (token "Name" "n"))))))))
; It is open to which `when` the `else` belongs, so there are two trees.
!(test (small "when 1: when 2: print 3 else print 4;")
       (let* (($one (Number (token "Digits" "1"))) ($two (Number (token "Digits" "2")))
              ($three (Print ((Number (token "Digits" "3"))))) ($four (Print ((Number (token "Digits" "4")))))
              ($first (Program ((When $one (When $two $three (Not)) (Else $four)))))
              ($second (Program ((When $one (When $two $three (Else $four)) (Not))))) ($both (msort ($first $second))))
         (Trees $both)))
; Words in a wrong order, a text that ends too early, also with something behind it that is left out, one that goes on
; behind its end, and a bracket that nothing closes.
!(test (small "x 1 = ;") (NoTree 2 ((Word "="))))
!(test (map-atom ("x = 1" "x = 1 -- so ") $text (small $text)) ((NoTree 5 ((Word "*") (Word "+") (Word ";"))) (NoTree 12 ((Word "*") (Word "+") (Word ";")))))
!(test (small "x = 1;;") (NoTree 6 (End (Token "Name") (Word "print") (Word "when"))))
!(test (small "x = (1 + 2;") (NoTree 10 ((Word ")") (Word "*") (Word "+"))))
; A place where no word begins, with the number of bytes in front of it.
!(test (map-atom ("x = é?;" "?" "x = 1; {- -" "x = 1 _") $text (small $text)) ((NoWord 6) (NoWord 0) (NoWord 7) (NoWord 6)))
!(test (done) true)

; ---- The pages of the proof checkers. ----
; For each page there is a text that uses every production. A production is on a line of its own there, which begins with
; its label, or with _ if it leaves no node in a tree. The answer has the labels that are in none of these trees.
(= (unused $module $texts)
   (let* (($lines (str:split "\n" (checker:own-text (str:concat "langdef/" $module))))
          ($labels (collapse (let* (((cons $front (cons $_1 $_2)) (str:split "::=" (superpose $lines)))
                                    ((cons $name $_3) (str:split "." $front)))
                               (str:string->symbol (str:trim $name)))))
          ($used (unique-atom (collapse (let (Tree $tree) (by-program (superpose $texts)) (labels-in $tree))))))
     (exclude-item _ (collapse (let $label (superpose $labels) (if (is-member $label $used) (empty) $label))))))
(= (labels-in $tree)
   (case $tree
     ((() (empty)) ((token $_1 $_2) (empty))
      ((cons $first $trees) (if (is-expr $first) (labels-in (superpose $tree)) (superpose ($first (labels-in (superpose $trees)))))))))
; The two answers for a text, in one word if they are the same. The parser can name words for a place that stand behind
; the category there only in other surroundings. So the words of the program are among those of the parser.
(= (agreed $text)
   (let* (($one (by-program $text)) ($other (by-parser $text)) ($what (car-atom $one)))
     (if (if (== $one $other) True (== True (same-place $one $other))) $what (differ $text $one $other))))
(= (same-place $one $other)
   (case ($one $other)
     ((((NoTree $n $words) (NoTree $m $others)) (if (== $n $m) (== () (collapse (missing (superpose $words) $others))) False)) ($_ False))))
(= (missing $word $others) (if (is-member $word $others) (empty) $word))
; The text without one of its characters, and with a bracket in its place, for every STEPth character.
(= (changed $text $step)
   (let* (($n (str:codepoint-count $text)) ($k (place 0 $step $n)) ($front (str:codepoint-slice $text 0 $k))
          ($back (str:codepoint-slice $text (+ $k 1) $n)))
     (str:join (superpose ("" "(")) ($front $back))))
(= (place $k $step $n) (if (< $k $n) (superpose ($k (place (+ $k $step) $step $n))) (empty)))
(= (answers $texts $step) (msort (unique-atom (collapse (agreed (changed (superpose $texts) $step))))))
(= (whole $file) (let $text (checker:own-text $file) ($text)))
(= (lines $file) (exclude-item "" (str:split "\n" (checker:own-text $file))))

!(test (use "dedukti/DkSyntax.module" "Syntax" "DkFile") true)
!(test (unused "dedukti/DkSyntax.module" (whole "tests/proof_checkers/texts/forms.dk")) ())
!(test (answers (whole "tests/proof_checkers/texts/forms.dk") 23) (NoTree NoWord Tree))
!(test (done) true)

!(test (use "json/JsonSyntax.module" "Texts" "JsonValue") true)
!(test (unused "json/JsonSyntax.module" (whole "tests/proof_checkers/texts/forms.json")) ())
!(test (answers (whole "tests/proof_checkers/texts/forms.json") 2) (NoTree NoWord Tree))
!(test (done) true)

!(test (use "megalodon/MgSyntax.module" "Records" "MgRecord") true)
!(test (agreed "(DELTA \"eq\") ") Tree)
!(test (unused "megalodon/MgSyntax.module" (lines "tests/proof_checkers/texts/forms.sexpr")) ())
!(test (answers (lines "tests/proof_checkers/texts/forms.sexpr") 5) (NoTree NoWord Tree))
!(test (done) true)

!(test (use "mm0/MmuSyntax.module" "Library" "MmuFile") true)
!(test (unused "mm0/MmuSyntax.module" (whole "tests/proof_checkers/texts/forms.mmu")) ())
!(test (answers (whole "tests/proof_checkers/texts/forms.mmu") 23) (NoTree NoWord Tree))
!(test (done) true)

!(test (use "mm0/Mm0Syntax.module" "Spec" "Mm0File") true)
!(test (unused "mm0/Mm0Syntax.module" (whole "tests/proof_checkers/texts/forms.mm0")) ())
!(test (answers (whole "tests/proof_checkers/texts/forms.mm0") 23) (NoTree NoWord Tree))
; The words that are named are those with which the text can go on, and no others: with each of them behind it the text goes
; wrong farther on, if at all. The parser names others here, too.
(= (goes-on $text $word)
   (case (by-program (str:join " " ($text $word))) (((NoTree $n $_) (> $n (+ 1 (str:codepoint-count $text)))) ($_ True))))
!(test (let* (($text "notation f (p: wf") ((NoTree $_1 $words) (by-program $text)) ((NoTree $_2 $others) (by-parser $text))
              ($right (collapse (let (Word $word) (superpose $others) (if (goes-on $text $word) (Word $word) (empty)))))
              ($named (collapse (let (Word $word) (superpose $words) (Word $word)))) ($all (msort $right)))
         ((== $named $all) (is-member (Word "}") $others) (is-member (Word "}") $words)))
       (True True False))
!(test (done) true)

; ---- Grammar diagnostics preserve declarations outside the parser. ----
(= (diagnostic $module $theory $category)
   (let* (($syntax (checker:syntax $module $theory $category))
          ($raw (cons-atom gslt:compile-texts ($syntax)))
          ($asked (gslt:compile-texts $syntax)))
     (if (== $raw $asked)
       (case (gslt:text-plan $syntax) (((gslt:no-reading (cons $why $_2)) $why) ($_3 none))) none)))
!(test (diagnostic (file "Small.module") "Columns" "Program") ParserLayoutToplevelV1)
!(test (diagnostic (file "Small.module") "Inserts" "Program") ParserInterpolationV1)

; ---- Growth. ----
; The least power of two that is enough as a budget for the tree of the text. Four times the text needs no more than four
; times the work.
(= (budget $program $text $n)
   (let* (($limited (str:join "" ("(budget " (str:number->string $n) ")\n" $program))) ($session (tcalc:open $limited ""))
          ($answer (tcalc:read-text $session $text token)))
     (case $answer (((Tree $_1) $n) ((NoAnswer incomplete) (budget $program $text (* $n 2)))))))
(= (repeated $text $n) (if (== $n 0) "" (str:concat $text (repeated $text (- $n 1)))))
!(test (let* (($program (gslt:compile-texts (checker:syntax (file "Small.module") "Programs" "Program")))
              ($few (repeated "x = 1 + y * (2 + z); " 25)) ($many (repeated $few 4))
              ($one (budget $program $few 1024)) ($four (budget $program $many 1024)))
         (<= $four (* 4 $one)))
       true)
