; Reading texts in a session of the calculus.
;
; A program of the calculus can say which trees a text has: `(gslt:compile-texts SYNTAX)` (lib/tcalc_gslt_texts.metta)
; writes one for a page of syntax. A session with such a program is told the characters of a text, and all else is
; derived. This file puts the questions for a text to the session and reads its answers:
;
;   (tcalc:read-text SESSION TEXT TOKEN)
;     (Tree TREE)            the text has this tree and no other
;     (Trees (TREE ...))     it has several
;     (NoTree BYTE WORDS)    at this byte the text cannot go on as it does. WORDS are those that could stand there
;                            instead: (Word W) for a word that the page has in quotes, (Token KIND), and End for the end
;                            of the text
;     (NoWord BYTE)          no word of the page begins at this byte
;     (NoText BYTE)          no character begins at this byte: it is no text in UTF-8
;     (NoAnswer WHY)         it is not known. WHY is the verdict of the search if it has met a limit of the program,
;                            and otherwise what the session says
;
; A BYTE is the number of bytes in front of it. The node of a production is (LABEL PART ...), with the label as a symbol,
; and a list is (PART ...). For a token stands what (TOKEN KIND TEXT) gives. So TOKEN is a function that says what a token
; means, or a symbol without equations if the tree is to have its kind and its text. The table `text` of the session is for
; the texts. When one is read, nothing of it is left there.
;
; An entry and a question are read by their places here, and not by a pattern: the program that imports this file can have
; a function with the name of a constructor or of a judgment, and a pattern with this name would then be a call.
!(import! &self tcalc)
!(import! &self str)

; The entries of the table for a text. The first one, with the number FIRST, is the place behind all its characters, and
; END says what is known there: "end", or "open" for a text that can go on. The place with N characters behind it has the
; number FIRST + N.
(= (tcalc:text-entries $text $end $first)
   ; The union is an expression. An index into it takes no longer when it has more parts.
   (let* (($list (str:codepoints $text)) ($characters (union-atom () $list)) ($n (size-atom $characters))
          ($places (tcalc:numbers $first (+ $n 1))))
     (map-atom $places $place (tcalc:text-entry $characters $n $end $first $place))))
(= (tcalc:text-entry $characters $n $end $first $place)
   (if (== $place $first)
       (cons-atom app ($end))
       (let* (($i (- $n (- $place $first))) ($character (index-atom $characters $i)) ($next (- $place 1)))
         (cons-atom app ("letter" $character $next)))))
; The N numbers from FIRST on. The second half is made from the first one, so the work grows as N does.
(= (tcalc:numbers $first $n)
   (if (< $n 2)
       (if (== $n 0) () ($first))
       (let* (($odd (% $n 2)) ($half (/ (- $n $odd) 2)) ($some (tcalc:numbers $first $half))
              ($more (map-atom $some $number (+ $number $half))) ($all (union-atom $some $more)))
         (if (== $odd 0) $all (let* (($last (- (+ $first $n) 1)) ($one ($last))) (union-atom $all $one))))))
; The number that the next entry of the table gets. A question whose answer needs no new entry tells it.
(= (tcalc:next-place $session)
   (let* (($asked (tcalc:ask $session text (whole (end)))) ($told (index-atom $asked 2))) (index-atom $told 2)))
; Nothing mentions the entries any more that begin with the number FIRST and end with those that were told now.
(= (tcalc:forget $session $first $told)
   (let* (($next (+ (index-atom $told 2) (- (size-atom $told) 3))) ($n (- $next $first)) ($numbers (tcalc:numbers $first $n))
          ($_ (tcalc:release $session text $numbers)))
     true))

(= (tcalc:read-text $session $text $token)
   (let* (($decoder (str:utf8-new strict)) ($decoded (str:utf8-feed $decoder $text True)))
     (if (== (index-atom $decoded 0) StrRefusedV1)
         (let* (($why (index-atom $decoded 2)) ($byte (index-atom $why 1))) (NoText $byte))
         (tcalc:read-characters $session $text $token))))

; Observe the words judgment by itself, before asking which trees use
; those words. Byte intervals are half-open in the original UTF-8 text.
; A token's name identifies its category, a fixed word keeps its spelling.
(= (tcalc:read-words $session $text)
   (let* (($decoder (str:utf8-new strict)) ($decoded (str:utf8-feed $decoder $text True)))
     (if (== (index-atom $decoded 0) StrRefusedV1)
         (let $why (index-atom $decoded 2) (NoText (index-atom $why 1)))
         (let* (($first (tcalc:next-place $session)) ($letters (tcalc:text-entries $text "end" $first))
                ($top (+ $first (- (size-atom $letters) 1)))
                ($_1 (tcalc:terms $session text $first $letters))
                ($asked (tcalc:ask $session text (words (of text $top))))
                ($told (tcalc:told $asked $top)) ($_2 (tcalc:forget $session $first $told)))
           (case (tcalc:verdict $asked)
             ((answered
               (if (== (size-atom $asked) 4)
                   (let* ((($list $end) (index-atom $asked 3))
                          ($offsets (tcalc:byte-places $letters (str:byte-length $text))))
                     (if (== $end $first)
                         (Words (tcalc:word-spans $list (tcalc:Entries $first $letters $told) $offsets))
                         (NoWord (index-atom $offsets (- $end $first)))))
                   (NoAnswer ambiguous)))
              ($why (NoAnswer $why))))))))

; The table is numbered from the end of the input towards the beginning.
(= (tcalc:byte-places $letters $size)
   (if (== (+ $size 1) (size-atom $letters))
       (let $indices (tcalc:numbers 0 (+ $size 1)) (map-atom $indices $i (- $size $i)))
       (let $places (foldl-atom (cdr-atom $letters) ($size) $bytes $row
                      (let $n (- (car-atom $bytes) (str:byte-length (index-atom $row 2)))
                        (cons-atom $n $bytes)))
         (reverse $places))))
(= (tcalc:word-spans $part $entries $offsets)
   (let* (((tcalc:Entries $first $_letters $_told) $entries) ($row (tcalc:entry $part $entries))
          ($kind (index-atom $row 1)))
     (if (== $kind "end") ()
         (let* (($label (tcalc:written (index-atom $row 2) $entries))
                ($begin (index-atom $offsets (- (index-atom $row 3) $first)))
                ($text (if (== $kind "word") $label
                           (str:join "" (tcalc:characters (index-atom $row 4) $entries))))
                ($end (+ $begin (str:byte-length $text)))
                ($span (if (== $kind "word") (Word $label $begin $end) (Token $label $begin $end)))
                ($rest (index-atom $row (- (size-atom $row) 1))))
           (cons-atom $span (tcalc:word-spans $rest $entries $offsets))))))
(= (tcalc:read-characters $session $text $token)
   (let* (($first (tcalc:next-place $session)) ($letters (tcalc:text-entries $text "end" $first)) ($n (- (size-atom $letters) 1))
          ($top (+ $first $n)) ($_1 (tcalc:terms $session text $first $letters))
          ($asked (tcalc:ask $session text (tree (of text $top)))) ($told (tcalc:told $asked $top))
          ($_2 (tcalc:forget $session $first $told)))
     (case (tcalc:verdict $asked)
       ((answered
         (let $trees (tcalc:trees $asked 3 (tcalc:Entries $first $letters $told) $token)
           (if (== (size-atom $trees) 1) (let $tree (index-atom $trees 0) (Tree $tree)) (Trees $trees))))
        (refused (tcalc:goes-wrong $session $text $n))
        ($why (NoAnswer $why))))))
; The verdict of an answer, or why there is none, and the entries that came with it: none if there is no answer.
(= (tcalc:verdict $asked) (if (== (index-atom $asked 0) Error) (index-atom $asked 2) (index-atom $asked 1)))
(= (tcalc:told $asked $top)
   (if (== (index-atom $asked 0) Error) (let $next (+ $top 1) (tcalc:Terms text $next)) (index-atom $asked 2)))

; ---- The trees of an answer.
; (tcalc:Entries FIRST LETTERS TOLD): the entries of the text begin with the number FIRST, and those of the answer come
; behind them. A part of an entry is the number of another one, or a character or a name that is written there.
(= (tcalc:entry $part (tcalc:Entries $first $letters $told))
   (let* (($i (- $part $first)) ($n (size-atom $letters)))
     (if (< $i $n) (index-atom $letters $i) (index-atom $told (+ 3 (- $i $n))))))
(= (tcalc:written $part $entries) (if (== (get-type $part) Number) (tcalc:entry $part $entries) $part))
(= (tcalc:trees $asked $i $entries $token)
   (if (== $i (size-atom $asked))
       ()
       (let* (($answer (index-atom $asked $i)) ($part (index-atom $answer 0)) ($tree (tcalc:tree $part $entries $token))
              ($next (+ $i 1)) ($more (tcalc:trees $asked $next $entries $token)))
         (cons-atom $tree $more))))
(= (tcalc:tree $part $entries $token)
   (let* (($node (tcalc:entry $part $entries)) ($label (index-atom $node 1)))
     (case $label
       (("token-text"
         (let* (($name (index-atom $node 2)) ($kind (tcalc:written $name $entries)) ($first (index-atom $node 3))
                ($characters (tcalc:characters $first $entries)) ($text (str:join "" $characters)))
           ($token $kind $text)))
        ("list-nil" ())
        ("list-cons"
         (let* (($one (index-atom $node 2)) ($rest (index-atom $node 3)) ($tree (tcalc:tree $one $entries $token))
                ($trees (tcalc:tree $rest $entries $token)))
           (cons-atom $tree $trees)))
        ($_ (let* (($name (str:string->symbol $label)) ($parts (tcalc:parts $node 2 $entries $token))) (cons-atom $name $parts)))))))
(= (tcalc:parts $node $i $entries $token)
   (if (== $i (size-atom $node))
       ()
       (let* (($part (index-atom $node $i)) ($tree (tcalc:tree $part $entries $token)) ($next (+ $i 1))
              ($more (tcalc:parts $node $next $entries $token)))
         (cons-atom $tree $more))))
(= (tcalc:characters $part $entries)
   (let $entry (tcalc:entry $part $entries)
     (if (== (index-atom $entry 1) "end")
         ()
         (let* (($c (index-atom $entry 2)) ($rest (index-atom $entry 3)) ($character (tcalc:written $c $entries))
                ($more (tcalc:characters $rest $entries)))
           (cons-atom $character $more)))))

; ---- Where a text goes wrong.
; If no word begins at some place P, then the program refuses (whole P), and it asks nothing about the words. Otherwise a
; question about a place among the words is asked only where the words up to this place can begin a text. So the text goes
; wrong at the farthest place of all questions that are refused. The answer is (tcalc:WordsUpTo N) or (tcalc:Behind N),
; for the place with N characters behind it. The place is the last part of each of these questions.
(= (tcalc:goes-wrong $session $text $n)
   (let* (($first (tcalc:next-place $session)) ($top (+ $first $n)) ($letters (tcalc:text-entries $text "end" $first))
          ($_1 (tcalc:terms $session text $first $letters)) ($why (tcalc:refusals $session text (tree (of text $top))))
          ($told (tcalc:told $why $top)) ($_2 (tcalc:forget $session $first $told)))
     (case (tcalc:verdict $why)
       ((refused
         (case (tcalc:farthest $why 3 (tcalc:Entries $first $letters $told) (tcalc:Behind $n))
           (((tcalc:WordsUpTo $behind) (let* (($right (tcalc:without $text $n $behind)) ($byte (str:byte-length $right))) (NoWord $byte)))
            ((tcalc:Behind $behind)
             (let* (($right (tcalc:without $text $n $behind)) ($byte (str:byte-length $right)) ($words (tcalc:words-behind $session $right)))
               (NoTree $byte $words))))))
        ($end (NoAnswer $end))))))
; A text of N characters without the last ones.
(= (tcalc:without $text $n $last) (let $end (- $n $last) (str:codepoint-slice $text 0 $end)))
(= (tcalc:farthest $refused $i $entries $place)
   (if (== $i (size-atom $refused))
       $place
       (let* (($question (index-atom $refused $i)) ($next (+ $i 1)) ($judgment (index-atom $question 0))
              ($part (index-atom $question (- (size-atom $question) 1))) ($found (tcalc:refused-at $judgment $part $entries $place)))
         (tcalc:farthest $refused $next $entries $found))))
(= (tcalc:refused-at $judgment $part $entries $place)
   (case $judgment
     ((whole (let* (((tcalc:Entries $first $_1 $_2) $entries) ($n (- $part $first))) (tcalc:WordsUpTo $n)))
      (reads (tcalc:nearer $part $entries $place)) (word-at (tcalc:nearer $part $entries $place))
      (token-at (tcalc:nearer $part $entries $place)) (follows (tcalc:nearer $part $entries $place))
      (end-at (tcalc:nearer $part $entries $place)) ($_3 $place))))
(= (tcalc:nearer $part $entries $place)
   (let* (((tcalc:Behind $least) $place) ((tcalc:Entries $first $_1 $_2) $entries) ($entry (tcalc:entry $part $entries))
          ($n (if (== (index-atom $entry 1) "end") 0 (- (index-atom $entry 3) $first))))
     (if (< $n $least) (tcalc:Behind $n) $place)))

; The words that can come behind this text: those that are looked for at its end if it can go on.
(= (tcalc:words-behind $session $text)
   (let* (($first (tcalc:next-place $session)) ($top (+ $first (str:codepoint-count $text)))
          ($letters (tcalc:text-entries $text "open" $first)) ($_1 (tcalc:terms $session text $first $letters))
          ($why (tcalc:refusals $session text (tree (of text $top)))) ($told (index-atom $why 2))
          ($_2 (tcalc:forget $session $first $told)))
     (tcalc:looked-for $why 3 (tcalc:Entries $first $letters $told) $first)))
(= (tcalc:looked-for $refused $i $entries $end)
   (if (== $i (size-atom $refused))
       ()
       (let* (($question (index-atom $refused $i)) ($next (+ $i 1)) ($more (tcalc:looked-for $refused $next $entries $end))
              ($judgment (index-atom $question 0)) ($part (index-atom $question 1)))
         (if (== (index-atom $question (- (size-atom $question) 1)) $end)
             (case $judgment
               ((word-at (let* (($w (tcalc:written $part $entries)) ($word (Word $w))) (cons-atom $word $more)))
                (token-at (let* (($k (tcalc:written $part $entries)) ($word (Token $k))) (cons-atom $word $more)))
                (end-at (cons-atom End $more)) ($_ $more)))
             $more))))
