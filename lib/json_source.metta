; JSON texts, read by their grammar langdef/json/JsonSyntax.module.
;
;   (json:source-parser)            what reads them, a parser or a program of the calculus that is made from the
;                                   grammar (checker:source-parser)
;   (json:read PARSER TEXT LINE)    (Value V), where V is what json:parse gives for the text, or why it has no value.
;                                   This is said as checker:read says it, and (NoValue LINE) is a string with one half
;                                   of a pair \uD800\uDC00. The text begins with this line of its file
;
; json:parse of json.metta gives the same values and is made for speed. Here the grammar says what a JSON text is.
!(import! &self "checker_session.metta")

(= (json:source-parser) (checker:source-parser "json/JsonSyntax.module" "Texts" "JsonValue"))
(= (json:read $parser $text $line)
   (let $control (json:control $text)
     (if (== $control none)
         (case (checker:read $parser $text $line)
           (((Tree $tree)
             (case (collapse (json:value $tree)) (((cons $value ()) (Value $value)) ($_ (NoValue $line)))))
            ($why $why)))
         (let $byte (str:find-index $control $text) (checker:no-token $text $line $byte)))))

; A control character that no JSON text has, or none. The property 33554432 is that of all control characters, and some of
; them, from 127 on, may stand in a string.
(= (json:control $text)
   (if (str:props-any 33554432 $text) (let $codes (json:codes $text) (json:first-control $codes)) none))
(= (json:first-control $codes)
   (case $codes
     ((() none)
      ((cons $c $more)
       (if (or (<= 32 $c) (is-member $c (9 10 13))) (json:first-control $more) (str:from-codepoints ($c)))))))

(= (json:value $tree)
   (case $tree
     (((JsonString $word) (json:string-value $word))
      ((JsonNumeral $word) (json:number-value $word))
      ((JsonObject $pairs) (let $values (json:pair-values $pairs) (JsonObject $values)))
      ((JsonNoPairs) (JsonObject ()))
      ((JsonArray $items) (let $values (json:item-values $items) (JsonArray $values)))
      ((JsonNoItems) (JsonArray ()))
      ((JsonTrue) true)
      ((JsonFalse) false)
      ((JsonNull) JsonNull))))
(= (json:pair-values $pairs)
   (case $pairs
     ((() ())
      ((cons (JsonPair $word $tree) $more)
       (let* (($key (json:string-value $word)) ($value (json:value $tree)) ($values (json:pair-values $more)))
         (cons (JsonPair $key $value) $values))))))
(= (json:item-values $items)
   (case $items
     ((() ())
      ((cons $tree $more)
       (let* (($value (json:value $tree)) ($values (json:item-values $more))) (cons $value $values))))))
; A number that is too large for this cetta stays as it is written.
(= (json:number-value $word)
   (case (str:string->number $word) (((Error $_call $_why) (JsonNumeral $word)) ($number $number))))

; What a string says. It is cut at its backslashes, and each piece behind the first one begins with what the backslash
; stands before.
(= (json:string-value $word)
   (let* (($end (- (str:byte-length $word) 1)) ($inside (str:byte-slice $word 1 $end)))
     (if (< (str:find-index "\\" $inside) 0) $inside
         (let* (((cons $first $escaped) (str:split "\\" $inside)) ($pieces (json:unescaped $escaped)))
           (str:join "" (cons $first $pieces))))))
(= (json:unescaped $pieces)
   (case $pieces
     ((() ())
      ; A backslash stands before another one: the piece behind it stands as it is.
      ((cons "" (cons $plain $behind)) (let $more (json:unescaped $behind) (cons "\\" (cons $plain $more))))
      ((cons $piece $behind)
       (let* (($n (str:byte-length $piece)) ($sign (str:byte-slice $piece 0 1)))
         (if (== $sign "u")
             (let* (($unit (json:unit $piece)) ($rest (str:byte-slice $piece 5 $n)))
               (json:unescaped-unit $unit $rest $behind))
             (let* (($c (json:escaped $sign)) ($rest (str:byte-slice $piece 1 $n)) ($more (json:unescaped $behind)))
               (cons $c (cons $rest $more)))))))))
(= (json:escaped $sign)
   (case $sign
     (("n" "\n") ("t" "\t") ("r" "\r") ("f" (str:from-codepoints (12))) ("b" (str:from-codepoints (8))) ($_ $sign))))
; Four digits are a character, or the first or the second half of one that has two such units.
(= (json:unescaped-unit $unit $rest $behind)
   (if (or (< $unit 55296) (<= 57344 $unit))
       (let* (($c (str:from-codepoints ($unit))) ($more (json:unescaped $behind))) (cons $c (cons $rest $more)))
       (let* ((true (< $unit 56320)) ("" $rest) ((cons $piece $behind-both) $behind) ("u" (str:byte-slice $piece 0 1))
              ($second (json:unit $piece)) (true (and (<= 56320 $second) (< $second 57344)))
              ($code (+ 65536 (+ (* 1024 (- $unit 55296)) (- $second 56320)))) ($c (str:from-codepoints ($code)))
              ($end (str:byte-length $piece)) ($behind-it (str:byte-slice $piece 5 $end))
              ($more (json:unescaped $behind-both)))
         (cons $c (cons $behind-it $more)))))
(= (json:unit $piece) (let $codes (json:codes (str:byte-slice $piece 1 5)) (json:hexadecimal $codes 0)))
(= (json:hexadecimal $codes $n)
   (case $codes
     ((() $n)
      ((cons $c $more)
       (let* (($digit (- $c (if (< $c 58) 48 (if (< $c 71) 55 87)))) ($next (+ (* 16 $n) $digit)))
         (json:hexadecimal $more $next))))))
; The characters of a text by their numbers, as a list.
(= (json:codes $text) (union-atom () (str:codepoint-values $text)))
