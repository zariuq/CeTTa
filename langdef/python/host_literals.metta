; What a Python literal's text denotes (the Python Language Reference, 2.4),
; for the AST stage's host relations (AstHost.metta), and the SyntaxWarnings
; its escape sequences give (the ast stage's pass over the reader's tree,
; stage_entries.metta).  On CeTTa's PeTTa lane:
; booleans are true and false; a character list from str:codepoints is a
; List value, measured with size-atom.

!(import! &self str)
!(import! &self float)
!(import! &self list)

; ---------------------------------------------------------------- lists
; The loops over a literal's characters are tail calls, each building its
; answer reversed onto an accumulator, then reversed: a literal of any length
; is read in constant stack.  A prefix, a suffix and the reversal of a
; character list are lib/list's (list:take, list:drop, list:reverse).

(= (pyhost:empty $xs) (== (size-atom $xs) 0))
(= (pyhost:member $x $xs)
   (if (pyhost:empty $xs) false
     (let ($h $t) (decons-atom $xs) (if (== $h $x) true (pyhost:member $x $t)))))

; ---------------------------------------------------------------- numbers

(= (pyhost:digit "0") 0) (= (pyhost:digit "1") 1) (= (pyhost:digit "2") 2) (= (pyhost:digit "3") 3)
(= (pyhost:digit "4") 4) (= (pyhost:digit "5") 5) (= (pyhost:digit "6") 6) (= (pyhost:digit "7") 7)
(= (pyhost:digit "8") 8) (= (pyhost:digit "9") 9)
(= (pyhost:digit "a") 10) (= (pyhost:digit "b") 11) (= (pyhost:digit "c") 12)
(= (pyhost:digit "d") 13) (= (pyhost:digit "e") 14) (= (pyhost:digit "f") 15)
(= (pyhost:digit "A") 10) (= (pyhost:digit "B") 11) (= (pyhost:digit "C") 12)
(= (pyhost:digit "D") 13) (= (pyhost:digit "E") 14) (= (pyhost:digit "F") 15)

; the value of DIGITS (one-character strings) in BASE, after ACC
(= (pyhost:base-value $base $digits $acc)
   (if (pyhost:empty $digits) $acc
     (let ($d $rest) (decons-atom $digits)
       (pyhost:base-value $base $rest (+ (* $acc $base) (pyhost:digit $d))))))

(= (pyhost:prefixed $t $lower $upper)
   (if (str:starts-with $t $lower) true (str:starts-with $t $upper)))

; a decimal literal's value: an integer exactly, a float (a point or an
; exponent) the nearest double, one beyond the largest double infinite
; (Python reads 1e400 as inf)
(= (pyhost:float-text $t)
   (if (str:is-all-in digit $t) false true))
(= (pyhost:decimal $t)
   (if (pyhost:float-text $t) (float:parse $t) (str:string->number $t)))

; an imaginary literal is the complex number 0 + Xj, X a float
(= (pyhost:imaginary $t)
   (let $cs (str:codepoints $t)
     (py:Complex 0.0 (float:parse (str:join "" (list:take (- (size-atom $cs) 1) $cs))))))

(= (pyhost:number $text)
   (let $t (if (< (str:find-index "_" $text) 0) $text (str:join "" (str:split "_" $text)))
     (if (pyhost:prefixed $t "0x" "0X") (pyhost:base-value 16 (list:drop 2 (str:codepoints $t)) 0)
       (if (pyhost:prefixed $t "0o" "0O") (pyhost:base-value 8 (list:drop 2 (str:codepoints $t)) 0)
         (if (pyhost:prefixed $t "0b" "0B") (pyhost:base-value 2 (list:drop 2 (str:codepoints $t)) 0)
           (if (str:ends-with $t "j") (pyhost:imaginary $t)
             (if (str:ends-with $t "J") (pyhost:imaginary $t)
               (pyhost:decimal $t))))))))

; ---------------------------------------------------------------- strings

; where a literal's quotes start: after its prefix letters (two at most)
(= (pyhost:is-quote $c) (if (== $c "'") true (== $c "\"")))
(= (pyhost:quote-offset $text)
   (if (pyhost:is-quote (str:byte-slice $text 0 1)) 0
     (if (pyhost:is-quote (str:byte-slice $text 1 2)) 1 2)))
; whether a literal's prefix letters (or an f-string's opener) hold a letter
(= (pyhost:prefix-has $prefix $lower $upper)
   (if (>= (str:find-index $lower $prefix) 0) true (>= (str:find-index $upper $prefix) 0)))
; the characters between the quotes of TEXT, whose quotes start at Q: three of
; them or one
(= (pyhost:literal-body $text $q)
   (let $len (str:byte-length $text)
     (let $qlen (if (>= (- $len $q) 6)
                    (let $open (str:byte-slice $text $q (+ $q 3))
                      (if (== $open "'''") 3 (if (== $open "\"\"\"") 3 1)))
                    1)
       (str:byte-slice $text (+ $q $qlen) (- $len $qlen)))))

; a bytes literal's characters are ASCII as written (escapes give the rest);
; any other has no value (a SyntaxError).  A raw or backslash-free literal is
; its body as written.
(= (pyhost:string $text)
   (let $q (pyhost:quote-offset $text)
     (let $prefix (str:byte-slice $text 0 $q)
       (let $body (pyhost:literal-body $text $q)
         (let $is-bytes (pyhost:prefix-has $prefix "b" "B")
           (if (and $is-bytes (not (str:is-all-in ascii $body))) (empty)
             (if (if (pyhost:prefix-has $prefix "r" "R") true (< (str:find-index "\\" $body) 0))
                 (if $is-bytes (py:Bytes $body) $body)
                 (let $chars (pyhost:unescape (if $is-bytes bytes str) (str:codepoints $body))
                   (if $is-bytes (py:Bytes (str:join "" $chars)) (str:join "" $chars))))))))))

(= (pyhost:string-kind $text)
   (if (if (str:starts-with $text "u") true (str:starts-with $text "U")) "u" (py:None)))

; adjacent literals of one kind join; a bytes literal beside a str literal
; joins to nothing (a SyntaxError)
(= (pyhost:concat $a $b)
   (case ($a $b)
     ((((py:Bytes $x) (py:Bytes $y)) (py:Bytes (str:concat $x $y)))
      (((py:Bytes $x) $y) (empty))
      (($x (py:Bytes $y)) (empty))
      (($x $y) (str:concat $x $y)))))

; ---------------------------------------------------------------- f-strings

; whether an f-string's opener is raw
(= (pyhost:fstring-raw $start)
   (if (pyhost:prefix-has $start "r" "R") (py:True) (py:False)))
; an interpolated string's kind by its opener: a template string (PEP 750) or
; a formatted one
(= (pyhost:fstring-kind $start)
   (if (pyhost:prefix-has $start "t" "T") (py:tstr) (py:fstr)))
; a field's source text without its comments (CPython rebuilds a field's
; text from its tokens): from a "#" outside a string literal to the line's
; end, the newline kept
(= (pyhost:strip-comments $t)
   (str:join "" (list:reverse (pyhost:sc-code (str:codepoints $t) ()))))
; each reads CS and gives the text kept, reversed onto ACC
(= (pyhost:sc-code $cs $acc)
   (if (== (size-atom $cs) 0) $acc
     (let ($c $rest) (decons-atom $cs)
       (if (== $c "#") (pyhost:sc-comment $rest $acc)
         (if (if (== $c "'") true (== $c "\""))
             (if (pyhost:sc-two $c $rest)
                 (pyhost:sc-string $c true (pyhost:sc-drop2 $rest) (cons-atom $c (cons-atom $c (cons-atom $c $acc))))
                 (pyhost:sc-string $c false $rest (cons-atom $c $acc)))
             (pyhost:sc-code $rest (cons-atom $c $acc)))))))
(= (pyhost:sc-comment $cs $acc)
   (if (== (size-atom $cs) 0) $acc
     (let ($c $rest) (decons-atom $cs)
       (if (== $c "\n") (pyhost:sc-code $rest (cons-atom $c $acc)) (pyhost:sc-comment $rest $acc)))))
; inside a string literal opened by the quote Q (three of them when TRIPLE):
; a backslash keeps the character after it
(= (pyhost:sc-string $q $triple $cs $acc)
   (if (== (size-atom $cs) 0) $acc
     (let ($c $rest) (decons-atom $cs)
       (if (== $c "\\")
           (if (== (size-atom $rest) 0) (cons-atom $c $acc)
             (let ($d $rest2) (decons-atom $rest) (pyhost:sc-string $q $triple $rest2 (cons-atom $d (cons-atom $c $acc)))))
           (if (== $c $q)
               (if $triple
                   (if (pyhost:sc-two $q $rest)
                       (pyhost:sc-code (pyhost:sc-drop2 $rest) (cons-atom $q (cons-atom $q (cons-atom $q $acc))))
                       (pyhost:sc-string $q $triple $rest (cons-atom $c $acc)))
                   (pyhost:sc-code $rest (cons-atom $c $acc)))
               (pyhost:sc-string $q $triple $rest (cons-atom $c $acc)))))))
(= (pyhost:sc-two $q $cs)
   (if (< (size-atom $cs) 2) false
     (let ($a $r1) (decons-atom $cs) (if (== $a $q) (let ($b $r2) (decons-atom $r1) (== $b $q)) false))))
(= (pyhost:sc-drop2 $cs) (let ($a $r1) (decons-atom $cs) (let ($b $r2) (decons-atom $r1) $r2)))
; a debug field's expression text ({x = } shows "x = "; the expression's own
; text is what comes before that last "=")
(= (pyhost:debug-text $t)
   (let $n (str:rfind-index "=" $t) (if (<= $n 0) "" (str:join "" (list:take $n (str:codepoints $t))))))

; an f-string's text piece: a doubled bracket at its end stands for one; the
; rest is a string literal's body, raw or not; an empty piece is (py:Empty)
(= (pyhost:fstring-middle $text $raw)
   (let $body (if (if (str:ends-with $text "{{") true (str:ends-with $text "}}"))
                  (str:byte-slice $text 0 (- (str:byte-length $text) 1))
                  $text)
     (let $s (if (if (== $raw (py:True)) true (< (str:find-index "\\" $body) 0))
                 $body
                 (str:join "" (pyhost:unescape str (str:codepoints $body))))
       (if (== $s "") (py:Empty) (py:Text $s)))))

; a conversion's letter (!r !s !a) as ast numbers it: its character code
(= (pyhost:conversion "r") 114)
(= (pyhost:conversion "s") 115)
(= (pyhost:conversion "a") 97)

; ---------------------------------------------------------------- the rest

; the constants the abstract syntax states, by name
(= (pyhost:const (py:zero)) 0)
(= (pyhost:const (py:one)) 1)
(= (pyhost:const (py:three)) 3)
(= (pyhost:const (py:minus-one)) -1)
(= (pyhost:const (py:repr)) 114)
(= (pyhost:const (py:star)) "*")

; a capture pattern's name: _ captures nothing
(= (pyhost:capture $t) (if (== $t "_") (py:None) $t))

(= (pyhost:is-empty $v) (if (== $v "") (py:True) (py:False)))
(= (pyhost:is-future $m) (if (== $m "__future__") (py:True) (py:False)))
(= (pyhost:add $a $b) (+ $a $b))
(= (pyhost:dotted $a $b) (str:concat (str:concat $a ".") $b))

; escape sequences (2.4.1.1): a backslash and what follows it.  MODE is str or
; bytes; \u, \U and \N{...} are escapes of str literals only.  The
; characters CS denote, each step reversed onto ACC.
(= (pyhost:unescape $mode $cs) (list:reverse (pyhost:unescape-onto $mode $cs ())))
(= (pyhost:unescape-onto $mode $cs $acc)
   (if (pyhost:empty $cs) $acc
     (let ($c $rest) (decons-atom $cs)
       (if (== $c "\\") (pyhost:escape $mode $rest $acc) (pyhost:unescape-onto $mode $rest (cons-atom $c $acc))))))

; a code point of a str: any up to U+10FFFF, a lone surrogate included (Python
; strings are code point sequences; generalized UTF-8 holds them)
(= (pyhost:char $code) (str:from-codepoints-generalized ($code)))

; a code point written with N hex digits after the escape letter; fewer
; digits than that denote nothing (a SyntaxError)
(= (pyhost:hex-escape $mode $n $rest $acc)
   (if (< (size-atom $rest) $n) (empty)
     (pyhost:unescape-onto $mode (list:drop $n $rest)
       (cons-atom (pyhost:char (pyhost:base-value 16 (list:take $n $rest) 0)) $acc))))

(= (pyhost:escape $mode $cs $acc)
   (if (pyhost:empty $cs) (cons-atom "\\" $acc)
     (let ($e $rest) (decons-atom $cs)
       (case ($mode $e)
         (((str "u") (pyhost:hex-escape $mode 4 $rest $acc))
          ((str "U") (pyhost:hex-escape $mode 8 $rest $acc))
          (($m "x") (pyhost:hex-escape $mode 2 $rest $acc))
          (($m "\n") (pyhost:unescape-onto $mode $rest $acc))
          (($m "\\") (pyhost:unescape-onto $mode $rest (cons-atom "\\" $acc)))
          (($m "'") (pyhost:unescape-onto $mode $rest (cons-atom "'" $acc)))
          (($m "\"") (pyhost:unescape-onto $mode $rest (cons-atom "\"" $acc)))
          (($m "a") (pyhost:unescape-onto $mode $rest (cons-atom (pyhost:char 7) $acc)))
          (($m "b") (pyhost:unescape-onto $mode $rest (cons-atom (pyhost:char 8) $acc)))
          (($m "f") (pyhost:unescape-onto $mode $rest (cons-atom (pyhost:char 12) $acc)))
          (($m "n") (pyhost:unescape-onto $mode $rest (cons-atom (pyhost:char 10) $acc)))
          (($m "r") (pyhost:unescape-onto $mode $rest (cons-atom (pyhost:char 13) $acc)))
          (($m "t") (pyhost:unescape-onto $mode $rest (cons-atom (pyhost:char 9) $acc)))
          (($m "v") (pyhost:unescape-onto $mode $rest (cons-atom (pyhost:char 11) $acc)))
          (($m $other)
            (if (pyhost:octal-digit $other)
                (pyhost:octal $mode $cs $acc)
                (pyhost:unescape-onto $mode $rest (cons-atom $other (cons-atom "\\" $acc))))))))))

(= (pyhost:octal-digit $c) (pyhost:member $c ("0" "1" "2" "3" "4" "5" "6" "7")))

; up to three octal digits; a bytes literal keeps the value's low eight bits
; (_PyBytes_DecodeEscape2 stores it in a byte)
(= (pyhost:octal $mode $cs $acc)
   (let $n (pyhost:octal-run $cs 0)
     (let $v (pyhost:base-value 8 (list:take $n $cs) 0)
       (pyhost:unescape-onto $mode (list:drop $n $cs)
         (cons-atom (pyhost:char (if (== $mode bytes) (% $v 256) $v)) $acc)))))
(= (pyhost:octal-run $cs $n)
   (if (== $n 3) 3
     (if (pyhost:empty $cs) $n
       (let ($c $rest) (decons-atom $cs)
         (if (pyhost:octal-digit $c) (pyhost:octal-run $rest (+ $n 1)) $n)))))

; ---------------------------------------------------------------- escape warnings
; The SyntaxWarnings CPython's parser emits for the escape sequences of a
; program's literals, read from the reader's tree (the ast stage's input) in
; the order CPython emits them: (c:syntax-warning MESSAGE LINE COL ELINE ECOL)
; each, LINE the line CPython names, the line of the token it counts from plus
; the line breaks before the escape, COL, ELINE and ECOL that token's.
; A literal warns once, for its first invalid escape (Parser/string_parser.c,
; warn_invalid_escape_sequence): a string when the parser reads it, counted
; from its own line; a text piece of an f- or t-string's format spec likewise;
; the string's other text pieces at its end (_get_resized_exprs), counted from
; the line of its closing quote.  The lexer (Parser/lexer/lexer.c) warns for a
; backslash an f- or t-string's piece leaves before a brace as it reads the
; piece, and the decoder is then silent on it.  Raw literals warn for neither.
(= (pyhost:literal-warnings $tree) (list:reverse (pyhost:lw $tree ())))
; each reads a part of the tree and gives its warnings reversed onto ACC: a
; literal, a span (which holds none), else a node's items after its head in
; order, the last a tail call (a list's rest)
(= (pyhost:lw $t $acc)
   (case $t
     (((StringPlain $text $sp) (pyhost:lw-plain $text $sp $acc))
      ((StringFormatted $start $pieces $end $sp) (pyhost:lw-formatted $start $pieces $end $sp $acc))
      ((Span $l $c $el $ec) $acc)
      ($other (pyhost:lw-items $t $acc)))))
(= (pyhost:lw-items $t $acc)
   (case $t
     ((($h $a) (pyhost:lw $a $acc))
      (($h $a $b) (pyhost:lw $b (pyhost:lw $a $acc)))
      (($h $a $b $c) (pyhost:lw $c (pyhost:lw $b (pyhost:lw $a $acc))))
      (($h $a $b $c $d) (pyhost:lw $d (pyhost:lw $c (pyhost:lw $b (pyhost:lw $a $acc)))))
      (($h $a $b $c $d $e) (pyhost:lw $e (pyhost:lw $d (pyhost:lw $c (pyhost:lw $b (pyhost:lw $a $acc))))))
      (($h $a $b $c $d $e $f)
       (pyhost:lw $f (pyhost:lw $e (pyhost:lw $d (pyhost:lw $c (pyhost:lw $b (pyhost:lw $a $acc)))))))
      ($other (if (== (get-metatype $t) Expression) (pyhost:lw-index $t 1 (size-atom $t) $acc) $acc)))))
(= (pyhost:lw-index $t $i $n $acc)
   (if (>= $i $n) $acc
     (if (== $i (- $n 1)) (pyhost:lw (index-atom $t $i) $acc)
       (pyhost:lw-index $t (+ $i 1) $n (pyhost:lw (index-atom $t $i) $acc)))))

; a string or bytes token
(= (pyhost:lw-plain $text (Span $l $c $el $ec) $acc)
   (if (< (str:find-index "\\" $text) 0) $acc
     (let $q (pyhost:quote-offset $text)
       (let $prefix (str:byte-slice $text 0 $q)
         (if (pyhost:prefix-has $prefix "r" "R") $acc
           (pyhost:warn-escape (if (pyhost:prefix-has $prefix "b" "B") bytes str)
             (pyhost:literal-body $text $q) false $l $c $el $ec $acc))))))

; an f- or t-string: as the parser reads it, each text piece's lexer warning
; and its fields' warnings; at its end the decoder's for its text pieces,
; counted from its closing quote (the FSTRING_END token, at the end of its
; span)
(= (pyhost:lw-formatted $start $pieces $end (Span $l $c $el $ec) $acc)
   (let $raw (pyhost:prefix-has $start "r" "R")
     (case (pyhost:lw-pieces $pieces $raw false $acc ())
       (((esc:read $read $texts)
         (if $raw $read
           (pyhost:lw-texts (list:reverse $texts) $el (- $ec (str:byte-length $end)) $el $ec $read)))))))
; the pieces PS of an f- or t-string, or (SPEC) of a field's format spec: a
; text piece's lexer warning, then a format spec's decoder warning at once or
; the piece kept in TEXTS for the string's end; a field's warnings.  Gives
; (esc:read ACC TEXTS).
(= (pyhost:lw-pieces $ps $raw $spec $acc $texts)
   (case $ps
     (((LCons (FStringText $t (Span $l $c $el $ec)) $rest)
       (let $lexed (if $raw $acc (pyhost:lw-brace $t (pyhost:lw-next $rest $spec) $l $c $el $ec $acc))
         (if $spec
             (pyhost:lw-pieces $rest $raw $spec
               (if $raw $lexed (pyhost:warn-escape str $t true $l $c $el $ec $lexed)) $texts)
             (pyhost:lw-pieces $rest $raw $spec $lexed (cons-atom $t $texts)))))
      ((LCons (FStringField $body $sp) $rest)
       (pyhost:lw-pieces $rest $raw $spec (pyhost:lw-field $body $raw $acc) $texts))
      ($nil (esc:read $acc $texts)))))
; the brace after a text piece: the next field's, else (a format spec's last
; piece) the one closing its field; none before the closing quote
(= (pyhost:lw-next $rest $spec)
   (case $rest
     (((LCons (FStringField $body $sp) $more) "{")
      ($other (if $spec "}" "")))))
; a field: its expression's literals, then its format spec's pieces
(= (pyhost:lw-field $body $raw $acc)
   (case $body
     (((FieldPlain $head $conversion (FieldSpec $ps $sp) $fsp)
       (case (pyhost:lw-pieces $ps $raw true (pyhost:lw $head $acc) ())
         (((esc:read $read $texts) $read))))
      ($other (pyhost:lw $body $acc)))))
; the decoder's warnings for a string's text pieces TEXTS, at its end
(= (pyhost:lw-texts $texts $l $c $el $ec $acc)
   (if (pyhost:empty $texts) $acc
     (let ($t $rest) (decons-atom $texts)
       (pyhost:lw-texts $rest $l $c $el $ec (pyhost:warn-escape str $t true $l $c $el $ec $acc)))))

; the decoder's warning for BODY read as MODE: its first invalid escape, on
; line L plus the line breaks before it; none when BRACE-SILENT and that is a
; backslash before a brace (the lexer's warning)
(= (pyhost:warn-escape $mode $body $brace-silent $l $c $el $ec $acc)
   (if (< (str:find-index "\\" $body) 0) $acc
     (case (pyhost:bad-escape $mode (str:codepoints $body) 0)
       (((esc:bad $kind $seq $nl)
         (if (if $brace-silent (pyhost:member $seq ("{" "}")) false) $acc
           (cons-atom (c:syntax-warning (pyhost:escape-message $kind $seq) (+ $l $nl) $c $el $ec) $acc)))
        ($none $acc)))))
(= (pyhost:escape-message $kind $seq)
   (str:concat (str:concat (str:concat "\"\\" $seq) (str:concat "\" is an " $kind))
     (str:concat ". Such sequences will not work in the future. Did you mean \"\\\\"
       (str:concat $seq "\"? A raw string is also an option."))))
; the first invalid escape of the characters CS read as MODE, as CPython's
; decoders find it (_PyUnicode_DecodeUnicodeEscapeInternal2,
; _PyBytes_DecodeEscape2): (esc:bad KIND SEQ NL), SEQ what follows the
; backslash in the message, NL the line breaks before it; else (esc:none).  An
; octal escape above 0o377 is invalid; \u, \U and \N are escapes of a str, and
; a backslash before a str's character outside ASCII is a backslash
; (decode_unicode_with_escapes writes it \)
(= (pyhost:bad-escape $mode $cs $nl)
   (if (pyhost:empty $cs) (esc:none)
     (let ($c $rest) (decons-atom $cs)
       (if (== $c "\\") (pyhost:bad-escape-at $mode $rest $nl)
         (pyhost:bad-escape $mode $rest (if (== $c "\n") (+ $nl 1) $nl))))))
(= (pyhost:bad-escape-at $mode $cs $nl)
   (if (pyhost:empty $cs) (esc:none)
     (let ($e $rest) (decons-atom $cs)
       (if (== $e "\n") (pyhost:bad-escape $mode $rest (+ $nl 1))
         (if (pyhost:member $e ("\\" "'" "\"" "a" "b" "f" "n" "r" "t" "v" "x")) (pyhost:bad-escape $mode $rest $nl)
           (if (pyhost:octal-digit $e) (pyhost:bad-octal $mode $cs $nl)
             (if (== $mode bytes) (esc:bad "invalid escape sequence" $e $nl)
               (if (pyhost:member $e ("u" "U" "N")) (pyhost:bad-escape $mode $rest $nl)
                 (if (str:is-all-in ascii $e) (esc:bad "invalid escape sequence" $e $nl)
                   (pyhost:bad-escape $mode $cs $nl))))))))))
(= (pyhost:bad-octal $mode $cs $nl)
   (let $n (pyhost:octal-run $cs 0)
     (let $ds (list:take $n $cs)
       (if (> (pyhost:base-value 8 $ds 0) 255)
           (esc:bad "invalid octal escape sequence" (str:join "" $ds) $nl)
           (pyhost:bad-escape $mode (list:drop $n $cs) $nl)))))

; the lexer's warning for a text piece T: a backslash it leaves before a
; brace, in T or (its last character) before NEXT, the brace after the piece
(= (pyhost:lw-brace $t $next $l $c $el $ec $acc)
   (if (< (str:find-index "\\" $t) 0) $acc
     (case (pyhost:lexer-brace (str:codepoints $t) $next 0)
       (((esc:brace $b $nl)
         (cons-atom (c:syntax-warning (pyhost:escape-message "invalid escape sequence" $b) (+ $l $nl) $c $el $ec) $acc))
        ($none $acc)))))
; as the lexer pairs a backslash with the character after it (after \N, a
; name in braces): the first brace a backslash comes before, (esc:brace B NL),
; NL the line breaks before it; else (esc:none)
(= (pyhost:lexer-brace $cs $next $nl)
   (if (pyhost:empty $cs) (esc:none)
     (let ($c $rest) (decons-atom $cs)
       (if (== $c "\\")
           (if (pyhost:empty $rest)
               (if (== $next "") (esc:none) (esc:brace $next $nl))
               (let ($d $more) (decons-atom $rest)
                 (if (pyhost:member $d ("{" "}")) (esc:brace $d $nl)
                   (if (== $d "N") (pyhost:lexer-brace (pyhost:after-name $more) $next $nl)
                     (pyhost:lexer-brace $more $next (if (== $d "\n") (+ $nl 1) $nl))))))
           (pyhost:lexer-brace $rest $next (if (== $c "\n") (+ $nl 1) $nl))))))
; after \N: the characters after its braced name, else the characters as they are
(= (pyhost:after-name $cs)
   (if (pyhost:empty $cs) $cs
     (let ($c $rest) (decons-atom $cs) (if (== $c "{") (pyhost:after-brace $rest) $cs))))
(= (pyhost:after-brace $cs)
   (if (pyhost:empty $cs) $cs
     (let ($c $rest) (decons-atom $cs) (if (== $c "}") $rest (pyhost:after-brace $rest)))))
