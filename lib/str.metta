; Strings are bytes plus a length; a string may hold NUL.  Byte operations
; are named as such and take any bytes.  Codepoint operations (counting,
; indexing, the code points, classes, cases, trims, splits) read generalized
; UTF-8: UTF-8 in which a lone surrogate, U+D800 to U+DFFF in UTF-8's bit
; pattern, is one code point, so the text of a language whose strings are code
; point sequences (Python's str) reads as it is; on text without a surrogate it
; is UTF-8 exactly.  They refuse malformed input, naming the byte offset of the
; first invalid sequence.  Strict UTF-8 stays where text meets what reads it
; as Unicode: a symbol's name, a code point list's one-character strings, the
; stream decoders.  Nothing indexes characters in O(1).  A text argument is a
; string or a symbol's spelling.  Conversions read their whole input and
; refuse anything else.  Prepared equation runners call these operations
; under the same names.

(= (str:byte-length $text)
   (function
     (chain (eval (__cetta_lib_str byte-length $text)) $result (return $result))))

; The bytes from start up to end; an offset outside the text is refused.
(= (str:byte-slice $text $start $end)
   (function
     (chain (eval (__cetta_lib_str byte-slice $text $start $end)) $result (return $result))))

(= (str:concat $lhs $rhs)
   (function
     (chain (eval (__cetta_lib_str concat $lhs $rhs)) $result (return $result))))

(= (str:join $separator $parts)
   (function
     (chain (eval (__cetta_lib_str join $separator $parts)) $result (return $result))))

(= (str:split $separator $text)
   (function
     (chain (eval (__cetta_lib_str split $separator $text)) $result (return $result))))

(= (str:split-whitespace $text)
   (function
     (chain (eval (__cetta_lib_str split-whitespace $text)) $result (return $result))))

(= (str:find $text $needle)
   (function
     (chain (eval (__cetta_lib_str find $text $needle)) $result (return $result))))

(= (str:starts-with $text $prefix)
   (function
     (chain (eval (__cetta_lib_str starts-with $text $prefix)) $result (return $result))))

(= (str:ends-with $text $suffix)
   (function
     (chain (eval (__cetta_lib_str ends-with $text $suffix)) $result (return $result))))

(= (str:trim $text)
   (function
     (chain (eval (__cetta_lib_str trim $text)) $result (return $result))))

; Python's '%.*f' % (digits, value): the correctly rounded fixed-point text in
; the C locale. An integer converts as float() converts it; NaN is "nan"
; whatever its sign, and the infinities "inf" and "-inf".
(= (str:format-fixed $value $digits)
   (function
     (chain (eval (__cetta_lib_str format-fixed $value $digits)) $result (return $result))))

; The SHA-256 digest of the text's bytes, as 64 lowercase hex digits.
(= (str:sha256 $text)
   (function
     (chain (eval (__cetta_lib_str sha256 $text)) $result (return $result))))

; Hash initial bytes, then each text record framed by its U64 big-endian byte
; length. Returns (Sha256ChainV1 initial-digest ((bytes digest prefix-digest) ...)).
; Every occurrence contributes, including equal and empty records. Input is
; read once; prefix snapshots neither finalize nor mutate earlier snapshots.
(= (str:sha256-chain $initial $records)
   (function
     (chain (eval (__cetta_lib_str sha256-chain $initial $records)) $result (return $result))))

; Unicode strip, using Python's whitespace set by default. The second form
; strips only members of the supplied character set, including embedded NUL.
(= (str:strip-python $text)
   (function
     (chain (eval (__cetta_lib_str strip-python $text PythonWhitespace)) $result (return $result))))
(= (str:strip-python $text $characters)
   (function
     (chain (eval (__cetta_lib_str strip-python $text $characters)) $result (return $result))))

; -1, 0 or 1 by byte order, a proper prefix first.
(= (str:compare $lhs $rhs)
   (function
     (chain (eval (__cetta_lib_str compare $lhs $rhs)) $result (return $result))))

(= (str:codepoint-count $text)
   (function
     (chain (eval (__cetta_lib_str codepoint-count $text)) $result (return $result))))

; The first malformed UTF-8 sequence of a text: (StrUtf8ErrorV1 start end byte
; reason), with reason invalid-start-byte, invalid-continuation-byte or
; unexpected-end-of-data; StrUtf8WellFormedV1 when there is none.
(= (str:utf8-error $text)
   (function
     (chain (eval (__cetta_lib_str utf8-error $text)) $result (return $result))))

; The Unicode 15.0.0 General_Category of a code point, given as an integer or as
; a text of one scalar, as Python 3.12's unicodedata.category spells it: "Lu",
; "Nd", "Zs", "Cn". str:unicode-version names the Unicode version of the table.
(= (str:unicode-category $code)
   (function
     (chain (eval (__cetta_lib_str unicode-category $code)) $result (return $result))))

(= (str:unicode-version)
   (function
     (chain (eval (__cetta_lib_str unicode-version)) $result (return $result))))

; A Python text whose bytes are UTF-8 extended as the surrogatepass error
; handler extends it, so lone surrogates survive: str:python-codepoints gives
; its code points as integers, a lone surrogate counting once as len() counts
; it, and str:from-python-codepoints writes such a list back.
; json:parse-python writes strings that way.
(= (str:python-codepoints $text)
   (function
     (chain (eval (__cetta_lib_str python-codepoints $text)) $result (return $result))))

(= (str:from-python-codepoints $codepoints)
   (function
     (chain (eval (__cetta_lib_str from-python-codepoints $codepoints)) $result (return $result))))

; CPython 3.12's str.lower over Unicode 15.0.0, not casefold: every code point
; through its full lowercase mapping, one to several included (U+0130 becomes
; i and U+0307), and U+03A3 to final sigma U+03C2 in the Final_Sigma context,
; else U+03C3. The text is read as str:python-codepoints reads it, so lone
; surrogates are kept; other malformed bytes are refused.
(= (str:python-lower $text)
   (function
     (chain (eval (__cetta_lib_str python-lower $text)) $result (return $result))))

; Code-point word wrap with tab expansion (default tabstop 8, CR/LF resetting
; the column), ASCII control whitespace normalized to space, splitting on ASCII
; whitespace runs, Unicode whitespace edge-chunk dropping, breaking long words
; across code-point widths without hyphen breaks, and no invented width cap.
; Reads Python surrogatepass UTF-8 (preserving lone surrogates and NUL) and
; refuses other malformed bytes or non-positive widths.
(= (str:wrap-codepoints $text $width)
   (function
     (chain (eval (__cetta_lib_str wrap-codepoints $text $width 8)) $result (return $result))))
(= (str:wrap-codepoints $text $width $tabsize)
   (function
     (chain (eval (__cetta_lib_str wrap-codepoints $text $width $tabsize)) $result (return $result))))
; CPython 3.12's str.casefold over Unicode 15.0.0: full case folding (C and F
; mappings), context-independent, expanding one code point to up to three
; (e.g. ß -> ss, ﬁ -> fi, Σ -> σ, ς -> σ, İ -> i + U+0307, K -> k).
; The text is read as str:python-codepoints reads it, so lone surrogates are
; kept; other malformed bytes are refused.
(= (str:python-casefold $text)
   (function
     (chain (eval (__cetta_lib_str python-casefold $text)) $result (return $result))))

; CPython 3.12's str.upper: full Unicode 15.0.0 uppercase, one to three code
; points for each (ß -> SS). The text is read as str:python-casefold reads it.
(= (str:python-upper $text)
   (function
     (chain (eval (__cetta_lib_str python-upper $text)) $result (return $result))))

; CPython 3.12's repr of a text: quoted, with characters that str.isprintable
; refuses escaped. The text is read as str:python-codepoints reads it.
(= (str:python-repr $text)
   (function
     (chain (eval (__cetta_lib_str python-repr $text)) $result (return $result))))

; Percent-encoding (RFC 3986): a text's UTF-8 bytes but the unreserved characters
; and those of SAFE as %XX; and back, with U+FFFD for what is not UTF-8.  See
; (library uri).
(= (str:percent-encode $text $safe)
   (function
     (chain (eval (__cetta_lib_str percent-encode $text $safe)) $result (return $result))))
(= (str:percent-decode $text)
   (function
     (chain (eval (__cetta_lib_str percent-decode $text)) $result (return $result))))

; The codepoints of a text as a list value of one-codepoint strings, so that
; [$c | $rest] matches over its characters.
(= (str:codepoints $text)
   (function
     (chain (eval (__cetta_lib_str codepoints $text)) $result (return $result))))

; One string from a list of codepoints, each a one-codepoint string or an
; integer scalar value.
(= (str:from-codepoints $codepoints)
   (function
     (chain (eval (__cetta_lib_str from-codepoints $codepoints)) $result (return $result))))

; Character classes over codepoints, those of the C locale: alpha, digit,
; alnum, lower, upper, space, blank, punct, print, graph, cntrl, xdigit, word
; (alnum or _) and ascii.  A codepoint beyond ASCII is in none of them.
; Whether every codepoint of a text is in a class (the empty text is), and
; whether its first codepoint is (the empty text has none).
(= (str:is-all-in $class $text)
   (function
     (chain (eval (__cetta_lib_str is-all-in $class $text)) $result (return $result))))

(= (str:is-initial-in $class $text)
   (function
     (chain (eval (__cetta_lib_str is-initial-in $class $text)) $result (return $result))))

; Spelling tests: letters and digits only; a lower-case or an upper-case
; initial; and a lower word or an upper word, such an initial followed by word
; characters.
(= (str:is-alphanumeric $text)
   (function
     (chain (eval (__cetta_lib_str is-alphanumeric $text)) $result (return $result))))

(= (str:is-lower-initial $text)
   (function
     (chain (eval (__cetta_lib_str is-lower-initial $text)) $result (return $result))))

(= (str:is-upper-initial $text)
   (function
     (chain (eval (__cetta_lib_str is-upper-initial $text)) $result (return $result))))

(= (str:is-lower-word $text)
   (function
     (chain (eval (__cetta_lib_str is-lower-word $text)) $result (return $result))))

(= (str:is-upper-word $text)
   (function
     (chain (eval (__cetta_lib_str is-upper-word $text)) $result (return $result))))

; A symbol from a string: nonempty UTF-8 without NUL.
(= (str:string->symbol $text)
   (function
     (chain (eval (__cetta_lib_str string->symbol $text)) $result (return $result))))

(= (str:symbol->string $symbol)
   (function
     (chain (eval (__cetta_lib_str symbol->string $symbol)) $result (return $result))))

; A number from its whole decimal spelling: an integer of any size, or a
; float with a point or an exponent, rounded to the nearest double; a float
; beyond the finite doubles is refused.
(= (str:string->number $text)
   (function
     (chain (eval (__cetta_lib_str string->number $text)) $result (return $result))))

(= (str:number->string $number)
   (function
     (chain (eval (__cetta_lib_str number->string $number)) $result (return $result))))

; A string set is built once from a list of strings and can be bound and
; shared; membership searches it without rebuilding it.
(= (str:set $strings)
   (function
     (chain (eval (__cetta_lib_str set $strings)) $result (return $result))))

(= (str:is-set-member $set $text)
   (function
     (chain (eval (__cetta_lib_str is-set-member $set $text)) $result (return $result))))

; The quoting schemes are metta, json, tptp-single and tptp-double: the body
; of a MeTTa string literal, of a JSON string, of a TPTP quoted atom and of a
; TPTP distinct object.
(= (str:escape $scheme $text)
   (function
     (chain (eval (__cetta_lib_str escape $scheme $text)) $result (return $result))))

(= (str:unescape $scheme $text)
   (function
     (chain (eval (__cetta_lib_str unescape $scheme $text)) $result (return $result))))

; ASCII letters in lower case; every other byte unchanged.
(= (str:lower $text)
   (function
     (chain (eval (__cetta_lib_str lower $text)) $result (return $result))))

; Length and slices in characters: a well-formed UTF-8 sequence, or a byte
; that does not begin one.  Unlike the codepoint operations they take any
; bytes; a slice's offsets past the text are clamped to it.
(= (str:char-length $text)
   (function
     (chain (eval (__cetta_lib_str char-length $text)) $result (return $result))))

(= (str:char-slice $text $start $end)
   (function
     (chain (eval (__cetta_lib_str char-slice $text $start $end)) $result (return $result))))

; Pure streaming states are ordinary data. Compute helpers in explicit let
; bindings before handing their state to another operation. The native uses
; the same operator table as compiled consumers, with an inert operand tuple.
; Refusals are (StrRefusedV1 call detail) data, not raised host control.
(: __cetta_lib_str_value (-> Atom Atom Atom))
(: str:utf8-new (-> %Undefined% Atom))
(: str:utf8-feed (-> Atom %Undefined% %Undefined% Atom))
(: str:line-new (-> Atom))
(: str:line-segments (-> %Undefined% %Undefined% Atom))
(: str:collect-lines (-> Atom Atom %Undefined% Atom))
(: str:feed-lines (-> Atom %Undefined% %Undefined% Atom))
(: str:advance-lines (-> Atom %Undefined% %Undefined% Atom))
(: str:find-ascii-uncased (-> %Undefined% %Undefined% Atom))

(= (str:utf8-new $policy)
   (function (chain (eval (__cetta_lib_str_value utf8-new ($policy))) $result
     (return $result))))

; final requests a pending-scalar flush; it does not certify OS EOF. An empty chunk
; with final=False is not end. strict refuses malformed input; ignore erases
; malformed bytes explicitly; replace writes one U+FFFD for each maximal
; subpart (Unicode 3.9), as WHATWG and Python's errors='replace' decode.
; Returned text is valid UTF-8, NUL included.
(= (str:utf8-feed $state $bytes $final)
   (function (chain (eval (__cetta_lib_str_value utf8-feed ($state $bytes $final))) $result
     (return $result))))

(= (str:line-new)
   (function (chain (eval (__cetta_lib_str_value line-new ())) $result
     (return $result))))

; Unicode line boundaries include CRLF as one boundary, even across chunks.
(= (str:line-segments $text $preceding-cr)
   (function (chain (eval (__cetta_lib_str_value line-segments ($text $preceding-cr))) $result
     (return $result))))

; Keep reversed fragments until each line completes, then copy it once.
(= (str:collect-lines $buffer $segments $final)
   (function (chain (eval (__cetta_lib_str_value collect-lines ($buffer $segments $final))) $result
     (return $result))))

; Fused text preparation. feed-lines publishes completed lines; advance-lines
; updates the same counter/CR/pending-prefix state without assembling those
; lines. Both retain the unfinished line for later value observation.
(= (str:feed-lines $buffer $text $final)
   (function (chain (eval (__cetta_lib_str_value feed-lines ($buffer $text $final))) $result
     (return $result))))
(= (str:advance-lines $buffer $text $final)
   (function (chain (eval (__cetta_lib_str_value advance-lines ($buffer $text $final))) $result
     (return $result))))

; Literal ASCII patterns with Unicode-uncased ASCII equivalence. The text may
; hold arbitrary bytes; malformed bytes are opaque, never silently erased.
; Returns a byte offset or TextNotFound. This is not a regex operation.
(= (str:find-ascii-uncased $text $needle)
   (function (chain (eval (__cetta_lib_str_value find-ascii-uncased ($text $needle))) $result
     (return $result))))

; Unwrap HEAD envelopes and anonymous lists of forms through DEPTH levels.
; Ordinary forms and quoted arguments retain their exact bytes and order.
; Incomplete input is unchanged. If no named envelope is removed, all input
; bytes are unchanged; otherwise emit one list of surviving complete forms,
; excluding outside prose and stray closing parentheses. Double quotes and
; escaped characters shield parentheses; this does not parse or evaluate code.
; Whitespace follows Unicode 15 Python str.isspace; input must be valid UTF-8.
(= (str:unwrap-envelopes $text $head $depth)
   (function
     (chain (eval (__cetta_lib_str unwrap-envelopes $text $head $depth)) $result (return $result))))

; Unicode character data (Unicode 17.0.0), trimming/splitting by property mask,
; code-point substring search, and raw byte construction.
(= (str:byte-values $text)
   (function
     (chain (eval (__cetta_lib_str byte-values $text)) $result (return $result))))
(= (str:siphash13 $k0 $k1 $text)
   (function
     (chain (eval (__cetta_lib_str siphash13 $k0 $k1 $text)) $result (return $result))))
(= (str:codepoint-values $text)
   (function
     (chain (eval (__cetta_lib_str codepoint-values $text)) $result (return $result))))
(= (str:from-bytes $values)
   (function
     (chain (eval (__cetta_lib_str from-bytes $values)) $result (return $result))))
(= (str:from-codepoints-generalized $values)
   (function
     (chain (eval (__cetta_lib_str from-codepoints-generalized $values)) $result (return $result))))
(= (str:case-map $kind $text)
   (function
     (chain (eval (__cetta_lib_str case-map $kind $text)) $result (return $result))))
(= (str:props-all $mask $text)
   (function
     (chain (eval (__cetta_lib_str props-all $mask $text)) $result (return $result))))
(= (str:props-any $mask $text)
   (function
     (chain (eval (__cetta_lib_str props-any $mask $text)) $result (return $result))))
(= (str:code-props $cp)
   (function
     (chain (eval (__cetta_lib_str code-props $cp)) $result (return $result))))
; (str:props-ranges MASK) is the code points with a property of MASK as the
; bounds of their runs, (LOW HIGH ...) in order; (str:case-firsts KIND) each
; code point whose full "lower" or "upper" case mapping begins with another,
; (CODE-POINT FIRST ...) in code point order
; (str:codepoint-slice TEXT START STOP) is TEXT's code points from START up to
; STOP (code point offsets, clipped to the text)
(= (str:codepoint-slice $text $start $stop)
   (function
     (chain (eval (__cetta_lib_str codepoint-slice $text $start $stop)) $result (return $result))))
(= (str:props-ranges $mask)
   (function
     (chain (eval (__cetta_lib_str props-ranges $mask)) $result (return $result))))
(= (str:case-firsts $kind)
   (function
     (chain (eval (__cetta_lib_str case-firsts $kind)) $result (return $result))))
(= (str:trim-props $mask $side $text)
   (function
     (chain (eval (__cetta_lib_str trim-props $mask $side $text)) $result (return $result))))
(= (str:trim-chars $chars $side $text)
   (function
     (chain (eval (__cetta_lib_str trim-chars $chars $side $text)) $result (return $result))))
(= (str:split-props $mask $limit $text)
   (function
     (chain (eval (__cetta_lib_str split-props $mask $limit $text)) $result (return $result))))
(= (str:rsplit-props $mask $limit $text)
   (function
     (chain (eval (__cetta_lib_str rsplit-props $mask $limit $text)) $result (return $result))))
(= (str:find-index $sub $text)
   (function
     (chain (eval (__cetta_lib_str find-index $sub $text)) $result (return $result))))
(= (str:rfind-index $sub $text)
   (function
     (chain (eval (__cetta_lib_str rfind-index $sub $text)) $result (return $result))))
