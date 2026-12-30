; What a live run in Relay answers for the judgments that a definition leaves open, as far
; as langdef/basis/HE.module and langdef/basis/PeTTa.module ask the same. What only one of
; them asks is in outside_he_in_relay.metta and in outside_petta_in_relay.metta, and
; langdef/basis/README.md says what each of these judgments means.
;
; A definition runs in Relay as one text: the equations that
;   (gslt:to-metta "language" relay PATH THEORY LNil)
; gives (petta/relay_definitions.metta has the functions that come with them), this file,
; the file of the language, and for each word of the definition a line like
;   !(outside:word "if" ("IfWord"))
;
; An atom is a term of the definition: ("Lit" ("Int" ..)), ("Lit" ("IfWord")) for a word,
; ("Lit" ("Symbol" "a")) for any other symbol, ("Expr" ..) for an expression, and a
; variable is a variable of the run.
;
; The file of a language says
;   (outside:key A)                    what is compared when A is looked for in a space
;   (outside:name-shown S)             how it writes the symbol S
;   (outside:word-shown C)             how it writes the word C
;   (outside:quoted S)                 how it writes the text S in an expression
;   (outside:float-shown DIGITS POINT) how it writes a float with these DIGITS, without zeros
;                                      at both ends, and its point after POINT of them
;   (outside:no-number)                how it writes the float that is no number
;   (outside:left-out)                 what format-args has for an operand that is missing
; and it adds equations to outside:parts and outside:text-of for terms that only it has.

!(bind! &outside-words (new-space))
!(bind! &outside-names (new-space))
!(bind! &outside-spaces (new-space))
!(bind! &outside-states (new-space))
!(bind! &outside-self (new-space))
!(bind! &outside-marks (new-space))

; ---- what the other parts use ----
(= (outside:same $x $x) True)
(= (outside:new $any) $new)
(= (outside:open? $x) (== (get-metatype $x) Variable))
; How often this was asked for already, and once more now.
(= (outside:next $what)
   (let* (($n (outside:so-far $what)) ($_ (remove-atom &outside-marks (count $what $n))) ($k (+ $n 1)) ($_2 (add-atom &outside-marks (count $what $k)))) $k))
(= (outside:so-far $what) (case (work:once (match &outside-marks (count $what $n) $n)) ((Empty 0) ($n $n))))
; After an error a program goes no further.
(= (outside:halted?) (case (work:once (match &outside-marks halted halted)) ((Empty False) ($_ True))))
(= (outside:halt) (add-atom &outside-marks halted))
; A list of the run as one of the definition.
(= (outside:term-list $xs)
   (case (size-atom $xs) ((0 ("Nil")) ($_ (let* ((($h $t) (decons-atom $xs)) ($rest (outside:term-list $t))) ("Cons" $h $rest))))))

; ---- the words of the definition ----
(= (outside:word $word $constructor) (add-atom &outside-words (word $word $constructor)))
(= (outside:constructor-of $word) (case (work:once (match &outside-words (word $word $c) $c)) ((Empty none) ($c (some $c)))))
(= (outside:word-of $constructor) (case (work:once (match &outside-words (word $w $constructor) $w)) ((Empty none) ($w (some $w)))))

; ---- atoms of the run as terms of the definition ----
(= (outside:read $text) (let $v (parse $text) (outside:term $v)))
(= (outside:term $v)
   (case (get-metatype $v)
     ((Variable $v)
      (Expression (let $ts (outside:terms $v) ("Expr" $ts)))
      ($_ (outside:term-of-word $v)))))
(= (outside:terms $xs)
   (case (size-atom $xs)
     ((0 ("Nil"))
      ($_ (let* ((($h $t) (decons-atom $xs)) ($first (outside:term $h)) ($rest (outside:terms $t))) ("Cons" $first $rest))))))
(= (outside:term-of-word $v)
   (case (get-type $v)
     (((Typed String) ("Lit" ("Str" $v)))
      ((Typed Bool) (if $v ("True") ("False")))
      ((Typed Number) (outside:number $v))
      ($_ (let $s (repr $v) (outside:symbol $s))))))
; Relay has 1/2 for a number, and does not take 1e10 for one.
(= (outside:number $n)
   (let $s (repr $n)
     (if (== (str:find-index "/" $s) -1) (outside:number-of $n) (outside:symbol $s))))
(= (outside:number-of $n) (case (% $n 1) ((0 (let $z (outside:z-of $n) ("Lit" ("Int" $z)))) ($_ (let $f (outside:f-of $n) ("Lit" ("Float" $f)))))))
(= (outside:z-of $n)
   (if (== $n 0) ("zZero")
       (if (> $n 0) (let $d (outside:digits-of $n) ("zPos" $d)) (let* (($m (- 0 $n)) ($d (outside:digits-of $m))) ("zNeg" $d)))))
(= (outside:digits-of $n)
   (if (== $n 0) ("Zero")
       (let* (($last (% $n 2)) ($half (/ (- $n $last) 2)) ($d (outside:digits-of $half))) (if (== $last 0) ("Even" $d) ("Odd" $d)))))
; Its sign, 53 binary digits and an exponent, see langdef/basis/Floats.module.
(= (outside:f-of $n)
   (case (repr $n) (("0.0" ("fZero")) ("-0.0" ("fNegZero")) ("inf" ("fPosInf")) ("-inf" ("fNegInf")) ("NaN" ("fNaN")) ($_ (outside:finite $n)))))
(= (outside:finite $n)
   (let* (($size (if (< $n 0) (- 0.0 $n) $n)) ((Scaled $whole $exponent) (outside:scaled $size 0)) ($m (float:to-int $whole)) ($d (outside:digits-of $m)) ($e (outside:z-of $exponent)))
     (if (< $n 0) ("fFinite" ("fMinus") $d $e) ("fFinite" ("fPlus") $d $e))))
(= (outside:scaled $size $exponent)
   (if (>= $size 9007199254740992) (outside:scaled (/ $size 2.0) (+ $exponent 1))
       (if (< $size 4503599627370496) (if (> $exponent -1074) (outside:scaled (* $size 2.0) (- $exponent 1)) (Scaled $size $exponent)) (Scaled $size $exponent))))
; A name that bind! has given stands for its value.
(= (outside:symbol $s)
   (case (work:once (match &outside-names (name $s $value) $value))
     ((Empty (case (outside:constructor-of $s) (((some $c) ("Lit" $c)) ($_ (outside:symbol-or-number $s))))) ($value $value))))
(= (outside:symbol-or-number $s)
   (case (str:string->number $s) (((Refused $why $at) ("Lit" ("Symbol" $s))) ($n (outside:number-of $n)))))
; The atom that a text stands for. There is none if the text is not one atom.
(= (outside:parsed $s)
   (let $a (parse $s) (if (outside:open? $a) $a (case $a (((Error (parse $t) ParseFailed) (empty)) ($_ (outside:term $a)))))))

(= (outside:digits ("Zero")) 0)
(= (outside:digits ("Even" $more)) (* 2 (outside:digits $more)))
(= (outside:digits ("Odd" $more)) (+ 1 (* 2 (outside:digits $more))))
(= (outside:integer ("zZero")) 0)
(= (outside:integer ("zPos" $d)) (outside:digits $d))
(= (outside:integer ("zNeg" $d)) (- 0 (outside:digits $d)))
(= (outside:float ("fZero")) 0.0)
(= (outside:float ("fNegZero")) -0.0)
(= (outside:float ("fPosInf")) (float:exp 1000.0))
(= (outside:float ("fNegInf")) (float:log 0.0))
(= (outside:float ("fNaN")) (float:log -1.0))
(= (outside:float ("fFinite" ("fPlus") $digits $exp)) (outside:magnitude $digits $exp))
(= (outside:float ("fFinite" ("fMinus") $digits $exp)) (- 0.0 (outside:magnitude $digits $exp)))
(= (outside:magnitude $digits $exp) (* (outside:digits $digits) (pow-math 2.0 (outside:integer $exp))))

; ---- sine and the like ----
; The value of a word at a float, as IEEE 754 has it.
(= (outside:value-at $w $x)
   (case $w (("SinMath" (float:sin $x)) ("CosMath" (float:cos $x)) ("TanMath" (float:tan $x)) ("AsinMath" (float:asin $x)) ("AcosMath" (float:acos $x))
             ("AtanMath" (float:atan $x)) ("LogMath" (float:log $x)) ("ExpOp" (float:exp $x)))))

; ---- terms as text ----
; A variable has a number, its place among the variables of the whole answer. The text is
; made of a copy in which each variable has got its number.
(= (outside:text $t) (let $c (copy_term $t) (let $_ (outside:numbered $c 1) (outside:text-of $c))))
; The next number after those for T.
(= (outside:numbered $t $n)
   (if (outside:open? $t) (let True (outside:same $t ("Number" $n)) (+ $n 1))
       (case (outside:parts $t) ((Empty $n) ($xs (outside:all-numbered $xs $n))))))
(= (outside:all-numbered $xs $n)
   (case $xs ((("Cons" $h $t) (let $m (outside:numbered $h $n) (outside:all-numbered $t $m))) ($_ $n))))
; The terms inside of a term.
(= (outside:parts ("Expr" $xs)) $xs)
(= (outside:parts $_) (empty))
(= (outside:text-of ("Number" $n)) (outside:variable-shown $n))
(= (outside:text-of ("Lit" $x)) (outside:word-text $x))
(= (outside:text-of ("Expr" $xs)) (outside:text-of-list $xs))
(= (outside:text-of-list $xs) (let $s (outside:joined " " $xs) (str:join "" ("(" $s ")"))))
(= (outside:joined $between $xs) (let $texts (outside:texts $xs) (str:join $between $texts)))
(= (outside:texts ("Nil")) ())
(= (outside:texts ("Cons" $h $t)) (let* (($first (outside:text-of $h)) ($rest (outside:texts $t))) (cons-atom $first $rest)))
(= (outside:word-text $x)
   (case $x
     ((("Symbol" $s) (outside:name-shown $s))
      (("Int" $z) (let $n (outside:integer $z) (repr $n)))
      (("Str" $s) (outside:quoted $s))
      (("Float" $f) (outside:float-text $f))
      ($c (outside:word-shown $c)))))
(= (outside:float-text $f)
   (let* (($n (outside:float $f)) ($s (repr $n)))
     (case $s
       (("inf" $s) ("-inf" $s) ("NaN" (outside:no-number)) ("0.0" $s) ("-0.0" $s)
        ($_ (if (str:starts-with $s "-") (let* (($end (str:char-length $s)) ($size (str:char-slice $s 1 $end)) ($shown (outside:size-text $size))) (str:concat "-" $shown))
                (outside:size-text $s)))))))
(= (outside:size-text $s)
   (let* ((($m $e) (outside:cut "e" $s)) (($whole $part) (outside:cut "." $m)) ($exponent (if (== $e "") 0 (str:string->number $e)))
          ($all (str:concat $whole $part)) ($zeros (outside:zeros-before $all 0)) ($digits (outside:digits-between $all $zeros)) ($long (str:char-length $whole)))
     (outside:float-shown $digits (- (+ $long $exponent) $zeros))))
(= (outside:zeros-before $s $i)
   (let $n (str:char-length $s) (if (== $i $n) 0 (let* (($k (+ $i 1)) ($c (str:char-slice $s $i $k))) (if (== $c "0") (outside:zeros-before $s $k) $i)))))
(= (outside:digits-between $s $from) (let* (($n (str:char-length $s)) ($to (outside:end-of-digits $s $n))) (str:char-slice $s $from $to)))
(= (outside:end-of-digits $s $n) (let* (($k (- $n 1)) ($c (str:char-slice $s $k $n))) (if (== $c "0") (outside:end-of-digits $s $k) $n)))
; All digits, and one after the point in any case.
(= (outside:with-all-digits $digits $point)
   (let $n (str:char-length $digits)
     (if (<= $point 0) (let* (($missing (- 0 $point)) ($zeros (outside:zeros $missing))) (str:join "" ("0." $zeros $digits)))
     (if (>= $point $n) (let* (($missing (- $point $n)) ($zeros (outside:zeros $missing))) (str:join "" ($digits $zeros ".0")))
         (let* (($a (str:char-slice $digits 0 $point)) ($b (str:char-slice $digits $point $n))) (str:join "" ($a "." $b)))))))
(= (outside:zeros $n) (if (== $n 0) "" (let* (($k (- $n 1)) ($more (outside:zeros $k))) (str:concat "0" $more))))
; What stands before a text AT and what comes after it.
(= (outside:cut $at $s)
   (let $n (str:find-index $at $s) (if (== $n -1) ($s "") (let* (($k (+ $n 1)) ($end (str:char-length $s)) ($a (str:char-slice $s 0 $n)) ($b (str:char-slice $s $k $end))) ($a $b)))))
; A text without its quotes.
(= (outside:shown $a) (if (outside:open? $a) (outside:text $a) (case $a ((("Lit" ("Str" $s)) $s) ($_ (outside:text $a))))))
; `format-args` puts an operand into each {}, a text without its quotes.
(= (language:textFormat $text $args) (let* (($pieces (str:split "{}" $text)) ($all (outside:filled $pieces $args))) (str:join "" $all)))
(= (outside:filled $pieces $args)
   (let ($piece $rest) (decons-atom $pieces)
     (case (size-atom $rest)
       ((0 ($piece))
        ($_ (case $args
              ((("Cons" $a $as) (let* (($s (outside:shown $a)) ($more (outside:filled $rest $as)) ($two (cons-atom $s $more))) (cons-atom $piece $two)))
               ($_1 (let* (($more (outside:filled $rest $args)) ($s1 (outside:left-out)) ($two (cons-atom $s1 $more))) (cons-atom $piece $two))))))))))
(= (language:termRepr $x) (outside:text $x))

; ---- variables ----
(= (language:isUnknown $x) (if (outside:open? $x) True (empty)))
(= (language:unknown $n) $new)
(= (language:alphaSame $a $b) (if (=alpha $a $b) True (empty)))

; ---- spaces ----
; &outside-self is the space of the program. A space has a name, a term of the definition,
; and holds (kept KEY ATOM N), where N says which atom came first. KEY has variables of its own: what it is compared with says nothing
; about ATOM.
(= (outside:space-of $name)
   (if (outside:open? $name) (empty)
       (case $name ((("Lit" ("Self")) &outside-self) (("Lit" ("Symbol" $s)) (match &outside-spaces (space $s $sp) $sp)) ($_ (match &outside-spaces (space $name $sp) $sp))))))
(= (outside:space-named $name) (let* (($k (outside:called $name)) ($sp (new-space)) ($_ (add-atom &outside-spaces (space $k $sp)))) $sp))
; Names are mostly symbols, and a text is found faster than a term.
(= (outside:called $name) (case $name ((("Lit" ("Symbol" $s)) $s) ($_ $name))))
(= (outside:keep $space $a) (let* (($k0 (outside:key $a)) ($k (copy_term $k0)) ($n (outside:next atoms))) (add-atom $space (kept $k $a $n))))

; ---- states ----
; A state has a name too. TYPE is for values of what type it is, if the language asks for that.
(= (language:stateRead $name) (if (outside:open? $name) (empty) (let $k (outside:called $name) (match &outside-states (state $k $a $type) $a))))
(= (outside:state-set $name $a)
   (let* (($k (outside:called $name))
          ($type (case (work:once (match &outside-states (state $k $b $u) (was $b $u)))
                   ((Empty ()) ((was $b $u) (let $_ (remove-atom &outside-states (state $k $b $u)) $u)))))
          ($_2 (add-atom &outside-states (state $k $a $type))))
     True))
