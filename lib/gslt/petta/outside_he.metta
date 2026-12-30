; What a live run answers for the open judgments of langdef/basis/HE.module.
;
; Import this file beside the equations that
;   (gslt:to-metta "language" petta "langdef/basis/HE.module" "HE" LNil)
; gives, and tell it the words of the definition with (outside:use $definition). A program
; is a list of atoms here: (outside:atom (quote A)) puts A into its space, and
; (outside:ask (quote A)) evaluates A and prints the answers as HE does. The first error
; among the answers to a question ends the program, as in HE. (outside:answers (quote A))
; gives the answers as a list of texts.
;
; An atom is a term of the definition: ("Lit" ("Int" ..)), ("Lit" ("IfWord")) for a word,
; ("Lit" ("Symbol" "a")) for any other symbol, ("Expr" ..) for an expression, and a
; variable is a variable of the run.

!(import! &self (library gslt_programs))

!(bind! &outside-halted (new-state False))
!(bind! &outside-spaces-made (new-state 0))
!(bind! &outside-states-made (new-state 0))
!(bind! &outside-words (new-space))
!(bind! &outside-names (new-space))
!(bind! &outside-spaces (new-space))
!(bind! &outside-states (new-space))
!(bind! &outside-self (new-space))

; ---- the words of the definition ----
(= (outside:use $definition)
   (let* (((Unfoldable $env $table $labels (Host $words $own $same)) $definition) ($_ (outside:clear &outside-words)) ($_2 (outside:each-word $words))) True))
(= (outside:each-word LNil) True)
(= (outside:each-word (LCons ($word $constructor) $rest)) (let $_ (add-atom &outside-words (word $word $constructor)) (outside:each-word $rest)))
(= (outside:constructor-of $word) (case (once (match &outside-words (word $word $c) $c)) ((Empty none) ($found (some $found)))))
(= (outside:word-of $constructor) (case (once (match &outside-words (word $w $constructor) $w)) ((Empty none) ($found (some $found)))))
(= (outside:clear $space) (let $_ (collapse (let $a (get-atoms $space) (remove-atom $space $a))) True))
; Another program from the start.
(= (outside:reset)
   (let* (($_ (collapse (outside:clear (superpose (&outside-names &outside-spaces &outside-states &outside-self))))) ($_2 (change-state! &outside-halted False))) True))

; ---- atoms of the run as terms of the definition ----
(= (outside:term $v)
   (if (is-var $v) $v
       (if (== $v ()) ("Expr" ("Nil"))
           (if (== (get-metatype $v) Expression) ("Expr" (outside:terms $v)) (outside:term-of-word $v)))))
(= (outside:terms $xs) (if (== $xs ()) ("Nil") (let ($h $t) (decons-atom $xs) ("Cons" (outside:term $h) (outside:terms $t)))))
(= (outside:term-of-word $v)
   (if (== $v True) ("True")
       (if (== $v False) ("False")
           (let $type (get-type $v)
             (if (== $type String) ("Lit" ("Str" $v))
                 (if (== $type Number) (outside:number $v) (outside:symbol (repr $v))))))))
(= (outside:number $n)
   (if (program:integer? (repr $n)) (let $z (parse (gslt:transform-text (program:integer $n))) ("Lit" ("Int" $z)))
       (parse (gslt:transform-text (program:made1 "Lit" (program:made1 "Float" (program:float $n)))))))
; A name that bind! has given stands for its value.
(= (outside:symbol $s)
   (case (once (match &outside-names (name $s $value) $value))
     ((Empty (case (outside:constructor-of $s) (((some $c) ("Lit" ($c))) (none ("Lit" ("Symbol" $s)))))) ($found $found))))

(= (outside:digits ("Zero")) 0)
(= (outside:digits ("Even" $more)) (* 2 (outside:digits $more)))
(= (outside:digits ("Odd" $more)) (+ 1 (* 2 (outside:digits $more))))
(= (outside:integer ("zZero")) 0)
(= (outside:integer ("zPos" $d)) (outside:digits $d))
(= (outside:integer ("zNeg" $d)) (- 0 (outside:digits $d)))
(= (outside:float ("fZero")) 0.0)
(= (outside:float ("fNegZero")) -0.0)
(= (outside:float ("fPosInf")) inf)
(= (outside:float ("fNegInf")) -inf)
(= (outside:float ("fNaN")) nan)
(= (outside:float ("fFinite" ("fPlus") $digits $exp)) (outside:magnitude $digits $exp))
(= (outside:float ("fFinite" ("fMinus") $digits $exp)) (- 0.0 (outside:magnitude $digits $exp)))
(= (outside:magnitude $digits $exp) (* (outside:digits $digits) (pow-math 2.0 (outside:integer $exp))))

; ---- terms as text ----
; A variable has a number, its place among the variables of the whole answer.
(= (outside:text $t) (outside:text-in (outside:variables $t ()) $t))
(= (outside:variables $t $seen) (if (is-var $t) (if (outside:seen? $t $seen) $seen (cons-atom $t $seen)) (outside:variables-in $t $seen)))
(= (outside:variables-in ("Lit" $_) $seen) $seen)
(= (outside:variables-in ("True") $seen) $seen)
(= (outside:variables-in ("False") $seen) $seen)
(= (outside:variables-in ("Expr" $xs) $seen) (outside:variables-of $xs $seen))
(= (outside:variables-in ("Done" $xs $ys) $seen) (if (== $xs ("Nil")) $seen (outside:variables-of $ys $seen)))
(= (outside:variables-of ("Nil") $seen) $seen)
(= (outside:variables-of ("Cons" $h $t) $seen) (outside:variables-of $t (outside:variables $h $seen)))
(= (outside:seen? $x $seen) (if (== $seen ()) False (let ($h $t) (decons-atom $seen) (if (== $h $x) True (outside:seen? $x $t)))))
(= (outside:number-of $x $seen) (let ($h $t) (decons-atom $seen) (if (== $h $x) (+ 1 (size-atom $t)) (outside:number-of $x $t))))
(= (outside:text-in $vs $t) (if (is-var $t) (str:concat "$v" (repr (outside:number-of $t $vs))) (outside:text-of $vs $t)))
(= (outside:text-of $vs ("Lit" $x)) (outside:word-text $vs $x))
(= (outside:text-of $vs ("True")) "True")
(= (outside:text-of $vs ("False")) "False")
(= (outside:text-of $vs ("Expr" $xs)) (str:join "" ("(" (str:join " " (outside:texts $vs $xs)) ")")))
(= (outside:text-of $vs ("Done" $_ $ys)) (str:join "" ("(" (str:join " " (outside:texts $vs $ys)) ")")))
(= (outside:texts $vs ("Nil")) ())
(= (outside:texts $vs ("Cons" $h $t)) (let* (($first (outside:text-in $vs $h)) ($rest (outside:texts $vs $t))) (cons-atom $first $rest)))
(= (outside:word-text $vs $x)
   (case (car-atom $x)
     (("Symbol" (let ("Symbol" $s) $x (outside:symbol-text $vs $s)))
      ("Int" (let ("Int" $z) $x (repr (outside:integer $z))))
      ("Str" (let ("Str" $s2) $x (str:join "\\n" (str:split "\n" (repr $s2)))))
      ("Float" (let ("Float" $f) $x (outside:float-text $f)))
      ("Self" "ModuleSpace(GroundingSpace-top)")
      ($c (case (outside:word-of $c) (((some $w) $w) (none $c)))))))
(= (outside:float-text $f)
   (case $f ((("fNaN") "NaN") (("fPosInf") "inf") (("fNegInf") "-inf") ($_ (let* (($x (outside:float $f)) ($s (repr $x))) (outside:as-he-writes $s))))))
; HE writes 1e16 and 1.5e-5, and all digits for what lies between 0.0001 and 1e16.
(= (outside:as-he-writes $s)
   (if (str:starts-with $s "-") (let* (($n (str:char-length $s)) ($rest (str:char-slice $s 1 $n)) ($written (outside:as-he-writes $rest))) (str:concat "-" $written))
       (let* ((($m $e) (outside:cut "e" $s)) (($whole $part) (outside:cut "." $m)) ($exponent (if (== $e "") 0 (str:string->number $e)))
              ($all (str:concat $whole $part)) ($zeros (outside:zeros-before $all 0)) ($digits (outside:digits-between $all $zeros))
              ($long (str:char-length $whole)) ($point (- (+ $long $exponent) $zeros)))
         (if (or (> $point 16) (< $point -3)) (outside:with-exponent $digits (- $point 1))
             (if (== $e "") $s (outside:with-all-digits $digits $point))))))
(= (outside:cut $at $s)
   (let $n (str:find-index $at $s) (if (== $n -1) ($s "") (let* (($k (+ $n 1)) ($end (str:char-length $s)) ($a (str:char-slice $s 0 $n)) ($b (str:char-slice $s $k $end))) ($a $b)))))
(= (outside:zeros-before $s $i)
   (let $n (str:char-length $s) (if (== $i $n) 0 (let* (($k (+ $i 1)) ($c (str:char-slice $s $i $k))) (if (== $c "0") (outside:zeros-before $s $k) $i)))))
(= (outside:digits-between $s $from) (let* (($n (str:char-length $s)) ($to (outside:end-of-digits $s $n))) (if (> $from $to) "0" (str:char-slice $s $from $to))))
(= (outside:end-of-digits $s $n)
   (if (== $n 0) 0 (let* (($k (- $n 1)) ($c (str:char-slice $s $k $n))) (if (== $c "0") (outside:end-of-digits $s $k) $n))))
(= (outside:with-exponent $digits $exponent)
   (let* (($n (str:char-length $digits)) ($first (str:char-slice $digits 0 1)) ($more (str:char-slice $digits 1 $n)) ($x (repr $exponent)))
     (if (== $more "") (str:join "" ($first "e" $x)) (str:join "" ($first "." $more "e" $x)))))
(= (outside:with-all-digits $digits $point)
   (let $n (str:char-length $digits)
     (if (>= $point $n) (let* (($missing (- $point $n)) ($zeros (outside:zeros $missing))) (str:join "" ($digits $zeros ".0")))
         (let* (($a (str:char-slice $digits 0 $point)) ($b (str:char-slice $digits $point $n))) (str:join "" ($a "." $b))))))
(= (outside:zeros $n) (if (== $n 0) "" (let* (($k (- $n 1)) ($more (outside:zeros $k))) (str:concat "0" $more))))
; A state shows its value. A space has the name that it got from bind!, if it has one.
(= (outside:symbol-text $vs $s)
   (case (once (match &outside-states (state $s $cell $_t) $cell))
     ((Empty (case (once (match &outside-spaces (space $s $sp) $sp))
               ((Empty $s) ($_ (case (once (match &outside-names (name $name ("Lit" ("Symbol" $s))) $name)) ((Empty $s) ($given $given)))))))
      ($cell (str:join "" ("(State " (outside:text-in $vs (get-state $cell)) ")"))))))

; ---- spaces ----
; A space of the run holds (kept KEY ATOM). In KEY an integer stands for a float of the
; same value, so 1 finds 1.0, and an expression that was evaluated is one like any other.
; KEY has variables of its own: what it is compared with says nothing about ATOM.
(= (outside:keep $space $a) (let $k (copy_term (outside:key $a)) (add-atom $space (kept $k $a))))
(= (outside:key $t) (if (is-var $t) $t (outside:key-of $t)))
(= (outside:key-of ("Lit" $x)) (outside:word-key $x))
(= (outside:key-of ("True")) ("True"))
(= (outside:key-of ("False")) ("False"))
(= (outside:key-of ("Expr" $xs)) ("Expr" (outside:keys $xs)))
(= (outside:key-of ("Done" $_ $ys)) ("Expr" (outside:keys $ys)))
(= (outside:keys ("Nil")) ("Nil"))
(= (outside:keys ("Cons" $h $t)) ("Cons" (outside:key $h) (outside:keys $t)))
(= (outside:word-key $x) (if (== (car-atom $x) "Float") (outside:float-key $x) ("Lit" $x)))
(= (outside:float-key ("Float" $f))
   (let $n (outside:float $f)
     (if (or (isnan-math $n) (isinf-math $n)) ("Lit" ("Float" $f)) (let $whole (floor-math $n) (if (== $n $whole) (outside:number $whole) ("Lit" ("Float" $f)))))))
; What a call looks like from the outside: words, and the heads of its operands.
(= (outside:looks ("Nil")) ("Nil"))
(= (outside:looks ("Cons" $h $t)) ("Cons" (outside:look $h) (outside:looks $t)))
(= (outside:look $t) (if (is-var $t) $any (outside:look-of $t)))
(= (outside:look-of ("Lit" $x)) (outside:word-key $x))
(= (outside:look-of ("True")) ("True"))
(= (outside:look-of ("False")) ("False"))
(= (outside:look-of ("Expr" $xs)) ("Expr" (outside:look-in $xs)))
(= (outside:look-of ("Done" $_ $ys)) ("Expr" (outside:look-in $ys)))
(= (outside:look-in ("Nil")) ("Nil"))
(= (outside:look-in ("Cons" $h $_1)) ("Cons" (outside:look-head $h) $_2))
(= (outside:look-head $h) (if (is-var $h) $any (if (== (car-atom $h) "Lit") (outside:key-of $h) $any2)))
(= (outside:space-of ("Lit" $x)) (outside:space-named $x))
(= (outside:space-named ("Self")) &outside-self)
(= (outside:space-named ("Symbol" $name)) (match &outside-spaces (space $name $sp) $sp))

(= (language:isUnknown $x) (if (is-var $x) True (empty)))
(= (language:unknown ("Nil")) $any)
(= (language:isSpace $x) (if (is-var $x) (empty) (let $_ (outside:space-of $x) True)))
(= (language:isModule ("Lit" ("Self"))) True)
(= (language:atomOf $s $p) (let* (($sp (outside:space-of $s)) ($k (copy_term (outside:key $p)))) (match $sp (kept $k $a) $a)))
(= (language:heldIn $s) (let $sp (outside:space-of $s) (match $sp (kept $k $a) $a)))
(= (language:equation $s $ts)
   (let* (($k (outside:looks $ts)) ($sp (outside:space-of $s)))
     (match $sp (kept ("Expr" ("Cons" ("Lit" ("EquationWord")) ("Cons" ("Expr" $k) $_1))) ("Expr" ("Cons" $_2 ("Cons" ("Expr" $ps) ("Cons" $b ("Nil"))))))
       ("equation" $ps $b))))
; The types t of (: b t) and (:< b t) for a b that is the atom, up to the values of
; variables, in the order in which the space got them. Most atoms have none, and that is
; seen without looking into them.
(= (language:declarations $s $a) (outside:term-list (collapse (outside:said $s ("Lit" ("Typing")) $a))))
(= (language:supertypes $s $t) (if (is-var $t) ("Nil") (outside:term-list (collapse (outside:said $s ("Lit" ("Above")) $t)))))
(= (outside:said $s $relation $a)
   (let* (($look (outside:look $a)) ($sp (outside:space-of $s))
          (some (once (match $sp (kept ("Expr" ("Cons" $relation ("Cons" $look $_1))) $_2) some)))
          ($key (copy_term (outside:key $a))) ($k (copy_term $key)))
     (match $sp (kept ("Expr" ("Cons" $relation ("Cons" $k $_4))) ("Expr" ("Cons" $_5 ("Cons" $b ("Cons" $t ("Nil"))))))
       (let $key (outside:key $b) $t))))
(= (outside:term-list $xs) (if (== $xs ()) ("Nil") (let ($h $t) (decons-atom $xs) ("Cons" $h (outside:term-list $t)))))
(= (language:added $s $a) (let $sp (outside:space-of $s) (let $_ (outside:keep $sp $a) True)))
; One atom goes that differs in no more than the names of variables. remove-atom would
; take all that unify with it, so the others come back.
(= (language:taken $s $a)
   (let* (($sp (outside:space-of $s)) ($key (outside:key $a)) ($k (copy_term $key)) ($all (collapse (match $sp (kept $k $b) (kept $k $b)))) ($rest (outside:without-one $key $all)))
     (if (== $rest none) True
         (let* (($k2 (copy_term $key)) ($_1 (remove-atom $sp (kept $k2 $any))) ($_2 (collapse (let $x (superpose $rest) (add-atom $sp $x))))) True))))
(= (outside:without-one $key $all)
   (if (== $all ()) none
       (let* (($first (car-atom $all)) ((kept $k $b) $first) ($rest (cdr-atom $all)))
         (if (=alpha $k $key) $rest (case (outside:without-one $key $rest) ((none none) ($more (cons-atom $first $more))))))))
(= (language:freshSpace ("Nil"))
   (let* (($n (+ 1 (get-state &outside-spaces-made))) ($_ (change-state! &outside-spaces-made $n)) ($name (str:concat "GroundingSpace-" (repr $n)))
          ($sp (str:string->symbol (str:concat "&outside-space-" (repr $n)))) ($_2 (add-atom &outside-spaces (space $name $sp))))
     ("Lit" ("Symbol" $name))))

; ---- states ----
(= (language:stateMade $a $t)
   (let* (($n (+ 1 (get-state &outside-states-made))) ($_ (change-state! &outside-states-made $n)) ($name (str:concat "state-" (repr $n)))
          ($cell (str:string->symbol (str:concat "&outside-state-" (repr $n)))) ($_2 (change-state! $cell $a)) ($_3 (add-atom &outside-states (state $name $cell $t))))
     ("Lit" ("Symbol" $name))))
(= (language:stateType ("Lit" ("Symbol" $s))) (match &outside-states (state $s $cell $t) $t))
(= (language:stateRead ("Lit" ("Symbol" $s))) (let $cell (match &outside-states (state $s $cell0 $t) $cell0) (get-state $cell)))
(= (language:stateChanged ("Lit" ("Symbol" $s)) $a) (let $cell (match &outside-states (state $s $cell0 $t) $cell0) (let $_ (change-state! $cell $a) True)))

; ---- sine and the like ----
; What PeTTa calls an error has the value NaN in HE, except that the logarithm of 0 is -inf.
(= (language:floatOf ($w) $f)
   (let $x (outside:float $f)
     (if (isnan-math $x) ("fNaN")
         (if (and (== $w "LogMath") (== $x 0.0)) ("fNegInf")
             (if (and (== $w "LogMath") (== $x inf)) ("fPosInf")
                 (case (catch (outside:at-float $w $x)) (((Error $why $where) ("fNaN")) ($y (let ("Lit" ("Float" $g)) (outside:number $y) $g)))))))))
(= (outside:at-float $w $x)
   (case $w (("SinMath" (sin-math $x)) ("CosMath" (cos-math $x)) ("TanMath" (tan-math $x)) ("AsinMath" (asin-math $x)) ("AcosMath" (acos-math $x))
             ("AtanMath" (atan-math $x)) ("LogMath" (log-math 2.718281828459045 $x)))))

; ---- names, texts and what is printed ----
(= (language:bound ("Lit" ("Symbol" $s)) $value) (let $_ (add-atom &outside-names (name $s $value)) True))
(= (language:sealedExcept $ts $a) (let ($ts2 $a2) (copy_term ($ts $a)) (let $ts $ts2 $a2)))
(= (language:alphaSame $a $b) (if (=alpha $a $b) True (empty)))
(= (language:printed $x) (let $_ (println! (atom_concat (outside:shown $x) "")) True))
; println! prints a text without its quotes, and trace! with them.
(= (language:traced $x) (let $_ (trace! (atom_concat (outside:text $x) "") True) True))
(= (language:termRepr $x) (outside:text $x))
(= (language:spelled ($word)) (let (some $text) (outside:word-of $word) $text))
(= (language:saying ($word) $t) (let (some $text) (outside:word-of $word) ("Lit" ("Symbol" (str:concat $text (outside:text $t))))))
; `format-args` puts an operand into each {}, a text without its quotes.
(= (language:textFormat $text $args) (str:join "" (outside:filled (str:split "{}" $text) $args)))
(= (outside:filled $pieces $args)
   (let ($piece $rest) (decons-atom $pieces)
     (if (== $rest ()) $pieces
         (case $args
           ((("Cons" $a $as) (let $more (outside:filled $rest $as) (cons-atom $piece (cons-atom (outside:shown $a) $more))))
            ($_ (let $more (outside:filled $rest $args) (cons-atom $piece (cons-atom "{}" $more)))))))))
(= (outside:shown $a) (if (is-var $a) (outside:text $a) (case $a ((("Lit" ("Str" $s)) $s) ($_ (outside:text $a))))))
(= (language:textParse ("Lit" ("Str" $s)))
   (let $a (catch (parse $s)) (if (is-var $a) $a (case $a (((Error (syntax_error $why) $where) (empty)) ($_ (outside:term $a)))))))
(= (language:inOrder $xs) (outside:text-terms (msort (outside:strings $xs))))
(= (outside:strings ("Nil")) ())
(= (outside:strings ("Cons" ("Lit" ("Str" $s)) $rest)) (let $more (outside:strings $rest) (cons-atom $s $more)))
(= (outside:text-terms $texts) (if (== $texts ()) ("Nil") (let ($h $t) (decons-atom $texts) ("Cons" ("Lit" ("Str" $h)) (outside:text-terms $t)))))
; What a test says. An open answer has the same number in all four lists.
(= (language:report $expected $got $missed $excessive)
   (let* (($vs (outside:variables-of $expected (outside:variables-of $got ())))
          ($more (if (== $missed ("Nil")) "" (str:concat "\nMissed results: " (outside:listing $vs $missed))))
          ($most (if (== $excessive ("Nil")) "" (str:concat "\nExcessive results: " (outside:listing $vs $excessive)))))
     ("Lit" ("Str" (str:join "" ("\nExpected: [" (outside:listing $vs $expected) "]\nGot: [" (outside:listing $vs $got) "]" $more $most))))))
(= (outside:listing $vs $xs) (str:join ", " (outside:texts $vs $xs)))

; ---- a program, atom by atom ----
(= (outside:atom $form) (if (get-state &outside-halted) True (let $_ (outside:keep &outside-self (outside:term $form)) True)))
(= (outside:values $form) (let $a (outside:term $form) (collapse (language:as-normal ("Lit" ("Self")) $a ("Lit" ("Undefined"))))))
(= (outside:answers $form) (outside:each-text (outside:values $form)))
(= (outside:each-text $xs) (if (== $xs ()) () (let ($h $t) (decons-atom $xs) (cons-atom (outside:text $h) (outside:each-text $t)))))
; HE does not say that there was nothing to say.
(= (outside:ask $form)
   (if (get-state &outside-halted) True
       (let* (($values (outside:values $form)) ($texts (outside:each-text $values))
              ($_ (if (outside:only-units? $texts) True (println! (atom_concat (str:join "" ("[" (str:join ", " $texts) "]")) ""))))
              ($_2 (if (outside:any-error? $values) (change-state! &outside-halted True) True)))
         True)))
(= (outside:only-units? $texts) (if (== $texts ()) True (let ($h $t) (decons-atom $texts) (if (== $h "()") (outside:only-units? $t) False))))
(= (outside:any-error? $xs)
   (if (== $xs ()) False (let ($h $t) (decons-atom $xs) (if (== (collapse (language:isError-normal $h)) ()) (outside:any-error? $t) True))))
