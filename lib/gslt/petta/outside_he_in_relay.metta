; What a live run in Relay answers for the open judgments of langdef/basis/HE.module that
; only HE asks. The others are in outside_in_relay.metta, which comes before this file. The
; same for a run in PeTTa is outside_he.metta.
;
; (outside:atom "A") puts the atom A into the space of the program, (outside:ask "A")
; evaluates A and prints the values as HE does, and (outside:answers "A") gives them as a
; list of texts. The first error among the answers to a question ends the program, as in HE.
; A program is a list of texts here, because Relay has readings of its own for some atoms:
; "Empty" is no value there, and the variable of a `let` is another one inside than outside.

; ---- terms as text ----
; An expression that was evaluated is written like any other.
(= (outside:parts ("Done" $_ $ys)) $ys)
(= (outside:text-of ("Done" $_ $ys)) (outside:text-of-list $ys))
(= (outside:text-of ("True")) "True")
(= (outside:text-of ("False")) "False")
(= (outside:word-shown $c)
   (if (== $c ("Self")) "ModuleSpace(GroundingSpace-top)"
       (case (outside:word-of $c) (((some $w) $w) ($_ (repr $c))))))
; HE writes 1e16 and 1.5e-5, and all digits for what lies between 0.0001 and 1e16.
(= (outside:float-shown $digits $point)
   (if (or (> $point 16) (< $point -3))
       (let* (($n (str:char-length $digits)) ($first (str:char-slice $digits 0 1)) ($more (str:char-slice $digits 1 $n)) ($k (- $point 1)) ($x (repr $k)))
         (if (== $more "") (str:join "" ($first "e" $x)) (str:join "" ($first "." $more "e" $x))))
       (outside:with-all-digits $digits $point)))
(= (outside:no-number) "NaN")
(= (outside:quoted $s) (repr $s))
(= (outside:left-out) "{}")
(= (outside:variable-shown $n) (let $s (repr $n) (str:concat "$v" $s)))
; A state shows its value. A space has the name that it got from bind!, if it has one.
(= (outside:name-shown $s)
   (case (work:once (match &outside-states (state $s $value $t) $value))
     ((Empty
       (case (work:once (match &outside-spaces (space $s $sp) $s))
         ((Empty $s)
          ($_ (case (work:once (match &outside-names (name $name ("Lit" ("Symbol" $s))) $name)) ((Empty $s) ($given $given)))))))
      ($value (let $text (outside:text-of $value) (str:join "" ("(State " $text ")")))))))

; ---- spaces ----
; In the key of an atom an integer stands for a float of the same value, so 1 finds 1.0, and
; an expression that was evaluated is one like any other.
(= (outside:key $t) (if (outside:open? $t) $t (outside:key-of $t)))
(= (outside:key-of $t)
   (case $t
     ((("Lit" $x) (outside:word-key $x))
      (("Expr" $xs) (let $ks (outside:keys $xs) ("Expr" $ks)))
      (("Done" $_ $ys) (let $ks (outside:keys $ys) ("Expr" $ks)))
      ($_1 $t))))
(= (outside:keys ("Nil")) ("Nil"))
(= (outside:keys ("Cons" $h $t)) (let* (($k (outside:key $h)) ($ks (outside:keys $t))) ("Cons" $k $ks)))
(= (outside:word-key $x) (case $x ((("Float" $f) (outside:float-key $f)) ($_ ("Lit" $x)))))
(= (outside:float-key $f)
   (case $f
     ((("fPosInf") ("Lit" ("Float" $f))) (("fNegInf") ("Lit" ("Float" $f))) (("fNaN") ("Lit" ("Float" $f)))
      ($_ (let $n (outside:float $f) (if (== (% $n 1) 0.0) (let* (($m (float:to-int $n)) ($z (outside:z-of $m))) ("Lit" ("Int" $z))) ("Lit" ("Float" $f))))))))
; What a call looks like from the outside: words, and the heads of its operands.
(= (outside:looks ("Nil")) ("Nil"))
(= (outside:looks ("Cons" $h $t)) (let* (($k (outside:look $h)) ($ks (outside:looks $t))) ("Cons" $k $ks)))
(= (outside:look $t) (if (outside:open? $t) $any (outside:look-of $t)))
(= (outside:look-of $t)
   (case $t
     ((("Lit" $x) (outside:word-key $x))
      (("Expr" $xs) (let $ks (outside:look-in $xs) ("Expr" $ks)))
      (("Done" $_ $ys) (let $ks (outside:look-in $ys) ("Expr" $ks)))
      ($_1 $t))))
(= (outside:look-in ("Nil")) ("Nil"))
(= (outside:look-in ("Cons" $h $_)) (let $k (outside:look-head $h) ("Cons" $k $any)))
(= (outside:look-head $h) (if (outside:open? $h) $any (case $h ((("Lit" $x) (outside:word-key $x)) ($_ (outside:new $h))))))
(= (language:isSpace $x) (if (outside:open? $x) (empty) (let $_ (outside:space-of $x) True)))
(= (language:isModule ("Lit" ("Self"))) True)
(= (language:atomOf $s $p) (let* (($sp (outside:space-of $s)) ($k0 (outside:key $p)) ($k (copy_term $k0))) (match $sp (kept $k $a $n) $a)))
(= (language:heldIn $s) (let $sp (outside:space-of $s) (match $sp (kept $k $a $n) $a)))
(= (language:equation $s $ts)
   (let* (($k (outside:looks $ts)) ($sp (outside:space-of $s)))
     (match $sp (kept ("Expr" ("Cons" ("Lit" ("EquationWord")) ("Cons" ("Expr" $k) $_1))) ("Expr" ("Cons" $_2 ("Cons" ("Expr" $ps) ("Cons" $b ("Nil"))))) $n)
       ("equation" $ps $b))))
; The types t of (: b t) and (:< b t) for a b that is the atom, up to the values of
; variables, in the order in which the space got them. Most atoms have none, and that is
; seen without looking into them.
(= (language:declarations $s $a) (outside:types $s ("Lit" ("Typing")) $a))
(= (language:supertypes $s $t) (if (outside:open? $t) ("Nil") (outside:types $s ("Lit" ("Above")) $t)))
(= (outside:types $s $relation $a)
   (let* (($look (outside:look $a)) ($sp (outside:space-of $s)))
     (case (work:once (match $sp (kept ("Expr" ("Cons" $relation ("Cons" $look $_1))) $_2 $_3) some))
       ((Empty ("Nil"))
        ($_ (let* (($key (outside:key $a)) ($all (definition:all (work:live (outside:said $sp $relation $key))))) (outside:in-order $all)))))))
(= (outside:said $sp $relation $key)
   (let $k (copy_term $key)
     (match $sp (kept ("Expr" ("Cons" $relation ("Cons" $k $_4))) ("Expr" ("Cons" $_5 ("Cons" $b ("Cons" $t ("Nil"))))) $n)
       (let* (($now (outside:key $b)) (True (outside:same $key $now))) ($n $t)))))
; The answers of live work come as they are ready, so each has its number.
(= (outside:in-order $xs)
   (case (size-atom $xs)
     ((0 ("Nil"))
      ($_ (let* ((($first $others) (outside:earliest $xs)) (($n $t) $first) ($rest (outside:in-order $others))) ("Cons" $t $rest))))))
(= (outside:earliest $xs)
   (let ($x $more) (decons-atom $xs)
     (case (size-atom $more)
       ((0 ($x ()))
        ($_ (let* ((($y $others) (outside:earliest $more)) (($n $_1) $x) (($m $_2) $y))
              (if (< $n $m) ($x $more) (let $all (cons-atom $x $others) ($y $all)))))))))
(= (language:added $s $a) (let $sp (outside:space-of $s) (let $_ (outside:keep $sp $a) True)))
; remove-atom takes one atom that is this one up to the names of variables.
(= (language:taken $s $a)
   (let* (($sp (outside:space-of $s)) ($key (outside:key $a))
          ($_ (case (work:once (match $sp (kept $k $b $n) (if (=alpha $k $key) (kept $k $b $n) (empty)))) ((Empty ()) ($found (remove-atom $sp $found))))))
     True))
(= (language:freshSpace $none)
   (let* (($n (outside:next spaces)) ($number (repr $n)) ($name (str:concat "GroundingSpace-" $number)) ($s ("Lit" ("Symbol" $name))) ($_ (outside:space-named $s))) $s))

; ---- states ----
(= (language:stateMade $a $t)
   (let* (($n (outside:next states)) ($number (repr $n)) ($name (str:concat "state-" $number)) ($_ (add-atom &outside-states (state $name $a $t))))
     ("Lit" ("Symbol" $name))))
; This is asked of every value, and most are no symbols.
(= (language:stateType ("Lit" ("Symbol" $s))) (match &outside-states (state $s $a $t) $t))
(= (language:stateChanged $s $a) (outside:state-set $s $a))

; ---- sine and the like ----
(= (language:floatOf ($w) $f) (let* (($x (outside:float $f)) ($y (outside:value-at $w $x))) (outside:f-of $y)))

; ---- names, texts and what is printed ----
(= (language:bound ("Lit" ("Symbol" $s)) $value) (let $_ (add-atom &outside-names (name $s $value)) True))
(= (language:sealedExcept $ts $a) (let ($ts2 $a2) (copy_term ($ts $a)) (let True (outside:same $ts $ts2) $a2)))
; println! prints a text without its quotes, and trace! with them. Relay's trace! puts
; quotes around a text, and none around a symbol.
(= (language:printed $x) (let* (($s (outside:shown $x)) ($_ (println! $s))) True))
(= (language:traced $x) (let* (($s (outside:text $x)) ($w (str:string->symbol $s))) (trace! $w True)))
(= (language:spelled $word) (let (some $text) (outside:word-of $word) $text))
(= (language:saying $word $t)
   (let* (((some $text) (outside:word-of $word)) ($more (outside:text $t)) ($s (str:concat $text $more))) ("Lit" ("Symbol" $s))))
(= (language:textParse ("Lit" ("Str" $s))) (outside:parsed $s))
(= (language:inOrder $xs) (let* (($texts (outside:strings $xs)) ($sorted (sequence:sort $texts))) (outside:text-terms $sorted)))
(= (outside:strings ("Nil")) ())
(= (outside:strings ("Cons" ("Lit" ("Str" $s)) $rest)) (let $more (outside:strings $rest) (cons-atom $s $more)))
(= (outside:text-terms $texts)
   (case (size-atom $texts) ((0 ("Nil")) ($_ (let* ((($h $t) (decons-atom $texts)) ($rest (outside:text-terms $t))) ("Cons" ("Lit" ("Str" $h)) $rest))))))
; What a test says. An open answer has the same number in all four lists.
(= (language:report $expected $got $missed $excessive)
   (let* ((($es $gs $ms $xs) (copy_term ($expected $got $missed $excessive))) ($n (outside:all-numbered $es 1)) ($_ (outside:all-numbered $gs $n))
          ($e (outside:joined ", " $es)) ($g (outside:joined ", " $gs)) ($m (outside:joined ", " $ms)) ($x (outside:joined ", " $xs))
          ($more (if (== $m "") "" (str:concat "\nMissed results: " $m))) ($most (if (== $x "") "" (str:concat "\nExcessive results: " $x)))
          ($s (str:join "" ("\nExpected: [" $e "]\nGot: [" $g "]" $more $most))))
     ("Lit" ("Str" $s))))

; ---- a program, atom by atom ----
(= (outside:atom $text) (if (outside:halted?) () (let $a (outside:read $text) (outside:keep &outside-self $a))))
(= (outside:values $text) (let $a (outside:read $text) (definition:all (work:live (language:as-normal ("Lit" ("Self")) $a ("Lit" ("Undefined")))))))
(= (outside:answers $text) (let $values (outside:values $text) (outside:each-text $values)))
(= (outside:each-text $xs)
   (case (size-atom $xs) ((0 ()) ($_ (let* ((($h $t) (decons-atom $xs)) ($first (outside:text $h)) ($rest (outside:each-text $t))) (cons-atom $first $rest))))))
; HE does not say that there was nothing to say.
(= (outside:ask $text)
   (if (outside:halted?) ()
       (let* (($values (outside:values $text)) ($texts (outside:each-text $values))
              ($_ (if (outside:only-units? $texts) () (let* (($all (str:join ", " $texts)) ($s (str:join "" ("[" $all "]")))) (println! $s)))))
         (if (outside:any-error? $values) (outside:halt) ()))))
(= (outside:only-units? $texts)
   (case (size-atom $texts) ((0 True) ($_ (let ($h $t) (decons-atom $texts) (if (== $h "()") (outside:only-units? $t) False))))))
(= (outside:any-error? $xs)
   (case (size-atom $xs)
     ((0 False)
      ($_ (let ($h $t) (decons-atom $xs)
            (case (work:once (language:isError-normal $h)) ((Empty (outside:any-error? $t)) ($_1 True))))))))
