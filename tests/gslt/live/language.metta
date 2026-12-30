; Calls of a program that is in a space, by the definition of its language. In the
; language Exchanged, if takes its second branch for True.
!(import! &self "../../../lib/gslt/petta/live.metta")
!(let $definition (gslt:definition-of "tests/gslt/petta/Programs.module" "Small" LNil) (live:language small $definition))
!(let $definition (gslt:definition-of "tests/gslt/petta/Programs.module" "Exchanged" LNil) (live:language exchanged $definition))
(= (sorted $answers) (let $texts (collapse (let $answer (superpose $answers) (repr $answer))) (sort-strings $texts)))
(: values (-> Atom Atom Atom %Undefined%))
(= (values $space $language $question) (let $all (collapse (live:answers $space $language $question)) (sorted $all)))
(: ask (-> Atom %Undefined%))
(= (ask $question) (let* (($small (values &k small $question)) ($exchanged (values &k exchanged $question))) (println! ($question $small $exchanged))))

; ---- from a file and from a space ----
(= (program) "(= (len Nil) 0)
(= (len (Cons $x $xs)) (+ 1 (len $xs)))
(= (choose $a) (if (< $a 3) small large))
(= (coin) (superpose (heads tails)))
(= (twice $f $x) ($f ($f $x)))
(= (inc $x) (+ $x 1))")
!(bind! &k (new-space))
!(bind! &file (new-space))
(= (add-all $atoms) (if (== $atoms ()) added (let* ((($atom $more) (decons-atom $atoms)) ($_ (add-atom &k $atom))) (add-all $more))))
!(let $atoms (parse (str:join "" ("(" (program) ")"))) (println! (atoms (add-all $atoms))))
!(let* (($definition (gslt:definition-of "tests/gslt/petta/Programs.module" "Exchanged" LNil)) ($done (gslt:define &file (gslt:unfolded-program $definition (program))))) (println! (file $done)))
(: both (-> Atom %Undefined%))
(= (both $question) (let* (($a (sorted (collapse (metta $question %Undefined% &file)))) ($b (values &k exchanged $question))) (println! ((if (== $a $b) the-same DIFFERENT) $question $a $b))))
!(both (len (Cons 1 (Cons 2 Nil))))
!(both (choose 1))
!(both (coin))
!(both (twice inc 5))

; ---- calls and other questions ----
!(ask (len (Cons a (Cons "b" Nil))))
!(ask (choose (len Nil)))
!(ask (if (< 1 2) (coin) (len Nil)))
!(ask (inc (len (Cons 1 Nil))))
!(ask (Cons 1 Nil))
!(ask (inc 1.5))

; ---- a change, and what it does not touch ----
!(add-atom &k (= (choose 1) one))
!(ask (choose 1))
!(add-atom &k (= (unused $x) (not-defined $x)))
!(add-atom &k (seen 1))
!(ask (choose 1))
!(remove-atom &k (= (choose 1) one))
!(ask (choose 1))
; A word that was data becomes a function.
!(ask (twice wrap 5))
!(add-atom &k (= (wrap $x) (in $x)))
!(ask (twice wrap 5))
!(ask (len (Cons (wrap 1) Nil)))

; ---- names that the program reads ----
!(add-atom &k (= (dispatch $x) (match &k (handler $h) ($h $x))))
!(add-atom &k (handler inc))
!(ask (dispatch 5))
!(add-atom &k (= (fancy $x) (* $x 100)))
!(ask (dispatch 5))
!(add-atom &k (handler fancy))
!(ask (dispatch 5))
!(add-atom &k (= (by-name $text $x) (let $f (parse $text) ($f $x))))
!(ask (by-name "inc" 5))

; ---- a program that changes the space ----
; A call is answered by the program as it was when it was asked. So a change of its own
; equations while it runs would not be seen, and is refused. Data can change.
!(add-atom &k (= (color) red))
!(add-atom &k (= (paint $c) (let $_ (add-atom &k (= (color) $c)) (color))))
!(add-atom &k (= (note $x) (let $_ (add-atom &k (noted $x)) (match &k (noted $y) $y))))
!(add-atom &k (= (put $space $x) (add-atom $space $x)))
!(ask (color))
!(ask (paint blue))
!(ask (color))
!(ask (note first))
!(ask (put &k (= (color) blue)))
!(add-atom &k (=e colour color))
!(ask (color))
!(ask (inc 1))

; ---- the main space ----
(= (area (Square $a)) (* $a $a))
(= (area (Pair $a $b)) (+ (area $a) (area $b)))
(= (larger $a $b) (if (< (area $a) (area $b)) $b $a))
!(let $all (values &self small (area (Pair (Square 2) (Square 3)))) (println! (area-of-both $all)))
!(let* (($a (values &self small (larger (Square 2) (Square 3)))) ($b (values &self exchanged (larger (Square 2) (Square 3))))) (println! (the-larger-one $a $b)))
!(let $all (values &self nobody (area (Square 2))) (println! (no-language $all)))
