; What a live run in Relay answers for the open judgments of langdef/basis/PeTTa.module that
; only PeTTa asks. The others are in outside_in_relay.metta, which comes before this file. The
; same for a run in PeTTa is outside.metta.
;
; (outside:hold A) puts the atom A, a term of the definition, into the space of the program.
; (outside:ask (work:live QUESTION)) finds the answers to a question of the definition, and
; (outside:end) prints those of all questions, as PeTTa does at the end of a program. An
; error that nothing catches ends the program, and then it prints that error and no answer.
;
; An error of PeTTa is an error of Relay here: it ends the work that has asked, which has
; given what came before it, and nothing else has to know of it.

!(bind! &outside-answers (new-space))
!(bind! &outside-before (new-space))
!(add-atom &outside-spaces (space "&self" &outside-self))

; ---- terms as text ----
(= (outside:parts ("Partial" $f $gs)) ("Cons" $f $gs))
(= (outside:parts ("Guarded" $f $rs)) ("Cons" $f ("Nil")))
(= (outside:text-of ("Partial" $f $gs)) (let* (($s (outside:text-of $f)) ($ss (outside:text-of-list $gs))) (str:join "" ("(partial " $s " " $ss ")"))))
(= (outside:text-of ("Guarded" $f $rs)) (outside:text-of $f))
(= (outside:text-of ("Closure" $name $n $lam)) $name)
(= (outside:text-of ("True")) "true")
(= (outside:text-of ("False")) "false")
(= (outside:name-shown $s) $s)
(= (outside:word-shown $c) (case (outside:word-of $c) (((some $w) $w) ($_ (repr $c)))))
(= (outside:quoted $s)
   (let* (($a (str:split "\\" $s)) ($b (str:join "\\\\" $a)) ($c (str:split "\"" $b)) ($d (str:join "\\\"" $c))) (str:join "" ("\"" $d "\""))))
(= (outside:no-number) "nan")
(= (outside:left-out) "")
(= (outside:variable-shown $n) (let* (($k (- $n 1)) ($s (repr $k))) (str:concat "$V" $s)))
; As SWI-Prolog does it: all digits, unless there are more than three zeros between them and
; the point.
(= (outside:float-shown $digits $point)
   (let $n (str:char-length $digits)
     (if (and (> $point -4) (or (<= $point 0) (<= (- $point $n) 3))) (outside:with-all-digits $digits $point)
         (let* (($first (str:char-slice $digits 0 1)) ($others (str:char-slice $digits 1 $n)) ($more (if (== $others "") "0" $others)) ($k (- $point 1)) ($exponent (outside:exponent $k)))
           (str:join "" ($first "." $more "e" $exponent))))))
(= (outside:exponent $k)
   (let* (($size (if (< $k 0) (- 0 $k) $k)) ($s (repr $size)) ($digits (if (< $size 10) (str:concat "0" $s) $s))) (str:concat (if (< $k 0) "-" "+") $digits)))

; ---- errors ----
; (definition:raised X) ends the work that asks for it with an error, see
; petta/relay_definitions.metta, and this is the X of it.
(= (outside:cause $e) (case $e (((Error (add-atom $x ()) ExpectedKnowledgeSpace) (outside:cause $x)) ($_ $e))))
; What this file does not answer, by its name.
(= (outside:refused $what) (definition:raised (refused $what)))
; In a call that is quiet an error takes away the answer that it happens in.
(= (language:stop $e) (if (== (outside:manner) quiet) (empty) (definition:raised (stopped $e))))
(= (outside:manner) (case (work:once (match &outside-marks (manner $m) $m)) ((Empty loud) ($m $m))))
(= (outside:manner-is $now) (let* (($m (outside:manner)) ($_ (remove-atom &outside-marks (manner $m)))) (add-atom &outside-marks (manner $now))))
; The answers of WORK one after the other as (got X), and (ended E) if an error E ends it.
; MANNER is for what happens in the work, and not for what follows an answer.
(= (outside:each $manner $work)
   (let* (($before (outside:manner)) ($_ (outside:manner-is $manner)) ((Page $xs $end) (take $work 1)) ($_2 (outside:manner-is $before)))
     (case (size-atom $xs)
       ((0 (outside:after $manner $work $end))
        ($_1 (let ($x $none) (decons-atom $xs) (superpose ((got $x) (outside:after $manner $work $end)))))))))
(= (outside:after $manner $work $end)
   (case $end
     ((complete (let $_ (work:cancel $work) (empty)))
      ((fault $e) (let $_ (work:cancel $work) (ended $e)))
      (waiting (definition:waits $never))
      ($_ (outside:each $manner $work)))))
(= (outside:first-answers-first $work) (let $_ (work:schedule $work dfs) $work))
; What a call finds for the variables of its operands comes with the answer.
(= (language:attempted $t)
   (let* (($live (work:live (let $v (language:value-normal $t) (found $t $v)))) ($work (outside:first-answers-first $live)))
     (case (outside:each loud $work)
       (((got (found $t2 $v)) (let True (outside:same $t $t2) ("Answered" $v)))
        ((ended $e) (case (outside:cause $e) (((stopped $wrong) ("Stopped" $wrong)) ($other (definition:raised $other)))))))))
; A variable without a value is no function: the call stays as it is.
(= (language:quietly $f $us)
   (if (outside:open? $f) ("Expr" ("Cons" $f $us))
       (if (outside:too-many? $f $us) (language:excess $f $us)
           (let* (($live (work:live (let $v (language:apply-normal $f $us) (found $f $us $v)))) ($work (outside:first-answers-first $live)))
             (case (outside:each quiet $work)
               (((got (found $f2 $us2 $v)) (let True (outside:same ($f $us) ($f2 $us2)) $v))
                ((ended $e) (definition:raised $e))))))))
; Whether F takes operands, and never as many as these.
(= (outside:too-many? $f $us)
   (let $takes (outside:takes $f) (if (== $takes ()) False (let* (($got (outside:how-many $us)) ($most (outside:last $takes))) (< $most $got)))))
; The numbers of operands that F takes, the smallest first.
(= (outside:takes $f) (let $all (definition:all (work:live (let $n (language:arity-normal $f) (outside:arity $n)))) (sequence:sort $all)))
(= (outside:arity ("NoMore")) 0)
(= (outside:arity ("Operand" $n)) (let $k (outside:arity $n) (+ $k 1)))
(= (outside:how-many ("Nil")) 0)
(= (outside:how-many ("Cons" $_ $xs)) (let $k (outside:how-many $xs) (+ $k 1)))
(= (outside:last $xs) (let ($x $more) (decons-atom $xs) (if (== $more ()) $x (outside:last $more))))
(= (language:excess $f $us)
   (let* (($name (outside:function-named $f)) ($takes (outside:takes $f)) ($all (outside:terms $takes)) ($got (outside:how-many $us)) ($z (outside:term $got))
          ($arities (outside:expr (("Lit" ("Symbol" "function_input_arities")) $name ("Expr" $all)))) ($domain (outside:expr (("Lit" ("Symbol" "domain_error")) $arities $z))))
     (outside:stopped-by $domain ("Lit" ("Symbol" "none")))))
(= (outside:function-named $f)
   (case $f ((("Closure" $name $n $lam) ("Lit" ("Symbol" $name))) (("Guarded" $g $rs) (outside:function-named $g)) ($_ $f))))
(= (outside:expr $xs) (let $ts (outside:term-list $xs) ("Expr" $ts)))
(= (outside:stopped-by $what $context) (let $e (outside:expr (("Lit" ("Symbol" "Error")) $what $context)) (language:stop $e)))
(= (outside:no-value-yet) (outside:stopped-by ("Lit" ("Symbol" "instantiation_error")) $any))
(= (outside:no-atom $x)
   (let* (($what (outside:expr (("Lit" ("Symbol" "type_error")) ("Lit" ("Symbol" "atom")) $x))) ($context (outside:read "(context (: system (/ =.. 2)) $any)"))) (outside:stopped-by $what $context)))

(= (language:errSym ($tag))
   (case $tag
     (("TagError" (outside:symbol "Error")) ("TagContext" (outside:symbol "context")) ("TagColon" (outside:symbol ":")) ("TagSystem" (outside:symbol "system"))
      ("TagTypeError" (outside:symbol "type_error")) ("TagEvalError" (outside:symbol "evaluation_error")) ("TagExistError" (outside:symbol "existence_error"))
      ("TagEvaluable" (outside:symbol "evaluable")) ("TagInteger" (outside:symbol "integer")) ("TagList" (outside:symbol "list")) ("TagAtom" (outside:symbol "atom"))
      ("TagVariable" (outside:symbol "variable")) ("TagZeroDiv" (outside:symbol "zero_divisor")) ("TagUndefined" (outside:symbol "undefined")) ("TagSlash" (outside:symbol "/"))
      ("TagMod" (outside:symbol "mod")) ("TagPow" (outside:symbol "**")) ("TagNumMin" (outside:symbol "num_min")) ("TagNumMax" (outside:symbol "num_max"))
      ("TagNbGetval" (outside:symbol "nb_getval")) ("TagNbSetval" (outside:symbol "nb_setval")) ("TagFloatOvf" (outside:symbol "float_overflow")))))

; ---- spaces ----
; Any symbol names a space, and one that nobody has made begins with its first atom.
(= (outside:key $a) $a)
(= (outside:names? $x)
   (case $x
     ((("True") True) (("False") True) (("Expr" $xs) (== $xs ("Nil"))) (("Lit" $v) (outside:names-in? $v)) ($_ False))))
(= (outside:names-in? $v) (case $v ((("Int" $_) False) (("Float" $_1) False) (("Str" $_2) False) ($_3 True))))
(= (outside:space-there $name) (case (work:once (outside:space-of $name)) ((Empty (outside:space-named $name)) ($sp $sp))))
(= (language:holds $s)
   (if (outside:open? $s) (empty)
       (if (outside:names? $s) (let $sp (outside:space-of $s) (match $sp (kept $k $a $n) $a)) (outside:no-atom $s))))
(= (language:added $s $a)
   (if (outside:open? $a) (outside:no-value-yet) (let* (($sp (outside:space-there $s)) ($_ (outside:keep $sp $a))) True)))
(= (language:addedNodup $s $a)
   (if (outside:open? $a) (outside:no-value-yet)
       (let* (($sp (outside:space-there $s)) ($_ (case (work:once (match $sp (kept $k $b $n) (if (=alpha $a $b) there (empty)))) ((Empty (outside:keep $sp $a)) (there ()))))) True)))
; All atoms that can be this one go. What is compared can get values, so an atom goes by its number.
(= (language:removed $s $a)
   (if (or (outside:open? $a) (outside:head-open? $s $a)) (outside:no-value-yet)
       (case (work:once (outside:space-of $s))
         ((Empty ("False"))
          ($sp (let* (($k (copy_term $a)) ($ns (definition:all (work:live (match $sp (kept $k $b $n) $n)))) ($_ (outside:without $sp $ns))) (if (== $ns ()) ("False") ("True"))))))))
(= (outside:without $sp $ns)
   (if (== $ns ()) ()
       (let* ((($n $more) (decons-atom $ns)) ($_ (work:once (match $sp (kept $k $b $n) (remove-atom $sp (kept $k $b $n)))))) (outside:without $sp $more))))
(= (outside:head-open? $s $a)
   (if (== $s ("Lit" ("Symbol" "&self")))
       (case $a ((("Expr" ("Cons" ("Lit" ("Unify")) ("Cons" $h ("Cons" $b ("Nil"))))) (outside:open? $h)) ($_ False))) False))
(= (language:freshSpace $kinds)
   (case $kinds
     ((("Nil") (let* (($n (outside:next spaces)) ($number (repr $n)) ($name (str:join "" ("&space(" $number ")"))))
         (if (== (case (work:once (match &outside-spaces (space $name $sp) there)) ((Empty no) ($_ there))) there) (language:freshSpace $kinds)
             (let* (($s ("Lit" ("Symbol" $name))) ($_1 (outside:space-named $s))) $s))))
      ($_2 (outside:refused "a space of a type of its own")))))
(= (outside:atoms $sp) (definition:all (work:live (match $sp (kept $k $a $n) (kept $k $a $n)))))
(= (language:spaceLen $s) (let* (($sp (outside:space-of $s)) ($all (outside:atoms $sp)) ($n (size-atom $all))) (outside:z-of $n)))
(= (language:spaceCleared $s) (case (work:once (outside:space-of $s)) ((Empty True) ($sp (let $_ (outside:clear $sp) True)))))
(= (outside:clear $sp) (let $all (outside:atoms $sp) (outside:each-gone $sp $all)))
(= (outside:each-gone $sp $atoms) (if (== $atoms ()) () (let* ((($a $more) (decons-atom $atoms)) ($_ (remove-atom $sp $a))) (outside:each-gone $sp $more))))
(= (outside:each-there $sp $atoms) (if (== $atoms ()) () (let* ((($a $more) (decons-atom $atoms)) ($_ (add-atom $sp $a))) (outside:each-there $sp $more))))
(= (language:isSpaceRef $x) (if (outside:open? $x) (empty) (case $x ((("Lit" ("Symbol" $s)) (if (str:starts-with $s "&") True (empty))) ($_ (empty))))))
(= (language:spaceUnion $a $b) (outside:refused "space-union"))
(= (language:spaceIntersection $a $b) (outside:refused "space-intersection"))
(= (language:spaceMapShape $s) (outside:refused "space:map:shape"))
(= (language:seqPop $k $s) (outside:refused "a space of a type of its own"))
(= (language:seqPeek $k $s) (outside:refused "a space of a type of its own"))
(= (language:seqGet $k $s $z) (outside:refused "a space of a type of its own"))
(= (language:seqTruncate $k $s $z) (outside:refused "a space of a type of its own"))

; ---- transactions ----
; What all spaces hold is kept from the beginning to the end. States keep their new values.
(= (language:txOpened $none)
   (let* (($n (outside:next transactions)) ($_ (definition:all (work:live (match &outside-spaces (space $name $sp) (let $all (outside:atoms $sp) (add-atom &outside-before (before $n $name $all)))))))) $n))
(= (language:txCommitted $n)
   (let $_ (definition:all (work:live (match &outside-before (before $n $name $all) (remove-atom &outside-before (before $n $name $all))))) True))
(= (language:txAborted $n)
   (let* (($_ (definition:all (work:live (match &outside-spaces (space $name $sp) (outside:as-before $n $name $sp)))))) (language:txCommitted $n)))
(= (outside:as-before $n $name $sp)
   (let $_ (outside:clear $sp)
     (case (work:once (match &outside-before (before $n $name $all) (all $all)))
       ((Empty (remove-atom &outside-spaces (space $name $sp))) ((all $all) (outside:each-there $sp $all))))))

; ---- states ----
(= (language:stateChanged $s $a) (if (outside:open? $s) (empty) (if (outside:names? $s) (outside:state-set $s $a) (empty))))
(= (language:isNewStateSym $x) (if (== $x ("Lit" ("Symbol" "new-state"))) True (empty)))

; ---- variables ----
(= (language:clpIsUnknown $x) (language:isUnknown $x))
(= (language:alphaMatch $p $x)
   (if (and (outside:open? $p) (not (outside:open? $x))) (empty) (let True (outside:same $p $x) True)))
(= (language:canUnify $a $b) (let ($c $d) (copy_term ($a $b)) (let True (outside:same $c $d) True)))
(= (language:copiedTerm $x) (copy_term $x))
(= (language:clpBin $op $a $b) (outside:refused "constraints on integers"))

; ---- functions without a name, programs from data ----
(= (language:made $none) (let* (($n (outside:next functions)) ($s (repr $n))) (str:concat "lambda_" $s)))
(= (language:program $u)
   (if (outside:open? $u) ("Quote" $u)
       (case $u
         ((("Partial" $f $gs) ("Quote" $u))
          (("Guarded" $f $rs) ("Quote" $u))
          (("Expr" ("Cons" $h $ts)) (outside:program-of $h $ts))
          ($_ $u)))))
(= (outside:program-of $h $ts)
   (if (== $h ("Lit" ("Symbol" "quote"))) (let ("Cons" $x ("Nil")) $ts ("Quote" $x))
       (if (outside:form? $h) (outside:refused "eval of a form with a syntax of its own")
           (let* (($p (language:program $h)) ($ps (outside:programs $ts))) ("Expr" ("Cons" $p $ps))))))
(= (outside:programs ("Nil")) ("Nil"))
(= (outside:programs ("Cons" $t $ts)) (let* (($p (language:program $t)) ($ps (outside:programs $ts))) ("Cons" $p $ps)))
(= (outside:form? $h)
   (if (outside:open? $h) False
       (case $h ((("Lit" ("Symbol" $s))
          (is-member $s ("if" "let" "let*" "chain" "case" "switch" "match" "add-atom" "add-atoms" "add-atom-nodup" "remove-atom" "superpose" "collapse" "once" "empty"
                         "progn" "prog1" "eval" "transaction" "catch" "foldall" "forall" "hyperpose" "with_mutex" "sealed" "|->" "unique" "union" "intersection"
                         "subtraction" "alpha-unique" "trace!" "unify" "map-atom" "filter-atom" "foldl-atom" "evalc" "eval-in" "get-type-space" "collect" "reify" "select")))
         ($_ False)))))

; What is evaluated in another space has only the equations of that space.
(= (language:evalInSpace $s $u)
   (if (== $s ("Lit" ("Symbol" "&self"))) (let $p (language:program-normal $u) (language:value-normal $p))
       (case (work:once (outside:space-of $s)) ((Empty $u) ($sp (outside:refused "a program in a space of its own"))))))

; ---- the first answers ----
(= (language:selectBounded $z $t)
   (let* (($n (outside:integer $z)) ($live (work:live (language:value-normal $t))) ($work (outside:first-answers-first $live)) ($xs (outside:first $n $work))) (outside:term-list $xs)))
(= (outside:first $n $work)
   (let (Page $xs $end) (take $work $n)
     (case $end
       (((fault $e) (definition:raised $e)) (waiting (definition:waits $never)) (complete $xs)
        ($_ (let* (($m (size-atom $xs)) ($left (- $n $m))) (if (> $left 0) (let $more (outside:first $left $work) (union-atom $xs $more)) (let $_1 (work:cancel $work) $xs))))))))
(= (language:selectBadBound $n $t)
   (let $call (outside:expr (("Lit" ("Symbol" "select")) $n $t)) (outside:expr (("Lit" ("Symbol" "Error")) $call ("Lit" ("Symbol" "UnsignedIntegerIsExpected"))))))

; ---- types ----
; The types t of all (: a t) in a space, each once, where a can be X.
(= (language:declared $x) (language:declaredIn ("Lit" ("Symbol" "&self")) $x))
(= (language:declaredIn $s $x)
   (let* (($sp (outside:space-of $s))
          ($all (definition:all (work:live (match $sp (kept ("Expr" ("Cons" ("Lit" ("Symbol" ":")) ("Cons" $b ("Cons" $t ("Nil"))))) $_ $_1) ($b $t)))))
          ($each (outside:once-each $all ())) (($b1 $t1) (superpose $each)) (True (outside:same $x $b1)))
     $t1))
(= (outside:once-each $xs $seen)
   (if (== $xs ()) ()
       (let ($x $more) (decons-atom $xs)
         (if (is-member $x $seen) (outside:once-each $more $seen) (let* (($now (cons-atom $x $seen)) ($rest (outside:once-each $more $now))) (cons-atom $x $rest))))))
(= (language:registered $x)
   (case $x
     ((("Lit" ("Symbol" $s)) (if (is-member $s ("let" "let*" "match" "add-atom" "remove-atom" "eval" "superpose" "empty" "bind!" "import!" "transfer!")) True (empty)))
      ($_ (empty)))))

; ---- order and texts ----
(= (language:nameLess $a $b) (if (== (str:compare $a $b) -1) True (empty)))
(= (language:boolName $b) (outside:text-of $b))
(= (language:valName $v) (case $v ((("Str" $s) $s) ($_ (outside:word-shown $v)))))
(= (language:termRepra $x) (outside:refused "repra"))
(= (language:textConcat $a $b) (let* (($s (outside:shown $a)) ($t (outside:shown $b))) (str:concat $s $t)))
(= (language:textChars $a) (let* (($s (outside:shown $a)) ($cs (str:codepoints $s))) (outside:symbols $cs)))
(= (outside:symbols $texts)
   (case (size-atom $texts) ((0 ("Nil")) ($_ (let* ((($h $t) (decons-atom $texts)) ($rest (outside:symbols $t))) ("Cons" ("Lit" ("Symbol" $h)) $rest))))))
(= (language:textParse $a) (let $s (outside:shown $a) (outside:parsed $s)))

; ---- floats ----
(= (language:mathConst $name)
   (case $name
     (("pi" (outside:f-of 3.141592653589793)) ("e" (outside:f-of 2.718281828459045)) ("epsilon" (let $x (pow-math 2.0 -52) (outside:f-of $x)))
      ("inf" ("fPosInf")) ("-inf" ("fNegInf")) ("nan" ("fNaN")) ($_ (empty)))))
(= (language:fUnaryMath ($w) $f) (let* (($x (outside:float $f)) ($y (outside:value-at $w $x))) (outside:result-of $y)))
(= (outside:result-of $y) (let $f (outside:f-of $y) (case $f ((("fNaN") ("FMathUndef")) (("fPosInf") ("FMathOverflow")) (("fNegInf") ("FMathOverflow")) ($_ ("FMathOk" $f))))))
; The logarithm of B to the base A.
(= (language:fLogMath $a $b)
   (let* (($x (outside:float $a)) ($y (outside:float $b)) ($p (float:log $x)) ($q (float:log $y)) ($more (outside:result-of $q)))
     (case (outside:result-of $p)
       ((("FMathOk" $f) (case $more ((("FMathOk" $g) (if (== $p 0.0) (if (== $q 0.0) ("FMathUndef") ("FMathZeroDiv")) (outside:result-of (/ $q $p)))) ($wrong $wrong))))
        ($wrong1 $wrong1)))))

; ---- what is printed, and tests ----
(= (language:printed $x) (let* (($s (outside:text $x)) ($_ (println! $s))) True))
; A test that fails ends the program. The definition leaves the order open in which
; `collapse` has the answers, so a test passes too if the parts are the right ones in
; another order. Then the run says so.
(= (language:tested $got $expected)
   (if (=alpha $got $expected) (outside:passed $got $expected)
       (let* (($these (outside:in-any-order $got)) ($those (outside:in-any-order $expected)))
         (if (== $these $those) (let $_ (println! "(outside:another-order)") (outside:passed $expected $expected))
             (let* (($a (outside:text $got)) ($b (outside:text $expected)) ($s (str:join "" ("is " $a ", should " $b ". ❌ "))) ($_1 (println! $s))) (definition:raised failed))))))
(= (outside:passed $got $expected) (let* (($a (outside:text $got)) ($b (outside:text $expected)) ($s (str:join "" ("is " $a ", should " $b ". ✅ "))) ($_ (println! $s))) True))
(= (outside:in-any-order $t)
   (if (outside:open? $t) "$"
       (case $t ((("Expr" $xs) (let* (($texts (outside:each-in-any-order $xs)) ($sorted (sequence:sort $texts)) ($s (str:join " " $sorted))) (str:join "" ("(" $s ")")))) ($_ (outside:text $t))))))
(= (outside:each-in-any-order ("Nil")) ())
(= (outside:each-in-any-order ("Cons" $x $xs)) (let* (($s (outside:in-any-order $x)) ($more (outside:each-in-any-order $xs))) (cons-atom $s $more)))
(= (language:asserted $x)
   (if (== $x ("True")) True (let* (($a (outside:text $x)) ($s (str:concat "Assertion failed: " $a)) ($_ (println! $s))) (definition:raised failed))))

; ---- the host ----
(= (language:hashTerm1 $x) (outside:refused "term_hash"))
(= (language:hashTerm3 $x $d $r) (outside:refused "term_hash"))
(= (language:argvAt $z) (outside:refused "argv"))
(= (language:time $none) (outside:refused "current-time"))
(= (language:formattedTime $s) (outside:refused "format-time"))
(= (language:rngHandle $h) (if (== $h ("Lit" ("Symbol" "&rng"))) True (empty)))
(= (language:randIntBetween $a $b) (outside:refused "random numbers"))
(= (language:randFloatBetween $a $b) (outside:refused "random numbers"))

; ---- a program ----
(= (outside:hold $a) (outside:keep &outside-self $a))
(= (outside:ask $work)
   (if (outside:halted?) ()
       (let* (($_ (work:schedule $work dfs)) ($end (outside:taken $work)))
         (case $end
           ((complete ())
            ((fault $e) (let $_1 (outside:halt) (outside:said (outside:cause $e))))
            ($_2 (let $_3 (outside:halt) (println! "(outside:refused \"a variable that gets no value\")"))))))))
(= (outside:taken $work)
   (let* (((Page $xs $end) (take $work 1000)) ($_ (outside:each-kept $xs)))
     (case $end ((more (outside:taken $work)) ($_1 $end)))))
(= (outside:each-kept $xs)
   (if (== $xs ()) () (let* ((($x $more) (decons-atom $xs)) ($s (outside:text $x)) ($n (outside:next answers)) ($_ (add-atom &outside-answers (answer $n $s)))) (outside:each-kept $more))))
(= (outside:said $cause)
   (case $cause
     ((failed ())
      ((stopped $e) (let* (($s (outside:text $e)) ($t (str:join "" ("(outside:stopped " $s ")")))) (println! $t)))
      ((refused $what) (let* (($q (repr $what)) ($t (str:join "" ("(outside:refused " $q ")")))) (println! $t)))
      ($e1 (println! (outside:stopped $e1))))))
(= (outside:end) (if (outside:halted?) () (outside:each-said 1)))
(= (outside:each-said $n)
   (case (work:once (match &outside-answers (answer $n $s) $s)) ((Empty ()) ($s (let* (($_ (println! $s)) ($k (+ $n 1))) (outside:each-said $k))))))
; What stands before the questions: (bind! NAME (new-space)), and (bind! NAME (new-state A)).
(= (outside:bind-space $name) (if (outside:halted?) () (outside:space-there $name)))
(= (outside:bind-state $name $work)
   (if (outside:halted?) ()
       (let* (($_ (work:schedule $work dfs)) ((Page $xs $end) (take $work 1)))
         (case $xs ((($a) (let* (($_1 (outside:state-set $name $a)) ($n (outside:next answers))) (add-atom &outside-answers (answer $n "true")))) ($_2 ()))))))
