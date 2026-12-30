; An unfolded program in the words of PeTTa.
;
; Values get the form that PeTTa has for them: 5 for the integer with these
; digits, plus for a name, (plus $a $b) for data, True. No two values get the
; same form. Data is no call as long as the space where the program is defined
; has no function plus: gslt:define asks for that. If the program or the host
; has one, or if only a run knows the word, it is data under quote. A partial
; call is what the call with these operands gives. Then come three laws of PeTTa: a case that asks for True and takes
; everything else in its other branch is an if, a let whose variable is used once
; and is what comes next can go to that place, and names are free.

; ---- values ----
; What has no form here is (gslt:bad REASON DETAIL) in its place. (As USE
; FUNCTIONS WORDS RUNS) says how the term is used, and has the functions of the
; program and the definition, the words of its constants, and the language that
; runs it, petta or relay. A use is value,
; quoted inside of quote, pattern, input in the head of an equation, atom in the
; pattern of a match, or printed. In a pattern a variable below a constructor that
; leaves no trace would match too much.
(= (host:use (As $use $functions $words $runs) $other) (As $other $functions $words $runs))
(= (host:used? (As $use $functions $words $runs) $asked) (== $use $asked))
(= (host:runs? (As $use $functions $words $runs) $asked) (== $runs $asked))

(= (host:term $as $term)
   (case $term
     (((form (LCons (token $head) $fields))
       (case (Said $head $fields)
         (((Said "\"True\"" LNil) (token (if (host:used? $as printed) "true" "True")))
          ((Said "\"False\"" LNil) (token (if (host:used? $as printed) "false" "False")))
          ((Said "\"Lit\"" (LCons $literal LNil)) (host:literal $as $literal))
          ((Said "\"Expr\"" (LCons $list LNil)) (host:expression $as $list))
          ((Said "\"Partial\"" (LCons $function (LCons $given LNil)))
           (let $name (host:term $as $function)
             (host:partial $as $name (case $name (((token $word) (host:elements-by $as (host:kinds-for $as $word (gslt:length (program:items $given))) $given)) ($_4 (host:elements $as $given)))))))
          ((Said "@lambda" (LCons (token $at) (LCons (form $parameters) (LCons (Run $tree) LNil))))
           (if (host:used? $as value) (host:lambda $as $at $parameters $tree) (gslt:bad "PeTTa has no form for a lambda inside of data or a pattern" $parameters)))
          ((Said "@atom" (LCons $atom LNil)) (petta:form1 "@atom" (host:term (host:use $as atom) $atom)))
          ((Said "@atom" $atoms) (petta:form1 "@atom" (form (LCons (token ",") (host:terms (host:use $as atom) $atoms)))))
          ((Said "@atoms" (LCons $space LNil)) (petta:form1 "get-atoms" (host:term $as $space)))
          ((Said "@add-atom" (LCons $space2 (LCons $atom2 LNil))) (petta:form2 "add-atom" (host:term $as $space2) (host:term (host:use $as quoted) $atom2)))
          ((Said "@remove-atom" (LCons $space3 (LCons $atom3 LNil))) (petta:form2 "remove-atom" (host:term $as $space3) (host:term (host:use $as quoted) $atom3)))
          ((Said "@number?" (LCons $value2 LNil)) (host:number? (host:term $as $value2)))
          ; For Relay, see relay:kind-test.
          ((Said "@kind?" (LCons (token $kind) (LCons $value3 LNil))) (petta:form1 (gslt:format "petta-{}?" $kind) (host:term $as $value3)))
          ((Said "@written" (LCons $data2 LNil)) (petta:form1 "@written" (host:term (host:use $as quoted) $data2)))
          ((Said "@list" (LCons $held LNil)) (host:term $as $held))
          ((Said "@quiet" (LCons $function8 (LCons $given8 LNil))) (form (LCons (token "@quiet") (LCons (host:term $as $function8) (host:terms $as (program:items $given8))))))
          ((Said "@called" (LCons (token $function7) (LCons $given7 LNil)))
           (let $items7 (program:items $given7)
             (form (LCons (token "@called") (LCons (token $function7) (host:operands $as (host:kinds-for $as $function7 (gslt:length $items7)) $items7))))))
          ((Said "@excess" (LCons $function9 (LCons $given9 LNil)))
           (case $function9
             (((form (LCons (token "\"Lit\"") (LCons (form (LCons (token $constructor9) LNil)) LNil))) (gslt:bad "a function with more operands than it takes" $constructor9))
              ($_9 (case (host:list $as (program:made2 "Cons" $function9 $given9)) (((form $all9) (form (LCons (token "@called") $all9))) ($other9 $other9)))))))
          ((Said "@eval" (LCons $data LNil)) (petta:form1 "eval" (host:term (host:use $as quoted) $data)))
          ((Said "@get-state" (LCons $state LNil)) (petta:form1 "get-state" (host:term $as $state)))
          ((Said "@change-state!" (LCons $state2 (LCons $value LNil))) (petta:form2 "change-state!" (host:term $as $state2) (host:term $as $value)))
          ; A literal without its frame, as where the definition takes one out of it.
          ((Said "\"Int\"" $_5) (host:literal $as $term))
          ((Said "\"Float\"" $_6) (host:literal $as $term))
          ((Said "\"Str\"" $_7) (host:literal $as $term))
          ((Said "\"Symbol\"" $_8) (host:literal $as $term))
          ((Said "\"Nil\"" LNil) (form LNil))
          ((Said "\"Cons\"" $_1) (host:list $as $term))
          ($_2
           (if (str:starts-with $head "\"")
               (let (As $use $functions $words $runs) $as
                 (if (host:inner? $functions $head) (let $name (parse $head) (form (LCons (token (str:concat $name "_")) (host:terms $as $fields)))) (if (== $fields LNil) (host:literal $as $term) (gslt:bad "PeTTa has no form for this value" $term))))
               (form (LCons (token $head) (host:operands $as (host:kinds-for $as $head (gslt:length $fields)) $fields))))))))
      ((form LNil) (form LNil))
      ($_3 $term))))
; A symbol can be declared as a Number, and a function has the kind of a number.
(= (host:number? $text)
   (petta:form3 "if" (petta:form2 "==" (petta:form1 "get-type" $text) (token "Number")) (petta:form2 "==" (petta:form1 "get-metatype" $text) (token "Grounded")) (token "False")))
; The operands of a call. One that the function takes as it is written, by its
; declaration, is data: (@written DATA), and no call may move in there.
(= (host:kinds-for (As $use $functions $words $runs) $head $count) (program:kinds-among $functions $head $count))
(= (host:operands $as LNil $fields) (host:terms $as $fields))
(= (host:operands $as (LCons $kind $kinds) LNil) LNil)
(= (host:operands $as (LCons $kind $kinds) (LCons $field $fields))
   (LCons (if (== $kind Written) (petta:form1 (host:held-by $as) (host:term (host:use $as quoted) $field)) (host:term $as $field)) (host:operands $as $kinds $fields)))
; PeTTa knows from the declaration that such an operand is not evaluated.
(= (host:held-by $as) (if (host:runs? $as relay) "quote" "@written"))
(= (host:terms $as LNil) LNil)
(= (host:terms $as (LCons $term $terms)) (LCons (host:term $as $term) (host:terms $as $terms)))
; Whether it can have one. A program has everything else only while it is unfolded.
(= (host:value? $term)
   (case $term
     (((form (LCons (token $head) $_))
       (or (petta:formal? $head)
           (gslt:member $head (LCons "@called" (LCons "\"Lit\"" (LCons "\"Expr\"" (LCons "\"Partial\"" (LCons "\"True\"" (LCons "\"False\"" (LCons "\"Nil\"" (LCons "\"Cons\"" LNil)))))))))))
      ($_1 True))))
; An expression is a list of values for PeTTa too, and (cons FIRST REST) has a
; rest that only a run knows. As a value it must not be called.
(= (host:expression $as $list)
   (if (if (host:used? $as value) (host:applies? $list) False)
       (let (form (LCons $_ (LCons $function (LCons $rest LNil)))) $list (petta:form2 "cons" (host:term $as $function) (host:expression $as $rest)))
   (if (if (host:used? $as value) (host:called? $as $list) False) (petta:form1 "quote" (host:list (host:use $as quoted) $list)) (host:list $as $list))))
; A list of values that begins with a partial call or a lambda is made with cons.
(= (host:applies? $list)
   (case $list
     (((form (LCons (token "\"Cons\"") (LCons (form (LCons (token $kind) $_)) $_1))) (or (== $kind "\"Partial\"") (== $kind "@lambda"))) ($_2 False))))
(= (host:called? $as $list)
   (case $list
     (((form (LCons $_ (LCons $head (LCons $_6 LNil))))
       ; With a rest of the run it is written with cons, and cons calls nothing.
       (case (host:elements (host:use $as input) $list)
         (((Elements $_1 (some $_2)) False)
          ($_3 (case $head
                 (((token $name) (petta:formal? $name))
                  ((form (LCons (token "\"Expr\"") (LCons $inner LNil))) (host:called? $as $inner))
                  ($_4 (host:function? $as (host:term $as $head)))))))))
      ($_5 False))))
; A word that the host would call, with any number of operands.
(= (host:function? (As $use $functions $words $runs) $term)
   (case $term
     (((token $word) (if (petta:formal? $word) False (if (or (program:word-of? $runs $word) (if (== $runs relay) (gslt:member $word (relay:forms)) False)) True (program:named-function? $word $functions)))) ($_ False))))
; PeTTa calls a function with fewer operands than it takes to a partial call.
(= (host:partial $as $function $given)
   (case $given
     (((Elements $items none)
       (if (host:runs? $as relay) (host:closure $as $function $items)
       (if (host:used? $as value) (form (LCons $function $items))
           (if (host:used? $as printed) (petta:form2 "partial" $function (form $items))
               (gslt:bad "PeTTa has no form for a partial call inside of data or a pattern" $function)))))
      ($_ (gslt:bad "PeTTa has no form for a partial call with a list of the run" $function)))))
; Relay calls no function with fewer operands: a lambda waits for the others.
(= (host:closure (As $use $functions $words $runs) $function $items)
   (case (case $function (((token $word) (program:counts-of $word $functions)) ($_ LNil)))
     (((LCons $count LNil)
       (let $more (host:waiting (- $count (gslt:length $items)) 1)
         (petta:form2 "|->" (form $more) (form (LCons $function (gslt:append $items $more))))))
      ($_1 (gslt:bad "Relay has no form for a partial call of this" $function)))))
(= (host:waiting $count $n) (if (> $n $count) LNil (LCons (token (gslt:format "$w{} w{}" $n $n)) (host:waiting $count (+ $n 1)))))
; A name that takes operands as they are written, by its declaration, has them so
; in data too.
(= (host:list $as $list)
   (case (host:elements-of $as $list)
     (((Elements $items none) (form (host:no-call $as $items)))
      ((Elements $items (some $rest))
       (if (if (== $items LNil) False (or (host:used? $as quoted) (host:used? $as atom))) (gslt:bad "PeTTa has no form for data with a rest that only a run knows" $rest)
           (host:before $items $rest)))
      ($bad $bad))))
(= (host:elements-of $as $list)
   (case (if (host:used? $as value) $list none)
     (((form (LCons (token "\"Cons\"") (LCons $head (LCons $rest LNil))))
       (let $kinds (case (host:name-of $head) (((some $name) (host:kinds-for $as $name (host:known-length $rest))) ($_ LNil)))
         (if (== $kinds LNil) (host:elements $as $list)
             (case (host:elements-by $as $kinds $rest)
               (((Elements $items $end) (Elements (LCons (host:term $as $head) $items) $end)) ($bad $bad))))))
      ($_1 (host:elements $as $list)))))
(= (host:known-length $list) (case $list (((form (LCons (token "\"Cons\"") (LCons $_ (LCons $rest LNil)))) (+ 1 (host:known-length $rest))) ($_1 0))))
(= (host:elements $as $list)
   (case $list
     (((form (LCons (token "\"Nil\"") LNil)) (Elements LNil none))
      ((form (LCons (token "\"Cons\"") (LCons $item (LCons $rest LNil))))
       (case (host:elements $as $rest)
         (((Elements $items $end) (Elements (LCons (host:term $as $item) $items) $end)) ($bad $bad))))
      ((form (LCons (token "@list") (LCons $value LNil))) (Elements LNil (some (host:term $as $value))))
      ((token $rest2) (Elements LNil (some (token $rest2))))
      ($_1 (gslt:bad "PeTTa has no form for this list" $list)))))
(= (host:elements-by $as $kinds $list)
   (case ($kinds $list)
     ((((LCons $kind $more) (form (LCons (token "\"Cons\"") (LCons $item (LCons $rest LNil)))))
       (case (host:elements-by $as $more $rest)
         (((Elements $items $end) (let (LCons $one $_) (host:operands $as (LCons $kind LNil) (LCons $item LNil)) (Elements (LCons $one $items) $end))) ($bad $bad))))
      ($_1 (host:elements $as $list)))))
(= (host:before LNil $rest) $rest)
(= (host:before (LCons $item $items) $rest) (petta:form2 "cons" $item (host:before $items $rest)))
; In a pattern PeTTa calls a function too, takes (cons A B) for a first element
; and a rest, and Empty for no answer. Where the words themselves are meant, a
; variable has them. In Relay every word of a pattern stands for itself, except Empty
; alone.
(= (host:no-call $as $items)
   (case (if (and (host:used? $as pattern) (not (host:runs? $as relay))) $items none)
     (((LCons (token $word) $others) (if (host:function? $as (token $word)) (LCons (token (host:word-variable $word)) $others) $items))
      ($_ $items))))
(= (host:word-variable $word) (gslt:format "${} ={}" $word $word))
(= (host:named-words LNil $tree) $tree)
(= (host:named-words (LCons $name $names) $tree)
   (let* (($rest (host:named-words $names $tree)) ($place (code:place $name)))
     (if (str:starts-with $place "=") (let* (($parts (str:split "=" $place)) (($_ $word) (decons-atom $parts))) (Do (Bind (token $name) (Leaf (token (str:join "=" $word)))) $rest))
         $rest)))
(= (host:literal $as $literal)
   (case $literal
     (((form (LCons (token "\"Int\"") (LCons $integer LNil))) (host:integer $integer))
      ((form (LCons (token "\"Float\"") (LCons $float LNil))) (host:float $float))
      ((form (LCons (token "\"Str\"") (LCons (token $text) LNil))) (token $text))
      ((form (LCons (token "\"Symbol\"") (LCons (token $name) LNil)))
       (let $word (parse $name)
         (if (and (== $word "Empty") (host:used? $as pattern))
             (if (host:runs? $as relay) (gslt:bad "Relay has no pattern for the word Empty" $word) (token (host:word-variable "Empty"))) (token $word))))
      ((form (LCons (token $constructor) LNil)) (let (As $use $functions $words $runs) $as (host:own-word $use $words $constructor)))
      ((token $name2) (if (host:used? $as pattern) (gslt:bad "PeTTa has no pattern for a literal of any kind" $name2) (token $name2)))
      ($_ (gslt:bad "PeTTa has no form for this literal" $literal)))))
; WORDS are (WORD NAME), and (Compared WORD NAME) for a word that a value may not be,
; because the program could call it. In a pattern and in a head it is only compared.
(= (host:own-word $use LNil $constructor) (gslt:bad "a word of the language that the host does not have is handed on" $constructor))
(= (host:own-word $use (LCons ($word $name) $rest) $constructor)
   (if (== (repr $name) $constructor) (token $word) (host:own-word $use $rest $constructor)))
(= (host:own-word $use (LCons (Compared $word $name) $rest) $constructor)
   (if (if (or (== $use pattern) (== $use input)) (== (repr $name) $constructor) False) (token $word) (host:own-word $use $rest $constructor)))
(= (host:integer $integer)
   (case $integer
     (((form (LCons (token "\"zZero\"") LNil)) (token "0"))
      ((form (LCons (token "\"zPos\"") (LCons $digits LNil))) (host:digits "" $digits))
      ((form (LCons (token "\"zNeg\"") (LCons $digits2 LNil))) (host:digits "-" $digits2))
      ($_ (gslt:bad "PeTTa does not take an integer apart" $integer)))))
; See program:float.
(= (host:float $float)
   (case $float
     (((form (LCons (token "\"fZero\"") LNil)) (token "0.0"))
      ((form (LCons (token "\"fNegZero\"") LNil)) (token "-0.0"))
      ((form (LCons (token "\"fFinite\"") (LCons (form (LCons (token $sign) LNil)) (LCons $digits (LCons $exponent LNil)))))
       (case ((host:number $digits) (host:integer $exponent))
         ((((some $whole) (token $power))
           (let* (($size (* $whole (pow-math 2.0 (str:string->number $power)))) ($number (if (== $sign "\"fMinus\"") (- 0 $size) $size)) ($text (repr $number))) (token (host:with-point $text))))
          ($_ (gslt:bad "PeTTa does not take a number apart" $float)))))
      ($_1 (gslt:bad "PeTTa does not take a number apart" $float)))))
; Relay reads 1.0e300 as a number, and 1e300 as a name.
(= (host:with-point $text)
   (if (if (== (str:find-index "e" $text) -1) True (not (== (str:find-index "." $text) -1))) $text
       (let ($whole $power) (str:split "e" $text) (gslt:format "{}.0e{}" $whole $power))))
(= (host:digits $sign $digits)
   (case (host:number $digits)
     (((some $number) (token (gslt:format "{}{}" $sign $number))) ($_ (gslt:bad "PeTTa does not take an integer apart" $digits)))))
(= (host:number $digits)
   (case $digits
     (((form (LCons (token "\"Zero\"") LNil)) (some 0))
      ((form (LCons (token $last) (LCons $more LNil)))
       (case (host:number $more) (((some $n) (some (+ (* 2 $n) (if (== $last "\"Odd\"") 1 0)))) ($_ none))))
      ($_1 none))))

; ---- variables without a value ----
; An unknown needs no step: what comes after it determines it. But case and a
; comparison look at it, and so does a call of it. If nothing has determined it
; before, PeTTa takes the first arm, says False or makes data of the call, and the
; definition has answers for every value. OPEN are the unknowns that no step has
; touched yet. This sees one equation at a
; time: a function that looks at its operand can still be called with an unknown.
(= (host:looked-at $open $tree)
   (case $tree
     (((Do ($kind $pattern (Call (form (LCons (token "@unknown") $_)))) $rest) (host:looked-at (gslt:append (petta:formals $pattern) $open) $rest))
      ((Do ($kind2 $pattern2 $value) $rest2)
       (case (host:looked-at $open $value)
         (((some $x) (some $x))
          ($_1 (host:looked-at (gslt:filter-out $open (gslt:append (petta:formals $pattern2) (gslt:collect-fields petta:formals (host:terms-of $value)))) $rest2)))))
      ((Choose $value2 $arms) (case (host:decided-on $open $value2) (((some $x2) (some $x2)) ($_3 (host:arms-looked-at $open $arms)))))
      ((Test $condition $yes $no)
       (case (host:decided-on $open $condition)
         (((some $x3) (some $x3))
          ($_4 (case (host:looked-at $open $yes) (((some $x4) (some $x4)) ($_5 (host:looked-at $open $no))))))))
      ((Each $trees) (host:any-looked-at $open $trees))
      ((Native $word $operands) (host:any-looked-at $open $operands))
      ((Once $one) (host:looked-at $open $one))
      ((Collapse $all) (host:looked-at $open $all))
      ((Call (form (LCons (token $head) $sides)))
       (if (gslt:member $head $open) (some $head) (if (== $head "==") (host:first-open $open $sides) none)))
      ($_6 none))))
(= (host:any-looked-at $open LNil) none)
(= (host:any-looked-at $open (LCons $tree $trees)) (case (host:looked-at $open $tree) (((some $x) (some $x)) ($_ (host:any-looked-at $open $trees)))))
(= (host:arms-looked-at $open LNil) none)
(= (host:arms-looked-at $open (LCons (Arm $pattern $tree) $arms)) (case (host:looked-at $open $tree) (((some $x) (some $x)) ($_ (host:arms-looked-at $open $arms)))))
; The unknown on which case or if decide.
(= (host:decided-on $open $tree)
   (case $tree
     (((Leaf (token $x)) (if (gslt:member $x $open) (some $x) none))
      ((Call (form (LCons (token "@unknown") $_))) (some "$_"))
      ; Also = decides if it goes on for False.
      ((Call (form (LCons (token "=") $sides))) (host:any-open $open $sides))
      ($_1 (host:looked-at $open $tree)))))
(= (host:any-open $open $terms)
   (case (gslt:filter-out $open (gslt:filter-out $open (gslt:collect-fields petta:formals $terms))) (((LCons $x $_) (some $x)) ($_1 none))))
(= (host:first-open $open LNil) none)
(= (host:first-open $open (LCons $term $terms))
   (case $term (((token $x) (if (gslt:member $x $open) (some $x) (host:first-open $open $terms))) ($_ (host:first-open $open $terms)))))

; ---- atoms of a space ----
; (match SPACE PATTERN BODY) takes the pattern as data. Such a pattern is marked,
; (@atom PATTERN), so that nothing in it is written for a let. (match S (, P Q) T)
; asks for P and then for Q, as (match S P (match S Q T)) does. If the program is
; written with such conjunctions, TOGETHER, so is what comes out, because CeTTa can
; plan them: (@atom P Q).
(= (host:atoms-asked $together $pattern $space $rest)
   (case (if $together $rest none)
     (((Do ($kind (form (LCons (token "@atom") $more)) (Call (form (LCons (token "@atoms") $space2)))) $then)
       (if (== (Key $space) (Key $space2)) (host:asked-for (LCons $pattern $more) $space $then) (host:asked-for (LCons $pattern LNil) $space $rest)))
      ($_ (host:asked-for (LCons $pattern LNil) $space $rest)))))
(= (host:asked-for $patterns $space $rest) (Do (Let (form (LCons (token "@atom") $patterns)) (Call (form (LCons (token "@atoms") $space)))) $rest))
(= (host:atoms-marked $together $tree)
   (case $tree
     (((Do ($kind $pattern (Call (form (LCons (token "@atoms") $space)))) $rest)
       (host:atoms-asked $together $pattern $space (host:atoms-marked $together $rest)))
      ((Do ($kind2 $pattern2 $value) $rest2) (Do ($kind2 $pattern2 (host:atoms-marked $together $value)) (host:atoms-marked $together $rest2)))
      ((Choose $value2 $arms) (Choose (host:atoms-marked $together $value2) (host:arms-marked $together $arms)))
      ((Test $condition $yes $no) (Test (host:atoms-marked $together $condition) (host:atoms-marked $together $yes) (host:atoms-marked $together $no)))
      ((Each $trees) (Each (host:each-marked $together $trees)))
      ((Native $word $operands) (Native $word (host:each-marked $together $operands)))
      ((Once $one) (Once (host:atoms-marked $together $one)))
      ((Collapse $all) (Collapse (host:atoms-marked $together $all)))
      ($_ $tree))))
(= (host:each-marked $together LNil) LNil)
(= (host:each-marked $together (LCons $tree $trees)) (LCons (host:atoms-marked $together $tree) (host:each-marked $together $trees)))
(= (host:arms-marked $together LNil) LNil)
(= (host:arms-marked $together (LCons (Arm $pattern $tree) $arms)) (LCons (Arm $pattern (host:atoms-marked $together $tree)) (host:arms-marked $together $arms)))

; ---- if and case ----
; What goes on only for True is an if with nothing for its second branch. (if C T)
; says the same, but CeTTa runs it eight times slower. KNOWN are the formals
; with a value, and the unknowns. PeTTa applies one at the head of an expression,
; also in the pattern of a let. In a case it is compared there. An unknown needs
; no step of its own.
(= (host:choices $known $tree)
   (case $tree
     (((Do ($kind0 $pattern0 (Call (form (LCons (token "@unknown") $_0)))) $rest0)
       (host:choices (gslt:append (petta:formals $pattern0) $known) $rest0))
      ((Choose $value $arms)
       (case $arms
         (((LCons (Arm (token "True") $yes) (LCons (Arm (token $other) $no) LNil))
           (if (if (and (match:new? $known $other) (== (host:uses $other $no) 0)) (if (gslt:member Relay $known) (host:answers-truth? $value) True) False)
               (Test (host:choices $known $value) (host:choices $known $yes) (host:choices $known $no))
               (Choose (host:choices $known $value) (host:arms-choices $known $arms))))
          ($_ (Choose (host:choices $known $value) (host:arms-choices $known $arms))))))
      ((Do (Let (token "True") $asked) $then)
       (let* (($first (host:choices $known $asked)) ($next (host:choices $known $then)))
         (if (host:only-true? $asked) (if (== (Key $then) (Key (Leaf (token "True")))) $first (Do (Let (token "$_") $first) $next))
             ; if does not give an unknown the value True, and let does.
             (if (host:answers-truth? $asked) (Test $first $next (Each LNil)) (Do (Let (token "True") $first) $next)))))
      ((Do ($kind $pattern $value2) $rest)
       (let* (($asked2 (host:choices $known $value2)) ($then2 (host:choices (gslt:append (petta:formals $pattern) $known) $rest)))
         (if (host:applied? $known $pattern) (Choose $asked2 (LCons (Arm $pattern $then2) LNil))
             ; The pattern for a list of the run is written as a variable.
             (Do ((case $pattern (((token $x) (if (match:new? $known $x) Bind $kind)) ($_2 $kind))) $pattern $asked2) $then2))))
      ((Test $condition $yes2 $no2) (Test (host:choices $known $condition) (host:choices $known $yes2) (host:choices $known $no2)))
      ((Each $trees) (Each (host:each-choices $known $trees)))
      ((Native $word $operands) (Native $word (host:each-choices $known $operands)))
      ((Once $one) (Once (host:choices $known $one)))
      ((Collapse $all) (Collapse (host:choices $known $all)))
      ($_1 $tree))))
(= (host:each-choices $known LNil) LNil)
(= (host:each-choices $known (LCons $tree $trees)) (LCons (host:choices $known $tree) (host:each-choices $known $trees)))
(= (host:arms-choices $known LNil) LNil)
(= (host:arms-choices $known (LCons (Arm $pattern $tree) $arms))
   (LCons (Arm $pattern (host:choices (gslt:append (petta:formals $pattern) $known) $tree)) (host:arms-choices $known $arms)))
(= (host:answers-truth? $tree)
   (case $tree
     (((Call (form (LCons (token $word) $_)))
       (gslt:member $word (gslt:tuple-list (quote ("==" "!=" "<" ">" "<=" ">=" "and" "or" "not" "xor" "is-member" "is-var" "is-expr" "@number?")))))
      ((Test $_1 $yes $no) (if (host:answers-truth? $yes) True (host:answers-truth? $no)))
      ($_2 False))))
; What a change of a space or a state answers.
(= (host:only-true? $tree)
   (case $tree (((Call (form (LCons (token $word) $_))) (gslt:member $word (LCons "add-atom" (LCons "change-state!" LNil)))) ($_1 False))))
(= (host:applied? $known $term)
   (case $term
     (((form (LCons (token "@atom") $_)) False)
      ((form (LCons (token "@called") $called)) (host:applied? $known (form $called)))
      ((form (LCons (token $head) $fields)) (if (gslt:member $head $known) True (host:any-applied? $known $fields)))
      ((form $fields2) (host:any-applied? $known $fields2))
      ($_ False))))
(= (host:any-applied? $known LNil) False)
(= (host:any-applied? $known (LCons $term $terms)) (if (host:applied? $known $term) True (host:any-applied? $known $terms)))

; ---- how often a variable is used, and where ----
(= (host:uses $name $tree)
   (case $tree
     (((Leaf $term) (host:uses-in $name $term))
      ((Call $call) (host:uses-in $name $call))
      ((Do ($kind $pattern $value) $rest) (+ (host:uses-in $name $pattern) (+ (host:uses $name $value) (host:uses $name $rest))))
      ((Choose $value2 $arms) (+ (host:uses $name $value2) (host:uses-in-arms $name $arms)))
      ((Test $condition $yes $no) (+ (host:uses $name $condition) (+ (host:uses $name $yes) (host:uses $name $no))))
      ((Each $trees) (host:uses-in-each $name $trees))
      ((Native $word $operands) (host:uses-in-each $name $operands))
      ((Once $one) (host:uses $name $one))
      ((Collapse $all) (host:uses $name $all)))))
(= (host:uses-in-each $name LNil) 0)
(= (host:uses-in-each $name (LCons $tree $trees)) (+ (host:uses $name $tree) (host:uses-in-each $name $trees)))
(= (host:uses-in-arms $name LNil) 0)
(= (host:uses-in-arms $name (LCons (Arm $pattern $tree) $arms))
   (+ (host:uses-in $name $pattern) (+ (host:uses $name $tree) (host:uses-in-arms $name $arms))))
(= (host:uses-in $name $term)
   (case $term
     (((token $text) (if (== $text $name) 1 0))
      ((form $fields) (host:uses-in-all $name $fields))
      ((Run $tree) (host:uses $name $tree)))))
(= (host:uses-in-all $name LNil) 0)
(= (host:uses-in-all $name (LCons $term $terms)) (+ (host:uses-in $name $term) (host:uses-in-all $name $terms)))

; Whether NAME is what TREE evaluates first. True, False, or Later if nothing in
; it is evaluated at all.
(= (host:first $name $tree)
   (case $tree
     (((Leaf $term) (host:first-in $name $term))
      ((Call $call) (host:first-in $name $call))
      ((Do ($kind $pattern $value) $rest) (host:first $name $value))
      ; For each value there is an answer of its own that nothing is there.
      ((Choose $value2 $arms) (if (host:any-empty-arm? $arms) False (host:first $name $value2)))
      ((Test $condition $yes $no) (host:first $name $condition))
      ($_ False))))
(= (host:any-empty-arm? LNil) False)
(= (host:any-empty-arm? (LCons (Arm $pattern $tree) $arms)) (if (== $pattern (token "Empty")) True (host:any-empty-arm? $arms)))
(= (host:first-in $name $term)
   (case $term
     (((token $text) (if (== $text $name) True Later))
      ((form (LCons (token "quote") $_)) False)
      ((form (LCons (token "eval") $_6)) False)
      ((form (LCons (token "@written") $written)) (if (== (host:uses-in-all $name $written) 0) Later False))
      ; (superpose (f $x)) has two members.
      ((form (LCons (token "superpose") $_5)) False)
      ; The body of a lambda waits for its operands.
      ((form (LCons (token "|->") $lambda)) (if (== (host:uses-in-all $name $lambda) 0) Later False))
      ((form (LCons (token $word) (LCons $space $atom)))
       (if (gslt:member $word (LCons "add-atom" (LCons "remove-atom" LNil)))
           ; The atom is not evaluated.
           (case (host:first-in $name $space) ((Later (if (== (host:uses-in-all $name $atom) 0) Later False)) ($known $known)))
           (host:first-called $name $word (LCons $space $atom))))
      ((form (LCons (token $word2) LNil)) (host:first-called $name $word2 LNil))
      ((form $fields) (host:first-among $name $fields))
      ((Run $tree) (case (host:first $name $tree) ((True True) ($_ False)))))))
; The head of a call is no place for a value, except in (@called F A): a call through
; a variable keeps an error to itself, and one of a function that is written there
; does not.
(= (host:first-called $name $word $operands) (if (== $word $name) False (host:first-among $name $operands)))
(= (host:first-among $name LNil) Later)
(= (host:first-among $name (LCons $term $terms))
   (case (host:first-in $name $term) ((Later (host:first-among $name $terms)) ($known $known))))

; ---- one use, and next ----
; (let $x VALUE REST) as REST with VALUE in the place of $x.
(= (host:nested $tree)
   (case $tree
     (((Do ($kind $pattern $value) $rest)
       (let* (($first (host:nested $value)) ($then (host:nested $rest)))
         (case (if (== $kind Bind) (host:moves? $pattern $first $then) False)
           ((True (let (token $name) $pattern (host:plain (code:map code:put (LCons ($name (Run $first)) LNil) $then))))
            ($_ (Do ($kind $pattern $first) $then))))))
      ((Choose $value2 $arms) (Choose (host:nested $value2) (host:nested-arms $arms)))
      ((Test $condition $yes $no) (Test (host:nested $condition) (host:nested $yes) (host:nested $no)))
      ((Each $trees) (Each (host:each-nested $trees)))
      ((Native $word $operands) (Native $word (host:each-nested $operands)))
      ((Once $one) (Once (host:nested $one)))
      ((Collapse $all) (Collapse (host:nested $all)))
      ($_1 $tree))))
; Another name for a variable can go anywhere.
(= (host:moves? $pattern $value $then)
   (if (case $value (((Leaf (token $other)) (petta:formal? $other)) ($_ False))) True (host:one-next $pattern $then)))
(= (host:one-next (token $name) $tree) (if (== (host:uses $name $tree) 1) (host:first $name $tree) False))
(= (host:plain $tree) (case $tree (((Leaf (Run $inner)) $inner) ($_ $tree))))
(= (host:each-nested LNil) LNil)
(= (host:each-nested (LCons $tree $trees)) (LCons (host:nested $tree) (host:each-nested $trees)))
(= (host:nested-arms LNil) LNil)
(= (host:nested-arms (LCons (Arm $pattern $tree) $arms)) (LCons (Arm $pattern (host:nested $tree)) (host:nested-arms $arms)))

; ---- names ----
; The unfolding has named variables by their place, "$u 0.1.2". Now each has the
; name that the program gave it, or else the one in front of the place, with a
; number if it is taken.
; A variable that the program calls $_ and that stands in one place stays $_.
(= (host:short-names $forms)
   (let* (($all (host:every-formal $forms)) ($formals (gslt:dedup $all)) ($placed (host:placed $formals)) ($owns (host:owns $placed LNil))
          ($names (host:renaming $placed (host:chosen $all $placed $owns (host:without-place $formals $placed) (host:places $placed)))))
     (code:put-all $names $forms)))
(= (host:every-formal LNil) LNil)
(= (host:every-formal (LCons $term $terms))
   (let $more (host:every-formal $terms)
     (case $term
       (((token $text) (if (petta:formal? $text) (LCons $text $more) $more))
        ((form $fields) (gslt:append (host:every-formal $fields) $more))
        ($_ $more)))))
; (Placed FORMAL PLACE NAME) for each formal that has a place.
(= (host:placed LNil) LNil)
(= (host:placed (LCons $formal $formals))
   (let* (($more (host:placed $formals)) ($parts (str:split " " $formal)))
     (if (== (size-atom $parts) 2) (let ($name $place) $parts (LCons (Placed $formal $place $name) $more)) $more)))
(= (host:places $placed) (gslt:dedup (host:each-place $placed)))
(= (host:each-place LNil) LNil)
(= (host:each-place (LCons (Placed $formal $place $name) $rest)) (LCons $place (host:each-place $rest)))
(= (host:without-place $formals $placed) (gslt:filter-out $formals (host:each-formal $placed)))
(= (host:each-formal LNil) LNil)
(= (host:each-formal (LCons (Placed $formal $place $name) $rest)) (LCons $formal (host:each-formal $rest)))
; The name for each place, as pairs (PLACE NAME). A formal comes first with the
; name that the definition has, and with the one of the program where a scope was
; opened with it. So the last one counts, but not the names that the reader of
; the program has made.
(= (host:owns LNil $so-far) $so-far)
(= (host:owns (LCons (Placed $formal $place $name) $rest) $so-far)
   (host:owns $rest
     (if (if (or (== $name "$call") (== $name "$given")) (not (== (gslt:lookup-type $so-far $place) none)) False) $so-far (LCons ($place $name) $so-far))))
; For each place the name of its formal: pairs (PLACE NAME).
(= (host:chosen $all $placed $owns $taken LNil) LNil)
(= (host:chosen $all $placed $owns $taken (LCons $place $places))
   (let* (((some $given) (gslt:lookup-type $owns $place)) ($unused (if (== $given "$_") (== (host:times $place $placed $all) 1) False))
          ($new (if $unused $given (host:free (if (== $given "$_") "$any" $given) $taken 1))))
     (LCons ($place $new) (host:chosen $all $placed $owns (LCons $new $taken) $places))))
(= (host:times $place $placed $all) (host:times-among (host:formals-at $place $placed) $all))
(= (host:times-among $names LNil) 0)
(= (host:times-among $names (LCons $formal $formals)) (+ (if (gslt:member $formal $names) 1 0) (host:times-among $names $formals)))
(= (host:formals-at $place LNil) LNil)
(= (host:formals-at $place (LCons (Placed $formal $here $name) $rest))
   (let $more (host:formals-at $place $rest) (if (== $here $place) (LCons $formal $more) $more)))
(= (host:renaming LNil $chosen) LNil)
(= (host:renaming (LCons (Placed $formal $place $name) $rest) $chosen)
   (let* (($more (host:renaming $rest $chosen)) ((some $new) (gslt:lookup-type $chosen $place))) (if (== $new $formal) $more (LCons ($formal (token $new)) $more))))
(= (host:free $name $taken $n)
   (if (not (gslt:member $name $taken)) $name
       (let $next (gslt:format "{}{}" $name $n) (if (gslt:member $next $taken) (host:free $name $taken (+ $n 1)) $next))))

; ---- an equation ----
(= (host:equation $as (Residual $name $patterns $tree $origin))
   (case $tree (((AsWritten $why $what) (let (Origin $data $source) $origin (file:plain $source))) ($_ (host:equation-of $as (Residual $name $patterns $tree $origin))))))
; KNOWN also says that Relay runs it: there an if needs a truth value.
(= (host:known $as $names) (if (host:runs? $as relay) (LCons Relay $names) $names))
(= (host:equation-of $as (Residual $name $patterns $tree $origin))
   (let* (($inputs (host:terms (host:use $as input) $patterns)) ($mapped (host:written-tree $as $name (gslt:length $patterns) $tree)))
     (case (program:wrong (gslt:append $inputs (host:terms-of $mapped)))
       (((some (gslt:bad $why $what)) (gslt:bad $why ($name (host:shown $what))))
        ($_ (let* (($words (host:named-words (gslt:dedup (gslt:collect-fields petta:formals (host:terms-of $mapped))) $mapped))
                   ($body (host:text (host:known $as (gslt:collect-fields petta:formals $inputs)) $words)))
              (form (LCons (token "=") (host:short-names (LCons (form (LCons (token $name) $inputs)) (LCons $body LNil)))))))))))
; A function that answers its body as it is written has data there.
(= (host:written-tree (As $use $functions $words $runs) $name $count $tree)
   (let $as (As $use $functions $words $runs)
     (if (gslt:member (Answers $name $count) $functions)
         (case $tree
           (((Do ($kind $pattern (Call (form (LCons (token "@unknown") $_1)))) $rest) (host:written-tree $as $name $count $rest))
            ((Leaf $data) (Leaf (let $written (host:term (host:use $as quoted) $data) (if (== $runs relay) (petta:form1 "quote" $written) $written)))) ($_ (Leaf (gslt:bad "PeTTa does not evaluate the body of a function with this type" $name)))))
         (code:map-with host:term (host:use $as value) (host:use $as pattern) $tree))))
(= (host:text $known $tree) (code:through-variables (code:written-out (code:form (host:nested (host:choices $known $tree))))))
; A lambda is made of the same parts. It knows what is known around it: what has
; no place AT or below. All names get their short form together.
(= (host:lambda $as $at $parameters $tree)
   (let $mapped (code:map-with host:term (host:use $as value) (host:use $as pattern) $tree)
     (case (program:wrong (host:terms-of $mapped))
       (((some $bad) $bad)
        ($_ (let $around (host:from-around $at (gslt:dedup (gslt:collect-fields petta:formals (host:terms-of $mapped))))
              (petta:form2 "|->" (form $parameters) (host:text (host:known $as (gslt:append (petta:formals (form $parameters)) $around)) $mapped))))))))
(= (host:from-around $at LNil) LNil)
(= (host:from-around $at (LCons $name $names))
   (let* (($more (host:from-around $at $names)) ($place (code:place $name))) (if (str:starts-with $place $at) $more (LCons $name $more))))
(= (host:shown $what) (case $what (((form $fields) (gslt:transform-text $what)) ($_ $what))))
(= (host:terms-of $tree)
   (case $tree
     (((AsWritten $_ $_1) LNil)
      ((Leaf $term) (LCons $term LNil))
      ((Call $call) (LCons $call LNil))
      ((Do ($kind $pattern $value) $rest) (LCons $pattern (gslt:append (host:terms-of $value) (host:terms-of $rest))))
      ((Choose $value2 $arms) (gslt:append (host:terms-of $value2) (host:terms-of-arms $arms)))
      ((Test $condition $yes $no) (gslt:append (host:terms-of $condition) (gslt:append (host:terms-of $yes) (host:terms-of $no))))
      ((Each $trees) (host:terms-of-each $trees))
      ((Native $word $operands) (host:terms-of-each $operands))
      ((Once $one) (host:terms-of $one))
      ((Collapse $all) (host:terms-of $all)))))
(= (host:terms-of-each LNil) LNil)
(= (host:terms-of-each (LCons $tree $trees)) (gslt:append (host:terms-of $tree) (host:terms-of-each $trees)))
(= (host:terms-of-arms LNil) LNil)
(= (host:terms-of-arms (LCons (Arm $pattern $tree) $arms)) (LCons $pattern (gslt:append (host:terms-of $tree) (host:terms-of-arms $arms))))
(= (host:equations $as LNil) LNil)
(= (host:equations $as (LCons $residual $rest)) (LCons (host:equation $as $residual) (host:equations $as $rest)))
; A word of the host stands for a constant of the definition only if that is the
; same function.
(= (host:as (Host $words $own $same) $functions)
   (let $runs (program:runs $same) (As value (gslt:append $functions (gslt:append $own (host:inner-ones $same))) (host:usable-words $runs $own $same $words) $runs)))
(= (host:inner-ones LNil) LNil)
(= (host:inner-ones (LCons $what $rest)) (case $what (((Inner $names) (LCons $what LNil)) ($_ (host:inner-ones $rest)))))
(= (host:inner? LNil $head) False)
(= (host:inner? (LCons $entry $rest) $head) (case $entry (((Inner $names) (let $name (parse $head) (gslt:member $name $names))) ($_ (host:inner? $rest $head)))))
(= (host:usable-words $runs $own $same LNil) LNil)
(= (host:usable-words $runs $own $same (LCons ($word $constructor) $rest))
   (let $more (host:usable-words $runs $own $same $rest)
     (if (if (program:named-function? $word $same) False (if (program:named-function? $word $own) True (if (program:word-of? $runs $word) (== (host:without-forms (LCons $word LNil)) (LCons $word LNil)) False)))
         $more (LCons ($word $constructor) $more))))
(= (host:functions LNil) LNil)
(= (host:functions (LCons (Residual $name $patterns $tree $origin) $rest)) (LCons (Function $name (gslt:length $patterns)) (host:functions $rest)))
(= (host:texts LNil) LNil)
(= (host:texts (LCons $form $forms)) (LCons (gslt:transform-text $form) (host:texts $forms)))
; (PeTTa COUNT TEXTS DATA STAY): the whole file with COUNT equations. DATA are the
; words that stand for data, as (Data NAME COUNT) with the number of operands. STAY
; says what is still as it was written, see files.metta: (Function NAME) if the
; program reads or changes an equation of it, (Equation NAME WHY WHAT) and
; (Question WHY WHAT).
(= (host:program $host $unfolded)
   (case (host:written $host $unfolded)
     (((Equations $kept $residuals $declared (File $items $changes $questions (Added $made $added)))
       (let* (($all (gslt:append (file:unfolded-only $kept $residuals) (gslt:append $made (file:answered $questions))))
              ($data (host:words (host:with-file $host $declared $changes (gslt:append $made $residuals)) (gslt:append (program:changing (gslt:append (program:taking $declared) $changes)) (host:residual-names (gslt:append $made $residuals))) (host:counts $all) $all)))
         ; In a language with functions of its own such a word is quoted where PeTTa would call it.
         (case (let (Host $words $own $same) $host (if (gslt:member Whole $same) (host:handed-word $words $all) none))
           (((some $word) (gslt:invalid "the definition does not say what this word of the host does" $word))
            (none (PeTTa (+ (gslt:length $added) (gslt:length $kept)) (gslt:append (host:texts $added) (file:texts $items $kept $questions)) $data (gslt:append (gslt:dedup (file:staying $kept)) (file:remaining $questions))))))))
      ($bad $bad))))
; A word that is handed on where something may apply it. superpose is a function too.
(= (host:handed-word $words $residuals)
   (let (Written $data $handed $applies) (host:sorted (host:written-as-data $residuals))
     (if (== $applies LNil) none (let $names (host:without-forms (gslt:dedup $handed)) (host:first-host-word $words $names)))))
(= (host:first-host-word $words LNil) none)
(= (host:first-host-word $words (LCons $name $rest))
   (if (if (program:host-word? $name) (if (== $name "superpose") False (== (gslt:lookup-type $words $name) none)) False) (some $name) (host:first-host-word $words $rest)))
(= (host:with-file $host $declared $changes $residuals)
   (host:as $host (gslt:append (program:taking $declared) (gslt:append (file:named $changes) (host:functions $residuals)))))
; (Equations KEPT RESIDUALS DECLARED FILE) or what is wrong.
(= (host:written $host $unfolded)
   (case $unfolded
     (((Unfolded $residuals $declared (File $items $changes $questions $made))
       (let* (($as (host:with-file $host $declared $changes (gslt:append $made $residuals))) ($forms (host:equations $as $residuals)) ($asked (file:each-written $host $as $questions))
              ; The functions of the definition come first in the text, see asked.metta.
              ($added (host:equations $as $made)))
         ; What is wrong with a single equation is for file:kept.
         (case (gslt:bad-in (gslt:append $added (let (Host $words $own $same) $host (if (gslt:member Whole $same) $asked (gslt:append $forms $asked)))))
           (((some $bad) (gslt:diagnostic $bad))
            (none
             (let $kept (file:kept $host $items $changes $forms $residuals)
               (case (gslt:bad-in $kept) (((some $bad3) (gslt:diagnostic $bad3)) (none (Equations $kept $residuals $declared (File $items $changes $asked (Added $made $added))))))))))))
      ($bad2 $bad2))))
; The words of these equations that the space may not have as functions: those
; at the head of data that is not under quote, and, if the program applies
; values of the run to COUNTS operands, every other name with each of them.
; Also those that the program has as data and that are gone after the unfolding.
(= (host:words $as $functions $counts $residuals)
   (let* (($values (host:all-values $residuals)) ((Written $data $handed $applies) (host:sorted (host:written-as-data $residuals)))
          ($heads (gslt:append (host:data-in $as $values) (host:data-in (host:use $as pattern) (host:all-patterns $residuals)))))
     (gslt:dedup (host:not-of $functions
       (gslt:append $data (gslt:append $heads
         (gslt:append (host:with-counts (host:without-forms $handed) $applies) (host:with-counts (host:without-forms (host:names-in $values)) $counts))))))))
; ($f $x) with one of these words for $f is data for PeTTa: they are no functions.
(= (host:without-forms $names)
   (gslt:filter-out $names
     (gslt:tuple-list (quote ("let" "let*" "chain" "if" "case" "collapse" "once" "quote" "progn" "prog1" "|->" "foldall" "forall" "hyperpose" "with_mutex" "catch")))))
; (Written DATA HANDED APPLIES), see program:data-heads.
(= (host:sorted LNil) (Written LNil LNil LNil))
(= (host:sorted (LCons $entry $rest))
   (let (Written $data $handed $applies) (host:sorted $rest)
     (case $entry
       (((Handed $name) (Written $data (LCons $name $handed) $applies))
        ((Applies $count) (Written $data $handed (LCons $count $applies)))
        ($_ (Written (LCons $entry $data) $handed $applies))))))
(= (host:written-as-data LNil) LNil)
(= (host:written-as-data (LCons (Residual $name $patterns $tree (Origin $data $source)) $rest)) (gslt:append $data (host:written-as-data $rest)))
(= (host:not-of $functions LNil) LNil)
(= (host:not-of $functions (LCons (Data $name $count) $rest))
   (let $more (host:not-of $functions $rest) (if (gslt:member $name $functions) $more (LCons (Data $name $count) $more))))
(= (host:all-patterns LNil) LNil)
(= (host:all-patterns (LCons (Residual $name $patterns $tree $origin) $rest))
   (gslt:append $patterns (gslt:append (host:patterns-of $tree) (host:all-patterns $rest))))
(= (host:patterns-of $tree)
   (case $tree
     (((Do ($kind $pattern $value) $rest) (LCons $pattern (gslt:append (host:patterns-of $value) (host:patterns-of $rest))))
      ((Choose $value2 $arms) (gslt:append (host:patterns-of $value2) (host:patterns-of-arms $arms)))
      ((Test $condition $yes $no) (gslt:append (host:patterns-of $condition) (gslt:append (host:patterns-of $yes) (host:patterns-of $no))))
      ((Each $trees) (gslt:collect-fields host:patterns-of $trees))
      ((Native $word $operands) (gslt:collect-fields host:patterns-of $operands))
      ((Once $one) (host:patterns-of $one))
      ((Collapse $all) (host:patterns-of $all))
      ($_ LNil))))
(= (host:patterns-of-arms LNil) LNil)
(= (host:patterns-of-arms (LCons (Arm $pattern $tree) $arms)) (LCons $pattern (gslt:append (host:patterns-of $tree) (host:patterns-of-arms $arms))))
(= (host:with-counts LNil $counts) LNil)
(= (host:with-counts (LCons $name $names) $counts) (gslt:append (host:with-each $name $counts) (host:with-counts $names $counts)))
(= (host:with-each $name LNil) LNil)
(= (host:with-each $name (LCons $count $counts)) (LCons (Data $name $count) (host:with-each $name $counts)))
; The terms without the patterns: there nothing is applied.
(= (host:all-values LNil) LNil)
(= (host:all-values (LCons (Residual $name $patterns $tree $origin) $rest)) (gslt:append (host:values-of $tree) (host:all-values $rest)))
(= (host:values-of $tree)
   (case $tree
     (((AsWritten $_ $_1) LNil)
      ((Leaf $term) (LCons $term LNil))
      ((Call $call) (LCons $call LNil))
      ((Do ($kind $pattern $value) $rest) (gslt:append (host:values-of $value) (host:values-of $rest)))
      ((Choose $value2 $arms) (gslt:append (host:values-of $value2) (host:values-of-arms $arms)))
      ((Test $condition $yes $no) (gslt:append (host:values-of $condition) (gslt:append (host:values-of $yes) (host:values-of $no))))
      ((Each $trees) (host:values-of-each $trees))
      ((Native $word $operands) (host:values-of-each $operands))
      ((Once $one) (host:values-of $one))
      ((Collapse $all) (host:values-of $all)))))
(= (host:values-of-each LNil) LNil)
(= (host:values-of-each (LCons $tree $trees)) (gslt:append (host:values-of $tree) (host:values-of-each $trees)))
(= (host:values-of-arms LNil) LNil)
(= (host:values-of-arms (LCons (Arm $pattern $tree) $arms)) (gslt:append (host:values-of $tree) (host:values-of-arms $arms)))
; With how many operands a value of the run is applied.
(= (host:counts $residuals) (gslt:dedup (host:counts-in (host:all-values $residuals))))
(= (host:counts-in LNil) LNil)
(= (host:counts-in (LCons $term $terms))
   (gslt:append
     (case $term
       (((form (LCons (token "@called") (LCons $function (LCons $list LNil))))
         (let $items (program:items $list) (LCons (gslt:length $items) (host:counts-in $items))))
        ((form (LCons (token $head) $fields))
         (let $inside (host:counts-in $fields) (if (petta:formal? $head) (LCons (gslt:length $fields) $inside) $inside)))
        ((form $fields2) (host:counts-in $fields2))
        ((Run $tree) (host:counts-in (host:values-of $tree)))
        ($_ LNil)))
     (host:counts-in $terms)))
(= (host:residual-names LNil) LNil)
(= (host:residual-names (LCons (Residual $name $patterns $tree $origin) $rest)) (LCons $name (host:residual-names $rest)))
(= (host:function-names LNil) LNil)
(= (host:function-names (LCons (Function $name $count) $rest)) (LCons $name (host:function-names $rest)))
; What is under quote, in a pattern of a match or put into a space is not
; evaluated, and a function in another pattern is written as a variable.
(= (host:data-in $as LNil) LNil)
(= (host:data-in $as (LCons $term $terms))
   (gslt:append
     (case $term
       (((form (LCons (token "\"Expr\"") (LCons $list LNil)))
         (if (if (host:used? $as value) (host:called? $as $list) False) LNil
             (let* (($items (program:items $list)) ($more (host:data-in $as $items)))
               (case $items
                 (((LCons $head $others)
                   (case (host:name-of $head)
                     (((some $name) (if (host:function? $as (token $name)) $more (LCons (Data $name (gslt:length $others)) $more))) ($_ $more))))
                  ($_1 LNil))))))
        ((form (LCons (token "@atom") $_2)) LNil)
        ((Run $tree) (gslt:append (host:data-in $as (host:values-of $tree)) (host:data-in (host:use $as pattern) (host:patterns-of $tree))))
        ((form (LCons (token "@add-atom") (LCons $space $_3))) (host:data-in $as (LCons $space LNil)))
        ((form (LCons (token "@remove-atom") (LCons $space2 $_4))) (host:data-in $as (LCons $space2 LNil)))
        ((form (LCons (token $called) $operands)) (host:data-in $as (host:evaluated (host:kinds-for $as $called (gslt:length $operands)) $operands)))
        ((form $fields) (host:data-in $as $fields))
        ($_5 LNil)))
     (host:data-in $as $terms)))
; Without those that the function takes as they are written.
(= (host:evaluated $kinds $terms)
   (case ($kinds $terms)
     ((((LCons $kind $kinds1) (LCons $term $more)) (let $rest (host:evaluated $kinds1 $more) (if (== $kind Written) $rest (LCons $term $rest))))
      ($_ $terms))))
(= (host:name-of $term)
   (case $term
     (((form (LCons (token "\"Lit\"") (LCons (form (LCons (token "\"Symbol\"") (LCons (token $name) LNil))) LNil))) (some (parse $name)))
      ($_ none))))
(= (host:names-in LNil) LNil)
(= (host:names-in (LCons $term $terms))
   (gslt:append
     (case (host:name-of $term)
       (((some $name) (LCons $name LNil))
        ($_ (case $term (((form $fields) (host:names-in $fields)) ((Run $tree) (host:names-in (host:values-of $tree))) ($_1 LNil))))))
     (host:names-in $terms)))
