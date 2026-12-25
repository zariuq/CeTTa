; Reads the formulas of a specification file of Metamath Zero, by the delimiters, notations and coercions that are
; declared before them (mm0.md, "Secondary parsing").
;
;   (mm0-math:begin)                      nothing is declared yet
;   (mm0-math:sort S PROVABLE)            a sort; PROVABLE is true or false
;   (mm0-math:term T SORTS S)             a term or definition with the sorts of its arguments and of its result
;   (mm0-math:scope VARIABLES)            from here on formulas have these variables, a list of (X S)
;   (mm0-math:delimiter SIDE TEXT)        the characters in TEXT end a token (SIDE is Left), or begin one (Right)
;   (mm0-math:prefix T TEXT LEVEL)        prefix T: TEXT prec LEVEL;
;   (mm0-math:infix SIDE T TEXT LEVEL)    infixl (SIDE is Left) or infixr (Right)
;   (mm0-math:notation T NAMES LITERALS)  notation T, where NAMES are those of its arguments
;   (mm0-math:coercion T S1 S2)           coercion T: S1 > S2;
;   (mm0-math:formula TEXT GOAL)          the expression that TEXT stands for, (Var X) or (App T (EXPRESSION ...)).
;                                         Its sort is the sort GOAL, or a provable one if GOAL is provable
;
; TEXT, LEVEL and LITERALS are as in the grammar langdef/mm0/Mm0Syntax.module, so a TEXT has its dollar signs. An
; operation finds out with checker:is-wrong what is wrong in the text, and what is not read, a reason (NotRead WHAT).
;
; An expression has a level, and so has the place where it stands. It fits if its level is not less than the one of
; the place:
;   max    a variable, a term without arguments, or what stands in parentheses. A formula is a place of level 0
;   1024   a term with its arguments, which are places of level max
;   N      a notation whose first constant has the level N, or an operator of level N. The left operand of an
;          infixl operator is a place of level N and the right one of level N+1, and with infixr the other way round
; An argument in a notation is a place of level N+1 if a constant of level N comes next, of the level of the
; first constant if nothing comes next, and otherwise of level max.
;
; What the text of mm0.md leaves open, or MM0's own programs read in different ways, is not read:
;   (TwoReadings C)       the constant C where an expression begins, if it begins a notation and is also a variable
;                         or a term
;   (LowOperand C)        an operator C behind an expression whose level is too low, as in f a ^ b with a level of
;                         more than 1024 for ^. mm0.md has no such formula, and the programs do not look at it
;   (TwoSplits TEXT)      a right delimiter that is not the end of its token, as in )a
;   (Delimiter D)         a delimiter that is a letter, a digit or _, or that has more than one byte
;   (Constant C)          a constant that delimiters would split, or a parenthesis
;   (Level N)             a level above 65529
;   (TwoLevels C)         a constant with two levels
;   (TwoUses C)           a constant that begins two notations, or stands for two operators, or begins a notation of
;                         the general form and is behind an argument elsewhere
;   (TwoSides N)          a level N at which some operators go to the left and others, or notations that end with an
;                         argument, go to the right
;   (NoConstantFirst T)   a notation that begins with an argument
;   (Arguments T)         a notation that does not have each argument of T once
;   (TwoVariables X)      a variable that is declared twice
;   (TwoWays S1 S2)       a coercion from S1 to S2 if there is a way between them already, in any direction
;   (TwoProvable S)       a coercion with which there are ways from the sort S to two provable sorts, itself included
!(import! &self "checker_session.metta")
!(import! &self "mm0_spec_source.metta")
!(import! &self str)

; What is declared, beside (Sort S PROVABLE):
;   (Term T PLACES S)           the places of its arguments, each (Argument I S LEVEL) with its number from 0 on
;   (Variable X S)
;   (Delimiter SIDE D)
;   (Level C N)                 a constant of a notation
;   (Use C HOW)                 it begins a prefix notation or a notation of the general form, is an operator, or
;                               comes behind an argument or inside of a notation: Prefix, First, Operator, Behind, Inside
;   (Begins C T PARTS S N)      of level N: what comes behind it in the notation of T, places and (Constant C)
;   (Operator C T S1 S2 S N LEFT RIGHT)   of level N, with the levels of the places of its operands
;   (Side N SIDE)
;   (Coercion S1 S2 T)
!(bind! &mm0-math:declared (new-space))

(= (mm0-math:max) 65535)
(= (mm0-math:begin) (mm0-math:forget &mm0-math:declared))
(= (mm0-math:forget $space)
   (let $_all (collapse (let $fact (get-atoms $space) (remove-atom $space $fact))) true))
(= (mm0-math:declare $fact) (let $_added (add-atom &mm0-math:declared $fact) true))
; What is to know of the one fact of this form, or none.
(= (mm0-math:the $fact $part)
   (case (collapse (match &mm0-math:declared $fact $part)) (((cons $found ()) $found) ($_ none))))
(= (mm0-math:not-read $what) (checker:is-wrong (NotRead $what)))
(= (mm0-math:in $x $xs) (== (subtraction-atom ($x) $xs) ()))

(= (mm0-math:sort $s $provable) (mm0-math:declare (Sort $s $provable)))
(= (mm0-math:term $t $sorts $s)
   (let $places (mm0-math:places $sorts 0) (mm0-math:declare (Term $t $places $s))))
(= (mm0-math:places $sorts $i)
   (case $sorts
     ((() ())
      ((cons $s $more) (cons (Argument $i $s (mm0-math:max)) (mm0-math:places $more (+ $i 1)))))))
(= (mm0-math:scope $variables)
   (let* (($_old (checker:empty &mm0-math:declared (Variable $_x $_s)))
          ($_new (map-atom $variables $v (mm0-math:variable $v)))) true))
(= (mm0-math:variable ($x $s))
   (if (== (mm0-math:the (Variable $x $t) $t) none) (mm0-math:declare (Variable $x $s))
       (mm0-math:not-read (TwoVariables $x))))

; ---- Formulas.
(= (mm0-math:formula $text $goal)
   (let* (($tokens (mm0-math:tokens (mm0-spec:inside $text))) (($e $s $_n $rest) (mm0-math:expression 0 $tokens))
          ($_end (case $rest ((() true) ((cons $t $_more) (checker:is-wrong (NotExpected $t)))))))
     (mm0-math:coerce $e $s $goal)))

; A token ends at white space, behind a left delimiter and before a right one. One of MM0's programs ends it also
; behind a right delimiter with which it begins.
(= (mm0-math:tokens $text)
   (let* (($delimiters (collapse (match &mm0-math:declared (Delimiter $side $d) ($side $d))))
          ($tokens (mm0-math:split $delimiters "" $text)))
     (if (== $tokens (mm0-math:split $delimiters " " $text)) $tokens
         (let $_two (mm0-math:not-read (TwoSplits $text)) ()))))
(= (mm0-math:split $delimiters $behind $text)
   (let $spaced (foldl-atom $delimiters $text $t $d (mm0-math:spaced $d $behind $t)) (str:split-whitespace $spaced)))
(= (mm0-math:spaced (Left $d) $_behind $text) (str:join (str:concat $d " ") (str:split $d $text)))
(= (mm0-math:spaced (Right $d) $behind $text)
   (str:join (str:join "" (" " $d $behind)) (str:split $d $text)))

; The expression at a place of this level: (EXPRESSION SORT LEVEL REST) with its own level and the tokens behind it.
(= (mm0-math:expression $level $tokens)
   (let ($e $s $n $rest) (mm0-math:first $level $tokens) (mm0-math:operators $level $e $s $n $rest)))
(= (mm0-math:wrong $why) (let $_noted (checker:is-wrong $why) (wrong wrong 0 ())))

(= (mm0-math:first $level $tokens)
   (case $tokens
     ((() (mm0-math:wrong FormulaEnds))
      ((cons "(" $more)
       (let ($e $s $_n $rest) (mm0-math:expression 0 $more)
         (case $rest (((cons ")" $behind) ($e $s (mm0-math:max) $behind)) ($_ (mm0-math:wrong (Expected ")")))))))
      ((cons $t $more)
       (case (collapse (mm0-math:meaning $t))
         ((() (mm0-math:wrong (Unknown $t)))
          (((Var $s)) ((Var $t) $s (mm0-math:max) $more))
          (((Applied $f $parts $s $n))
           (if (< $n $level) (mm0-math:wrong (NotExpected $t)) (mm0-math:applied $f $parts $s $n $more)))
          ($_ (mm0-math:wrong (NotRead (TwoReadings $t))))))))))
; What the token T can be where an expression begins. A variable hides a term that has its name.
(= (mm0-math:meaning $t) (match &mm0-math:declared (Variable $t $s) (Var $s)))
(= (mm0-math:meaning $t) (match &mm0-math:declared (Begins $t $f $parts $s $n) (Applied $f $parts $s $n)))
(= (mm0-math:meaning $t)
   (match &mm0-math:declared (Term $t $places $s)
     (if (== (mm0-math:the (Variable $t $x) $x) none)
         (Applied $t $places $s (if (== $places ()) (mm0-math:max) 1024)) (empty))))
(= (mm0-math:applied $t $parts $s $n $tokens)
   (let* ((($found $rest) (mm0-math:arguments $parts $tokens)) ($sorted (msort $found))
          ($args (map-atom $sorted $numbered (let ($_i $e) $numbered $e))))
     ((App $t $args) $s $n $rest)))
; ((I EXPRESSION) ...) and the tokens behind them.
(= (mm0-math:arguments $parts $tokens)
   (case $parts
     ((() (() $tokens))
      ((cons (Constant $c) $more)
       (case $tokens
         (((cons $c $rest) (mm0-math:arguments $more $rest))
          ($_ (let $_no (checker:is-wrong (Expected $c)) (() ()))))))
      ((cons (Argument $i $s $level) $more)
       (let* ((($e $from $_n $rest) (mm0-math:expression $level $tokens)) ($arg (mm0-math:coerce $e $from $s))
              (($args $behind) (mm0-math:arguments $more $rest)))
         ((cons ($i $arg) $args) $behind))))))

; The operators behind the expression E, as far as they fit at a place of this level.
(= (mm0-math:operators $level $e $s $n $tokens)
   (case $tokens
     (((cons $c $more)
       (case (mm0-math:the (Operator $c $t $s1 $s2 $r $m $left $right) (Of $t $s1 $s2 $r $m $left $right))
         ((none ($e $s $n $tokens))
          ((Of $t $s1 $s2 $r $m $left $right)
           (if (< $m $level) ($e $s $n $tokens)
               (let* (($_low (if (< $n $left) (mm0-math:not-read (LowOperand $c)) true))
                      (($e2 $from $_n $rest) (mm0-math:expression $right $more))
                      ($a (mm0-math:coerce $e $s $s1)) ($b (mm0-math:coerce $e2 $from $s2)))
                 (mm0-math:operators $level (App $t ($a $b)) $r $m $rest)))))))
      ($_ ($e $s $n $tokens)))))

; There is one way at most between two sorts, and from a sort to a provable one. So the ways end.
(= (mm0-math:coerce $e $s $goal)
   (case (collapse (mm0-math:reached $e $s $goal))
     (((cons $found $_none) $found) (() (checker:is-wrong (NotOfSort $s $goal))))))
(= (mm0-math:reached $e $s $goal)
   (if (if (== $goal provable) (== (mm0-math:the (Sort $s $provable) $provable) true) (== $s $goal)) $e (empty)))
(= (mm0-math:reached $e $s $goal)
   (match &mm0-math:declared (Coercion $s $next $t) (mm0-math:reached (App $t ($e)) $next $goal)))

; ---- Delimiters, notations and coercions.
(= (mm0-math:delimiter $side $text)
   (let* (($_all (map-atom (str:split-whitespace (mm0-spec:inside $text)) $d
                   (if (or (> (str:byte-length $d) 1) (str:is-all-in word $d)) (mm0-math:not-read (Delimiter $d))
                       (mm0-math:declare (Delimiter $side $d)))))
          ($_before (collapse (match &mm0-math:declared (Level $c $_n) (mm0-math:one-token $c)))))
     true))
(= (mm0-math:one-token $c)
   (if (and (== (mm0-math:tokens $c) ($c)) (not (mm0-math:in $c ("(" ")")))) true (mm0-math:not-read (Constant $c))))

; The constant in TEXT, with its level and how it is used.
(= (mm0-math:constant $text $level $how)
   (case (str:split-whitespace (mm0-spec:inside $text))
     (((cons $c ())
       (let* (($n (mm0-math:level $level)) ($_token (mm0-math:one-token $c)) ($_level (mm0-math:has-level $c $n))
              ($_max (if (and (== $n (mm0-math:max)) (mm0-math:in $how (Operator Behind)))
                         (checker:is-wrong (NoMax $c)) true))
              ($_use (mm0-math:used $c $how)))
         $c))
      ($_ (checker:is-wrong (NotOneToken $text))))))
(= (mm0-math:level $level)
   (case $level
     (((Mm0Max) (mm0-math:max))
      ((Mm0IsLevel $digits)
       (let $n (str:string->number $digits)
         (if (< $n 65530) $n (let $_no (mm0-math:not-read (Level $digits)) (mm0-math:max))))))))
(= (mm0-math:has-level $c $n)
   (case (mm0-math:the (Level $c $m) $m)
     ((none (mm0-math:declare (Level $c $n))) ($n true) ($_ (mm0-math:not-read (TwoLevels $c))))))
; Two uses of one constant that do not go together.
(= (mm0-math:clashes)
   ((Prefix Prefix) (Operator Operator) (First First) (First Prefix) (First Operator) (First Behind)))
(= (mm0-math:used $c $how)
   (let* (($clashes (mm0-math:clashes)) ($others (collapse (match &mm0-math:declared (Use $c $other) $other)))
          ($wrong (collapse (let $other (superpose $others)
                    (if (or (mm0-math:in ($how $other) $clashes) (mm0-math:in ($other $how) $clashes)) $other (empty))))))
     (if (== $wrong ()) (mm0-math:declare (Use $c $how)) (mm0-math:not-read (TwoUses $c)))))
(= (mm0-math:goes $n $side)
   (case (mm0-math:the (Side $n $other) $other)
     ((none (mm0-math:declare (Side $n $side))) ($side true) ($_ (mm0-math:not-read (TwoSides $n))))))

(= (mm0-math:prefix $t $text $level)
   (case (mm0-math:the (Term $t $places $s) (Applied $places $s))
     ((none (checker:is-wrong (UnknownTerm $t)))
      ((Applied $places $s)
       (let* (($c (mm0-math:constant $text $level Prefix)) ($n (mm0-math:level $level))
              ($parts (mm0-math:ending $places $n)) ($_side (if (== $parts ()) true (mm0-math:goes $n Right))))
         (mm0-math:declare (Begins $c $t $parts $s $n)))))))
; The last place has this level.
(= (mm0-math:ending $places $n)
   (case $places
     ((() ()) ((cons (Argument $i $s $_max) ()) ((Argument $i $s $n)))
      ((cons $place $more) (cons $place (mm0-math:ending $more $n))))))
(= (mm0-math:infix $side $t $text $level)
   (case (mm0-math:the (Term $t $places $s) (Applied $places $s))
     ((none (checker:is-wrong (UnknownTerm $t)))
      ((Applied ((Argument 0 $s1 $_m1) (Argument 1 $s2 $_m2)) $s)
       (let* (($c (mm0-math:constant $text $level Operator)) ($n (mm0-math:level $level)) ($_side (mm0-math:goes $n $side)))
         (mm0-math:declare
           (if (== $side Left) (Operator $c $t $s1 $s2 $s $n $n (+ $n 1)) (Operator $c $t $s1 $s2 $s $n (+ $n 1) $n)))))
      ($_ (checker:is-wrong (NotBinary $t))))))
(= (mm0-math:notation $t $names $literals)
   (case (mm0-math:the (Term $t $places $s) (Applied $places $s))
     ((none (checker:is-wrong (UnknownTerm $t)))
      ((Applied $places $s)
       (case $literals
         (((cons (Mm0Constant $text $level) $more)
           (let* (($c (mm0-math:constant $text $level First)) ($n (mm0-math:level $level))
                  ($parts (mm0-math:parts $more $names $places $n Inside))
                  ($numbers (mm0-math:numbers $parts)) ($all (mm0-math:numbers $places)))
             (if (== (msort $numbers) $all) (mm0-math:declare (Begins $c $t $parts $s $n))
                 (mm0-math:not-read (Arguments $t)))))
          ($_ (mm0-math:not-read (NoConstantFirst $t)))))))))
(= (mm0-math:numbers $parts)
   (collapse (let $part (superpose $parts) (case $part (((Argument $i $_s $_n) $i) ($_ (empty)))))))
; HOW is Behind if an argument stands before these literals, or else Inside, and N the level of the first constant.
(= (mm0-math:parts $literals $names $places $n $how)
   (case $literals
     ((() (let $_side (if (== $how Behind) (mm0-math:goes $n Right) true) ()))
      ((cons (Mm0Constant $text $level) $more)
       (let* (($c (mm0-math:constant $text $level $how)) ($rest (mm0-math:parts $more $names $places $n Inside)))
         (cons (Constant $c) $rest)))
      ((cons (Mm0Argument $name) $more)
       (let* (($place (mm0-math:place-of (mm0-spec:name $name) $names $places))
              ($level (case $more
                        ((() $n) ((cons (Mm0Constant $_text $next) $_more) (+ (mm0-math:level $next) 1))
                         ($_ (mm0-math:max)))))
              ($rest (mm0-math:parts $more $names $places $n Behind)))
         (case $place (((Argument $i $s $_max) (cons (Argument $i $s $level) $rest)) ($_ $rest))))))))
(= (mm0-math:place-of $x $names $places)
   (case ($names $places)
     ((((cons $x $_names) (cons $place $_places)) $place)
      (((cons $_other $names2) (cons $_place $places2)) (mm0-math:place-of $x $names2 $places2))
      ($_ (checker:is-wrong (Unknown $x))))))

(= (mm0-math:coercion $t $s1 $s2)
   (if (mm0-math:joined $s1 none $s2) (mm0-math:not-read (TwoWays $s1 $s2))
       (let* (($_new (mm0-math:declare (Coercion $s1 $s2 $t)))
              ($_all (collapse (match &mm0-math:declared (Sort $s $_provable) (mm0-math:one-provable $s))))) true)))
(= (mm0-math:one-provable $s)
   (if (> (size-atom (collapse (mm0-math:reached (Var $s) $s provable))) 1) (mm0-math:not-read (TwoProvable $s)) true))
; Whether there is a way from A to B that does not begin with the sort FROM.
(= (mm0-math:joined $a $from $b)
   (if (== $a $b) true
       (let $ways (collapse (let $next (mm0-math:beside $a)
                    (if (== $next $from) (empty) (if (mm0-math:joined $next $a $b) $next (empty)))))
         (not (== $ways ())))))
(= (mm0-math:beside $s) (match &mm0-math:declared (Coercion $s $next $_t) $next))
(= (mm0-math:beside $s) (match &mm0-math:declared (Coercion $next $s $_t) $next))
