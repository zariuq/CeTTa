; The rules of a definition as the rule compiler (tools/rulec) reads them, to be compiled to C.
;
;   (definition:write-rules MODULE RULES BINDINGS)
;
; reads the theory Definition of the module file MODULE, with the modules it imports, and writes two files: RULES, the
; constructors and rules as atoms, one a line, and BINDINGS, how the data are held and what the built-in relations are.
; A judgment is a constructor that heads the left side of a rewrite
;
;   "N". x:S, .. | premises |- J(a, ..) ~> r
;
; A premise is a call K(b, ..) ~> t, or a query of one of the built-in relations below.  The answer is
; (definition:rules CONSTRUCTORS RULES LOOP), the numbers of both, and LOOP the judgment that ask/2 runs as a loop of
; tail calls, or none; or (definition:refused ((RULE WHAT ..) ..)): a constructor the theory does not declare or with
; another number of arguments, a term or a variable of another sort than its place has, a relation that is not built
; in, equations between terms, which the rule compiler does not take, or a file that cannot be read.
;
; The compiled rules have one sort of data, held as MeTTa atoms: a constructor C of n > 0 arguments is the atom (C ..), a
; constructor without arguments the integer its name spells where its sort is Integer, the string of its name where
; its sort is Text, and the symbol of its name elsewhere.  A value of a sort whose constructors are such names may
; therefore be any name, integer or text of a program, not only one the rules mention.  A judgment J of n arguments
; is named J/n.
!(import! &self (library lib_module))
!(import! &self (library module_files))
!(import! &self fs)
!(import! &self str)

; ── the built-in relations of definitions ────────────────────────────────────────────────────────
; (condition SORTS MEANING): every argument is known, and the relation holds or does not;
; (function SORTS OPERATION MEANING): the last argument is the one value that the others determine.
; Disequality is one relation on the values of every sort; a relation has one signature, so it has a name per sort.
(= (definition:relation $name)
   (case $name
     (("different"     (condition ("Atom" "Atom") "the two values differ"))
      ("distinct"      (condition ("Name" "Name") "the two values differ"))
      ("int-different" (condition ("Integer" "Integer") "the two values differ"))
      ("int-add"      (function ("Integer" "Integer" "Integer") "definition_int_add" "the sum of two integers"))
      ("int-subtract" (function ("Integer" "Integer" "Integer") "definition_int_subtract" "the difference of two integers"))
      ("int-multiply" (function ("Integer" "Integer" "Integer") "definition_int_multiply" "the product of two integers"))
      ("int-modulo"   (function ("Integer" "Integer" "Integer") "definition_int_modulo"
                        "the remainder of the division rounded down, the divisor not 0"))
      ("int-exact-divide" (function ("Integer" "Integer" "Integer") "definition_int_exact_divide"
                         "exact quotient of a multiple by a nonzero divisor"))
      ("int-and" (function ("Integer" "Integer" "Integer") "definition_int_and"
                         "conjunction of signed bit strings"))
      ("int-or" (function ("Integer" "Integer" "Integer") "definition_int_or"
                         "disjunction of signed bit strings"))
      ("int-xor" (function ("Integer" "Integer" "Integer") "definition_int_xor"
                         "exclusive disjunction of signed bit strings"))
      ("int-shift-left" (function ("Integer" "Integer" "Integer") "definition_int_shift_left"
                         "left shift by a natural count"))
      ("int-shift-right" (function ("Integer" "Integer" "Integer") "definition_int_shift_right"
                         "arithmetic right shift by a natural count"))
      ("int-bit-length" (function ("Integer" "Integer") "definition_int_bit_length"
                         "number of bits in the magnitude, zero for zero"))
      ("name-after"      (function ("Name" "Name") "definition_name_after" "another name; two names have different ones"))
      ("text-of-name"    (function ("Name" "Text") "definition_text_of_name" "the characters of a name"))
      ("text-of-integer" (function ("Integer" "Text") "definition_text_of_integer" "the decimal numeral of an integer"))
      ("text-append"     (function ("Text" "Text" "Text") "definition_text_append" "the concatenation of two texts"))
      ("text-quoted"     (function ("Text" "Text") "definition_text_quoted"
                           "the text between quotation marks, a mark or a backslash in it behind a backslash"))
      ("int-less"     (function ("Integer" "Integer" "Bool") "definition_int_less"
                        "tt where the first integer is less than the second, else ff"))
      ($other         (none)))))

; ── lists ────────────────────────────────────────────────────────────────────────────────────────
(= (dr:length LNil) 0)
(= (dr:length (LCons $x $xs)) (+ 1 (dr:length $xs)))
(= (dr:append LNil $ys) $ys)
(= (dr:append (LCons $x $xs) $ys) (LCons $x (dr:append $xs $ys)))
(= (dr:has $x LNil) False)
(= (dr:has $x (LCons $y $ys)) (if (== $x $y) True (dr:has $x $ys)))
(= (dr:last (LCons $x LNil)) (LNil $x))
(= (dr:last (LCons $x (LCons $y $ys))) (let ($front $z) (dr:last (LCons $y $ys)) ((LCons $x $front) $z)))
(= (dr:from-tuple $xs) (if (== $xs ()) LNil (let ($x $rest) (decons-atom $xs) (LCons $x (dr:from-tuple $rest)))))
; one atom a line: a newline in a text of the rules is written \n
(= (dr:line $atom) (str:join "\\n" (str:split "\n" (repr $atom))))
(= (dr:lines LNil) ())
(= (dr:lines (LCons $atom $atoms)) (cons-atom (dr:line $atom) (dr:lines $atoms)))
(= (dr:text $atoms) (str:concat (str:join "\n" (dr:lines $atoms)) "\n"))
(= (dr:name $c $n) (str:concat $c (str:concat "/" (repr $n))))
(= (dr:numbered $text $n) (str:concat $text (repr $n)))

; ── the signature, kept in a space ───────────────────────────────────────────────────────────────
; (constructor NAME ARITY SORT SORTS), (judgment NAME ARITY SORT SORTS), (asked NAME) a built-in relation the rules
; query, (constant) some rule compares with a constant, (repeated) some rule holds a variable twice where it reads,
; (wrong RULE WHAT ..) what a rule may not say
(= (dr:sorts LNil) LNil)
(= (dr:sorts (LCons (TermSimple $x (TBase $sort)) $rest)) (LCons $sort (dr:sorts $rest)))
(= (dr:declare $s LNil) done)
(= (dr:declare $s (LCons (GrammarRuleV2 $c $sort $params $syntax $eval $algebra) $rest))
   (let* (($n (dr:length $params)) ($sorts (dr:sorts $params))
          ($_1 (if (== (collapse (match $s (constructor $c $m $t $ts) $m)) ()) done (add-atom $s (wrong "Terms" $c "is declared twice" $n))))
          ($_2 (add-atom $s (constructor $c $n $sort $sorts))))
     (dr:declare $s $rest)))
(= (dr:once $s $atom) (if (== (collapse (match $s $atom found)) ()) (add-atom $s $atom) done))
(= (dr:judgments $s LNil) done)
(= (dr:judgments $s (LCons (ScopedRewriteRuleV1 $name $vars $premises (PApp $j $args) $r $b) $rest))
   (let $n (dr:length $args)
     (let $_ (case (collapse (match $s (constructor $j $n $sort $sorts) (judgment $j $n $sort $sorts)))
               ((() (add-atom $s (wrong $name $j "takes another number of arguments" $n)))
                ($found (dr:once $s (car-atom $found)))))
       (dr:judgments $s $rest))))

; ── terms ────────────────────────────────────────────────────────────────────────────────────────
; (dr:term S AT SORT TERM STATE) is (TERM' STATE'), the term for the compiler, AT being (rule NAME CONTEXT).  In the state plain every place of a
; variable keeps the variable.  In (apart SEEN NEXT QUERIES) the second place of a variable gets a name of its own,
; and QUERIES gains the pair to compare.
(= (dr:spelled $c $n $sort)
   (if (== $n 0)
       (if (== $sort "Text") (str:concat "\"" (str:concat $c "\"")) $c)
       (str:concat "(" (str:concat $c (str:concat " " (str:concat (repr $n) ")"))))))
(= (dr:sort-of LNil $x) "no variable")
(= (dr:sort-of (LCons (TypeBinding $y (TBase $sort)) $rest) $x) (if (== $x $y) $sort (dr:sort-of $rest $x)))
(= (dr:check $s $name $what $found $expected)
   (if (== $found $expected) done (add-atom $s (wrong $name $what $found "in a place of sort" $expected))))
(= (dr:term $s (rule $name $context) $sort (FVar $x) $state)
   (let* (($found (dr:sort-of $context $x)) ($_ (dr:check $s $name $x $found $sort)))
     (case $state
       (((apart $seen $next $queries)
         (if (dr:has $x $seen)
             (let* (($y (dr:numbered "%same" $next)) ($next1 (+ $next 1)))
               ((FVar $y) (apart $seen $next1 (LCons ($x $y) $queries))))
             ((FVar $x) (apart (LCons $x $seen) $next $queries))))
        ($plain ((FVar $x) $plain))))))
(= (dr:term $s (rule $name $context) $sort (PApp $c $args) $state)
   (let $n (dr:length $args)
     (case (collapse (match $s (constructor $c $n $found $sorts) ($found $sorts)))
       ((() (let $_ (add-atom $s (wrong $name $c "is not declared with this number of arguments" $n)) ((PApp $c LNil) $state)))
        ($declared
         (let* ((($found $sorts) (car-atom $declared))
                ($_ (dr:check $s $name $c $found $sort))
                ($spelled (dr:spelled $c $n $found))
                (($terms $state1) (dr:terms $s (rule $name $context) $sorts $args $state)))
           ((PApp $spelled $terms) $state1)))))))
(= (dr:terms $s $at LNil LNil $state) (LNil $state))
(= (dr:terms $s $at (LCons $sort $sorts) (LCons $x $xs) $state)
   (let* ((($y $state1) (dr:term $s $at $sort $x $state)) (($ys $state2) (dr:terms $s $at $sorts $xs $state1)))
     ((LCons $y $ys) $state2)))
(= (dr:same $s LNil) LNil)
(= (dr:same $s (LCons ($x $y) $rest))
   (let $_ (dr:once $s (repeated))
     (dr:append (dr:same $s $rest) (LCons (RelationQuery "same" (LCons (FVar $x) (LCons (FVar $y) LNil))) LNil))))

; ── premises ─────────────────────────────────────────────────────────────────────────────────────
(= (dr:premises $s $at LNil $next) (LNil $next))
(= (dr:premises $s $at (LCons $p $ps) $next)
   (let* ((($first $next1) (dr:premise $s $at $p $next)) (($more $next2) (dr:premises $s $at $ps $next1)))
     ((dr:append $first $more) $next2)))
(= (dr:premise $s (rule $name $context) (Congruence (PApp $j $args) $t) $next)
   (let $n (dr:length $args)
     (case (collapse (match $s (judgment $j $n $sort $sorts) ($sort $sorts)))
       ((() (let $_ (add-atom $s (wrong $name $j "is no judgment of this number of arguments" $n)) (LNil $next)))
        ($found (let ($sort $sorts) (car-atom $found)
                  (dr:called $s (rule $name $context) (dr:name $j $n) $sorts $args $sort $t $next)))))))
(= (dr:premise $s (rule $name $context) (RelationQuery $relation $args) $next)
   (let $n (dr:length $args)
     (case (definition:relation $relation)
       (((condition $sorts $meaning)
         (if (== $n (size-atom $sorts))
             (let ($terms $plain) (dr:terms $s (rule $name $context) (dr:from-tuple $sorts) $args plain)
               ((LCons (dr:condition $s $relation $terms) LNil) $next))
             (let $_ (add-atom $s (wrong $name $relation "takes another number of arguments" $n)) (LNil $next))))
        ((function $sorts $operation $meaning)
         (if (== $n (size-atom $sorts))
             (let* (($_ (dr:once $s (asked $relation)))
                    (($inputs $output) (dr:last $args))
                    (($input-sorts $sort) (dr:last (dr:from-tuple $sorts))))
               (dr:called $s (rule $name $context) (dr:name $relation (- $n 1)) $input-sorts $inputs $sort $output $next))
             (let $_ (add-atom $s (wrong $name $relation "takes another number of arguments" $n)) (LNil $next))))
        ($other (let $_ (add-atom $s (wrong $name $relation "is no built-in relation" $n)) (LNil $next)))))))
; a call: what its target names first is bound by it; a second place of one variable in the target is compared after it
(= (dr:called $s $at $judgment $sorts $args $sort $t $next)
   (let* ((($inputs $plain) (dr:terms $s $at $sorts $args plain))
          (($target (apart $seen $next1 $queries)) (dr:term $s $at $sort $t (apart LNil $next LNil))))
     ((LCons (Congruence (PApp $judgment $inputs) $target) (dr:same $s $queries)) $next1)))
; a value differs from a constant when its constructor is another one, which the choice of the rule often shows
(= (dr:condition $s $relation $terms)
   (case $terms
     (((LCons $x (LCons (PApp $c LNil) LNil)) (dr:apart $s $x (PApp $c LNil)))
      ((LCons (PApp $c LNil) (LCons $x LNil)) (dr:apart $s $x (PApp $c LNil)))
      ($other (let $_ (dr:once $s (asked $relation)) (RelationQuery $relation $terms))))))
(= (dr:apart $s $x $c) (let $_ (dr:once $s (constant)) (RelationQuery "apart" (LCons $x (LCons $c LNil)))))

; ── rules ────────────────────────────────────────────────────────────────────────────────────────
(= (dr:variables LNil) LNil)
(= (dr:variables (LCons (TypeBinding $x $type) $rest)) (LCons (TypeBinding $x (TBase "Term")) (dr:variables $rest)))
(= (dr:fresh $n)
   (if (== $n 0) LNil (let $k (- $n 1) (dr:append (dr:fresh $k) (LCons (TypeBinding (dr:numbered "%same" $k) (TBase "Term")) LNil)))))
(= (dr:rule $s (ScopedRewriteRuleV1 $name $vars $premises (PApp $j $args) $r $b))
   (let* (($n (dr:length $args))
          ($at (rule $name $vars))
          (($sort $sorts) (car-atom (collapse (match $s (constructor $j $n $sort0 $sorts0) ($sort0 $sorts0)))))
          (($inputs (apart $seen $next $queries)) (dr:terms $s $at $sorts $args (apart LNil 0 LNil)))
          (($body $fresh) (dr:premises $s $at $premises $next))
          (($result $plain) (dr:term $s $at $sort $r plain))
          ($context (dr:append (dr:variables $vars) (dr:fresh $fresh)))
          ($goals (dr:append (dr:same $s $queries) $body))
          ($head (dr:name $j $n)))
     (ScopedRewriteRuleV1 $name $context $goals (PApp $head $inputs) $result RuleBindingNone)))
(= (dr:rules $s LNil) LNil)
(= (dr:rules $s (LCons $rule $rest)) (let $written (dr:rule $s $rule) (LCons $written (dr:rules $s $rest))))

; The judgment that ask/2 runs as a loop, or none.  A judgment is in the place of a loop when ask/2 is, or when a rule
; of such a judgment ends with its call, the rule's value, or with its call before such a last call; it is a loop when
; a rule of it ends with a call of itself.  Between two turns nothing but the loop's arguments is needed.
(= (dr:loops $rules) (dr:loop-from (LCons "ask/2" LNil) LNil $rules))
(= (dr:loop-from LNil $seen $rules) none)
(= (dr:loop-from (LCons $j $rest) $seen $rules)
   (if (dr:has $j $seen) (dr:loop-from $rest $seen $rules)
       (let $next (dr:ends $j $rules)
         (if (and (dr:has $j (dr:lasts $j $rules)) (dr:in-place $j $rules)) $j
             (dr:loop-from (dr:append $rest $next) (LCons $j $seen) $rules)))))
; every call of it stands in such a place
(= (dr:in-place $j LNil) True)
(= (dr:in-place $j (LCons (ScopedRewriteRuleV1 $name $vars $premises $l $r $b) $rest))
   (if (dr:in-place-in $j $premises (dr:last-calls $premises $r)) (dr:in-place $j $rest) False))
(= (dr:in-place-in $j $premises $places) (== (dr:times $j (dr:calls $premises)) (dr:times $j $places)))
(= (dr:calls LNil) LNil)
(= (dr:calls (LCons $p $ps)) (case $p (((Congruence (PApp $j $args) $t) (LCons $j (dr:calls $ps))) ($query (dr:calls $ps)))))
(= (dr:times $j LNil) 0)
(= (dr:times $j (LCons $x $xs)) (if (== $x $j) (+ 1 (dr:times $j $xs)) (dr:times $j $xs)))
(= (dr:lasts $j LNil) LNil)
(= (dr:lasts $j (LCons (ScopedRewriteRuleV1 $name $vars $premises (PApp $head $args) $r $b) $rest))
   (if (== $j $head) (dr:append (dr:last-call $premises $r) (dr:lasts $j $rest)) (dr:lasts $j $rest)))
(= (dr:ends $j LNil) LNil)
(= (dr:ends $j (LCons (ScopedRewriteRuleV1 $name $vars $premises (PApp $head $args) $r $b) $rest))
   (if (== $j $head) (dr:append (dr:last-calls $premises $r) (dr:ends $j $rest)) (dr:ends $j $rest)))
; the judgment of a rule's last call, where the call's value is the rule's; and with the call before it
(= (dr:last-call LNil $r) LNil)
(= (dr:last-call (LCons $p LNil) $r) (case $p (((Congruence (PApp $j $args) $r) (LCons $j LNil)) ($other LNil))))
(= (dr:last-call (LCons $p (LCons $q $ps)) $r) (dr:last-call (LCons $q $ps) $r))
(= (dr:last-calls $premises $r)
   (let $last (dr:last-call $premises $r) (if (== $last LNil) LNil (dr:append $last (dr:call-before $premises)))))
(= (dr:call-before (LCons $p LNil)) LNil)
(= (dr:call-before (LCons $p (LCons $q LNil))) (case $p (((Congruence (PApp $j $args) (FVar $x)) (LCons $j LNil)) ($other LNil))))
(= (dr:call-before (LCons $p (LCons $q (LCons $o $ps)))) (dr:call-before (LCons $q (LCons $o $ps))))

; ── the two files ────────────────────────────────────────────────────────────────────────────────
(= (dr:params $n)
   (if (== $n 0) LNil (let $k (- $n 1) (dr:append (dr:params $k) (LCons (TermSimple (dr:numbered "x" $k) (TBase "Term")) LNil)))))
(= (dr:constructor $name $n) (GrammarRuleV2 $name "Term" (dr:params $n) LNil EvalNone AlgebraNone))
(= (dr:constructors $s)
   (collapse (match $s (constructor $c $n $sort $sorts)
     (if (== (collapse (match $s (judgment $c $n $sort $sorts) found)) ())
         (let $name (dr:spelled $c $n $sort) (dr:constructor $name $n)) (empty)))))
(= (dr:judged $s) (collapse (match $s (judgment $j $n $sort $sorts) (let $name (dr:name $j $n) (dr:constructor $name $n)))))
(= (dr:functions $s)
   (collapse (match $s (asked $relation)
     (case (definition:relation $relation)
       (((function $sorts $operation $meaning)
         (let* (($n (- (size-atom $sorts) 1)) ($name (dr:name $relation $n))) (dr:constructor $name $n)))
        ($other (empty)))))))
(= (dr:declared $judgments)
   (if (== $judgments ()) ()
       (let ((GrammarRuleV2 $name $sort $params $syntax $eval $algebra) $rest) (decons-atom $judgments)
         (cons-atom (Judgment $name) (dr:declared $rest)))))
; (test ..) is written as data: test is also an operation of PeTTa
(= (dr:test $relation $component $meaning) (cons-atom test ($relation $relation ($component) "trusted" $meaning)))
(= (dr:bindings $s $loop)
   (union-atom
     (union-atom
       (cons-atom (rep "Term" atoms "other integer" "other string" "other symbol" "other expression" "()")
         (if (== (collapse (match $s (repeated) found)) ()) ()
             ((dr:test "same" term-equal "two places of one variable hold the same value"))))
       (union-atom
         (if (== $loop none)
             ((region "ask/2" "ask/2" "trusted" "the rules are pure: what a query allocates and its reply does not reach is garbage"))
             ())
         (if (== (collapse (match $s (constant) found)) ()) ()
             ((dr:test "apart" ctor-different "a value differs from a constant when its constructor is another one")))))
     (collapse (match $s (asked $relation)
       (case (definition:relation $relation)
         (((condition $sorts $meaning) (dr:test $relation term-different $meaning))
          ((function $sorts $operation $meaning)
           (let $name (dr:name $relation (- (size-atom $sorts) 1)) (block $name $name $operation "trusted" $meaning)))))))))

(= (dr:write $name $theory $terms $rewrites $rules-path $bindings-path)
   (let* (($s (new-space))
          ($_1 (dr:declare $s $terms))
          ($_2 (dr:judgments $s $rewrites)))
     (case (collapse (match $s (wrong $rule $what $how $n) ($rule $what $how $n)))
       ((() (let $rules (dr:rules $s $rewrites)
              (case (union-atom (collapse (match $s (wrong $rule $what $how $n) ($rule $what $how $n)))
                                (collapse (match $s (wrong $rule $what $how $n $m) ($rule $what $how $n $m))))
                ((() (dr:finish $s $name $theory $rules $rules-path $bindings-path))
                 ($wrong (definition:refused $wrong))))))
        ($wrong (definition:refused $wrong))))))
(= (dr:finish $s $name $theory $rules $rules-path $bindings-path)
   (let* (($open (collapse (dr:constructor (superpose ("other integer" "other string" "other symbol" "other expression" "()")) 0)))
          ($judged (union-atom (dr:judged $s) (dr:functions $s)))
          ($constructors (union-atom (union-atom (dr:constructors $s) $open) $judged))
          ($header ((wire-module $name $theory) (TypeDecl "Term" CarrierAst)))
          ($entries ((Entry "initial/0") (Entry "load/2") (Entry "ask/2")))
          ($before (union-atom $header (union-atom $constructors (union-atom (dr:declared $judged) $entries))))
          ($count (size-atom $constructors))
          ($rule-count (dr:length $rules))
          ($loop (dr:loops $rules))
          ($end (LCons (wire-end 1 $count 0 $rule-count) LNil))
          ($_1 (fs:write $rules-path (str:concat (dr:text (dr:from-tuple $before)) (str:concat (dr:text $rules) (dr:text $end)))))
          ($_2 (fs:write $bindings-path (dr:text (dr:from-tuple (dr:bindings $s $loop))))))
     (definition:rules $count $rule-count $loop)))

(= (definition:write-rules $path $rules-path $bindings-path)
   (let* (($reader (langdef:load-baked-parser "module-core-reader"))
          ($read (collapse (module-files:read-with-imports $reader $path)))
          ($closed (langdef:close-parser $reader)))
     (case $read
       ((((ModuleFilesV1 $module $catalog)) (dr:assembled $path $module $catalog $rules-path $bindings-path))
        ($other (definition:refused (("the module or one it imports cannot be read" $path))))))))
(= (dr:assembled $path $module $catalog $rules-path $bindings-path)
   (let* (($theory "Definition")
          ($assembled (module:assemble $module $theory LNil $catalog OriginViewV1 "definition")))
     (case (collapse (module:core $assembled $theory))
       ((((LanguageDefV2 $name $types $terms LNil $rewrites))
         (dr:write $name $theory $terms $rewrites $rules-path $bindings-path))
        (((LanguageDefV2 $name $types $terms $equations $rewrites))
         (let $n (dr:length $equations) (definition:refused (("Equations" "are not compiled" $n)))))
        ($other (definition:refused (("the theory Definition cannot be put together" $path $assembled))))))))
