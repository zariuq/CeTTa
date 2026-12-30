; A program for Relay.
;
; Relay runs the unfolded program in the same way as PeTTa: a let or a case that no
; value fits has no answer, all equations that fit answer, and a value is not
; evaluated again. What differs stands here.
;
; Few functions of PeTTa are Relay's own. The others come with the program as
; equations, from the inferences of the definition, see asked.metta.

; ---- what Relay has ----
; The functions of langdef/basis/Host.module that Relay answers in the same way for
; all operands for which PeTTa has an answer. Where PeTTa stops with an error, as in
; (+ a 1), Relay leaves the call as it is. (== 2 2.0) is False there and True in
; PeTTa. / gives fractions, % has the sign of the first operand, and the words on
; lists differ for what is no list.
(= (relay:functions $theory)
   (gslt:append (gslt:tuple-list (quote ("+" "-" "*" "<" ">" "<=" ">=" "==" "abs-math" "sqrt-math" "log-math" "sin-math" "cos-math" "tan-math" "asin-math" "acos-math" "atan-math" "isnan-math" "isinf-math" "copy_term" "=alpha" "@map-atom" "@filter-atom" "@foldl-atom")))
     (relay:names (relay:in-words))))
(= (relay:names LNil) LNil)
(= (relay:names (LCons ($word $name $equation) $rest)) (LCons $word (relay:names $rest)))
; Others are an expression there: (WORD NAME EQUATION), and WORD is written as NAME.
; Mostly these compute with numbers, which the definition has as binary digits and
; no program can take apart. Without an equation it is a function of Relay itself.
(= (relay:in-words)
   (LCons ("cons" "cons-atom" "")
   (LCons ("cons-atom" "cons-atom" "")
   (LCons ("@decons" "decons-atom" "")
   (LCons ("repr" "petta-repr" "(= (petta-repr $x) (repr (petta-printable $x)))")
   (LCons ("length" "length" "(= (length $xs) (size-atom $xs))")
   (LCons ("size-atom" "petta-size" "(= (petta-size $x) (if (== (get-metatype $x) Expression) (size-atom $x) ()))")
   (LCons ("index-atom" "petta-index" "(= (petta-index $xs $i) (case (< $i 0) ((False (if (< $i (size-atom $xs)) (index-atom $xs $i) (empty))) ($_ (empty)))))")
   (LCons ("%" "petta-mod" "(= (petta-mod $a $b) (let $r (% $a $b) (if (< (* $r $b) 0) (+ $r $b) $r)))")
   (LCons ("/" "petta-div" "(= (petta-div $a $b) (if (== (* $b (/ $a $b)) (* 1.0 $a)) (/ $a $b) (if (== (% $a $b) 0) (/ $a $b) (/ (* 1.0 $a) $b))))")
   (LCons ("min" "min" "(= (min $a $b) (if (< $b $a) $b $a))")
   (LCons ("max" "max" "(= (max $a $b) (if (< $b $a) $a $b))")
   (LCons ("min-atom" "petta-least" "(= (petta-least $xs) (let ($x $more) (decons-atom $xs) (foldl-atom $more $x $a $b (if (< $b $a) $b $a))))")
   (LCons ("max-atom" "petta-greatest" "(= (petta-greatest $xs) (let ($x $more) (decons-atom $xs) (foldl-atom $more $x $a $b (if (< $a $b) $b $a))))")
   (LCons ("pow-math" "petta-power" "(= (petta-power $a $n) (if (== $n 0) (+ 1 (* 0 $a)) (if (< $n 0) (pow-math $a $n) (if (== (% $n 2) 0) (petta-power (* $a $a) (/ $n 2)) (if (== (% $n 2) 1) (* $a (petta-power $a (- $n 1))) (pow-math $a $n))))))")
   (LCons ("floor-math" "petta-floor" "(= (petta-floor $x) (petta-whole-of (floor-math $x)))")
   (LCons ("ceil-math" "petta-ceiling" "(= (petta-ceiling $x) (petta-whole-of (ceil-math $x)))")
   (LCons ("trunc-math" "petta-truncated" "(= (petta-truncated $x) (petta-whole-of (trunc-math $x)))")
   (LCons ("round-math" "petta-rounded" "(= (petta-rounded $x) (petta-whole-of (round-math $x)))")
   (LCons ("!=" "!=" "(= (!= $a $b) (if (== $a $b) False True))")
   (LCons ("msort" "msort" "(= (msort $xs) (sequence:sort $xs))")
   (LCons ("is-expr" "is-expr" "(= (is-expr $x) (== (get-metatype $x) Expression))")
   (LCons ("is-var" "is-var" "(= (is-var $x) (== (get-metatype $x) Variable))") LNil)))))))))))))))))))))))
(= (relay:in-relay $word) (relay:name-of $word (relay:in-words)))
(= (relay:name-of $word LNil) $word)
(= (relay:name-of $word (LCons ($here $name $equation) $rest)) (if (== $here $word) $name (relay:name-of $word $rest)))
(= (relay:word-equations LNil) LNil)
(= (relay:word-equations (LCons ($word $name $equation) $rest)) (let $more (relay:word-equations $rest) (if (== $equation "") $more (LCons ($name $equation) $more))))
; SAME is what the language has in common with Host.module, see program:in-common.
(= (relay:has $theory $words $same) (let $own (relay:functions $theory) (relay:part $own $words $same)))
(= (relay:part $own $words LNil) LNil)
(= (relay:part $own $words (LCons $what $rest))
   (let $more (relay:part $own $words $rest)
     (if (case $what
           (((Function $word $count) (gslt:member $word $own))
            ((TruthOnly $word2) (gslt:member $word2 $own))
            ((Constant $constructor) (case (program:word-for $constructor $words) (((some $word3) (gslt:member $word3 $own)) ($_ False))))
            ((Term $constructor2) False)
            ($_1 True)))
         (LCons $what $more) $more)))

; ---- what a run answers ----
; The judgments of the definition without inferences, each with a function that answers
; it in Relay. Its equation comes with a program that uses it. PeTTa's remove-atom
; takes all atoms that the pattern matches, and says whether there was one.
(= (relay:run-answers)
   (gslt:tuple-list (quote (("printed" "petta-printed") ("tested" "petta-tested") ("copiedTerm" "copy_term") ("added" "petta-added") ("removed" "petta-removed") ("textParse" "petta-parsed") ("declared" "petta-declared") ("registered" "petta-registered") ("freshSpace" "petta-new-space") ("alphaSame" "petta-alpha") ("textConcat" "petta-joined")))))
(= (relay:others LNil) LNil)
(= (relay:others (LCons ($judgment $word) $rest))
   (let $more (relay:others $rest) (if (or (== $judgment "added") (== $judgment "removed")) $more (LCons ($judgment $word) $more))))
(= (relay:support)
   (LCons ("petta-parsed" "(= (petta-parsed $text) (parse $text))")
   (LCons ("petta-new-space" "(= (petta-new-space $nothing) (new-space))")
   (LCons ("petta-alpha" "(= (petta-alpha $x $y) (=alpha $x $y))")
   (LCons ("petta-joined" "(= (petta-joined $a $b) (str:concat $a $b))")
   (LCons ("petta-whole-of" "(= (petta-whole-of $x) (if (petta-float? $x) (float:to-int $x) $x))")
   (LCons ("petta-lambda?" "(= (petta-lambda? $f) (if (== (get-metatype $f) Expression) (if (== $f ()) False (== (index-atom $f 0) Lam)) False))")
   (LCons ("petta-whole?" "(= (petta-whole? $x) (if (== (get-metatype $x) Grounded) (case (% $x 1) ((0 True) ($_ False))) False))")
   (LCons ("petta-float?" "(= (petta-float? $x) (if (== (get-metatype $x) Grounded) (case (% $x 1) ((0 False) ($r (== (get-metatype $r) Grounded)))) False))")
   (LCons ("petta-text?" "(= (petta-text? $x) (if (== (get-metatype $x) Grounded) (case (get-type $x) (((Typed String) True) ($_ False))) False))")
   (LCons ("petta-name?" "(= (petta-name? $x) (== (get-metatype $x) Symbol))")
   (LCons ("petta-variable?" "(= (petta-variable? $x) (== (get-metatype $x) Variable))")
   (LCons ("petta-literal?" "(= (petta-literal? $x) (if (petta-name? $x) True (if (petta-whole? $x) True (if (petta-float? $x) True (petta-text? $x)))))")
   (LCons ("petta-declared" "(= (petta-declared $x) (empty))")
   (LCons ("petta-registered" "(= (petta-registered $x) (case $x ((if True) (let True) (let* True) (chain True) (case True) (switch True) (match True) (add-atom True) (add-atoms True) (remove-atom True) (superpose True) (collapse True) (once True) (empty True) (progn True) (prog1 True) (eval True) (catch True) (foldall True) (forall True) ($_ False))))")
   (LCons ("petta-all" "(= (petta-all $work) (let (Page $xs $how) (take $work 1000000) (case $how ((complete (let $_ (work:cancel $work) $xs)) (more (petta-rest $xs $work)) (paused (petta-rest $xs $work)) ((fault $e) $e) ($waits (petta-waits $never))))))
(= (petta-rest $xs $work) (let $more (petta-all $work) (union-atom $xs $more)))")
   (LCons ("petta-printed" "(= (petta-printed $x) (let $_ (println! (petta-printable $x)) True))")
   (LCons ("petta-tested" "(= (petta-tested $got $expected) (let $_ (println! (petta-printable (is $got should $expected (=alpha $got $expected)))) True))")
   (LCons ("petta-added" "(= (petta-added $space $atom) (let $s (petta-space $space) (let $_ (add-atom $s $atom) True)))")
   (LCons ("petta-removed" "(= (petta-removed $space $atom) (let $s (petta-space $space) (let $p (copy_term $atom) (case (work:once (match $s $p $p)) ((Empty False) ($found (let $_ (remove-atom $s $found) (let $_ (petta-removed $s $atom) True))))))))")
   (LCons ("petta-added-data" "(= (petta-added-data $space $atom) (if (petta-code? $space $atom) (petta-stopped-at $atom) (petta-added $space $atom)))")
   (LCons ("petta-removed-data" "(= (petta-removed-data $space $atom) (if (petta-code? $space $atom) (petta-stopped-at $atom) (petta-removed $space $atom)))")
   (LCons ("petta-code?" "(= (petta-code? $space $atom) (if (== (petta-space $space) &self) (if (petta-variable? $atom) True (case $atom (((= $h $b) True) ((: $x $t) True) ($_ False)))) False))")
   ; A text waits in Relay for the values of all variables. PeTTa gives them names.
   (LCons ("petta-printable" "(= (petta-printable $x) (if (== (copy_term $x) $x) $x (let (Named $y $names) (petta-named $x ()) $y)))
(= (petta-named $x $names)
   (if (== (get-metatype $x) Variable)
       (let $n (petta-place $x $names 1)
         (let $name (str:string->symbol (str:concat \"$_\" (repr $n))) (if (< (size-atom $names) $n) (let $now (union-atom $names (cons-atom $x ())) (Named $name $now)) (Named $name $names))))
       (if (== (get-metatype $x) Expression)
           (if (== $x ()) (Named () $names)
               (let ($first $rest) (decons-atom $x)
                 (let (Named $a $more) (petta-named $first $names)
                   (let (Named $b $all) (petta-named $rest $more) (let $whole (cons-atom $a $b) (Named $whole $all))))))
           (Named $x $names))))
(= (petta-place $x $names $n) (if (== $names ()) $n (let ($first $rest) (decons-atom $names) (if (== $first $x) $n (petta-place $x $rest (+ $n 1))))))")
   (LCons ("petta-same" "(= (petta-same $a $b) (unify $a $b True False))")
   (LCons ("petta-waits" "(= (petta-waits $never) (let $_ (+ $never 0) ()))")
   (LCons ("petta-stopped-at" "(= (petta-stopped-at $atom) (let $_ (println! (stopped at an equation or a type that only a run knows $atom)) (petta-waits $never)))")
   (LCons ("petta-without" "(= (petta-without $n) (case (work:once (match &petta-equations (there $m) (if (== $m $n) $m (empty)))) ((Empty False) ($m (let $_ (petta-take $n) (let $_ (remove-atom &petta-equations (there $n)) (let $_ (petta-without $n) True)))))))")
   (LCons ("petta-space" "(= (petta-space $name) (if (== (get-metatype $name) Symbol) (case (work:once (match &petta-spaces (named $n $s) (if (== $n $name) $s (empty)))) ((Empty (let $new (new-space) (let $_ (add-atom &petta-spaces (named $name $new)) $new))) ($s $s))) $name))")
   (LCons ("petta-there" "(= (petta-there $name) (if (== (get-metatype $name) Symbol) (case (work:once (match &petta-spaces (named $n $s) (if (== $n $name) $s (empty)))) ((Empty &petta-nothing) ($s $s))) $name))") LNil))))))))))))))))))))))))))))))
; In PeTTa a space exists as soon as something is added to it, and any symbol can be
; its name. The names in the text that begin with & are bound to a space before.
(= (relay:spaces $texts)
   (let $named (gslt:dedup (gslt:collect-fields relay:space-names $texts))
     (gslt:append (relay:bound-spaces (gslt:filter-out $named (LCons "&self" (LCons "&petta-spaces" (LCons "&petta-nothing" LNil)))))
       (if (or (relay:any-says? "(petta-space " $texts) (relay:any-says? "(petta-there " $texts)) (relay:bound-spaces (LCons "&petta-spaces" (LCons "&petta-nothing" LNil))) LNil))))
(= (relay:bound-spaces LNil) LNil)
(= (relay:bound-spaces (LCons $name $names)) (LCons (gslt:formatted "!(bind! {} (new-space))" ($name)) (relay:bound-spaces $names)))
(= (relay:space-names $text) (case (program:read $text) (((Read $forms) (relay:those-of-spaces (gslt:collect-fields relay:all-tokens $forms))) ($_ LNil))))
(= (relay:those-of-spaces LNil) LNil)
(= (relay:those-of-spaces (LCons $token $tokens)) (let $more (relay:those-of-spaces $tokens) (if (relay:space-name? $token) (LCons $token $more) $more)))
(= (relay:space-name? $token) (str:starts-with $token "&"))
; The value of a variable applied to 2, 3 ... operands.
(= (relay:applications $n)
   (if (> $n 9) LNil
       (let* (($name (gslt:format "petta-apply-{}" $n)) ($shown (str:join " " (gslt:list-to-tuple (host:texts (relay:short $n 1))))))
         (LCons ($name (gslt:formatted "(= ({} $f {}) (if (petta-lambda? $f) {} ($f {})))" ($name $shown (relay:one-by-one "$f" 1 $n) $shown))) (relay:applications (+ $n 1))))))
(= (relay:short $n $i) (if (> $i $n) LNil (LCons (token (gslt:format "$x{}" $i)) (relay:short $n (+ $i 1)))))
(= (relay:one-by-one $so-far $i $n) (if (> $i $n) $so-far (relay:one-by-one (gslt:formatted "({} $x{})" ($so-far $i)) (+ $i 1) $n)))
; Those that the texts use, with what these use themselves.
(= (relay:support-for $texts) (relay:support-from (gslt:append (relay:support) (gslt:append (relay:applications 2) (relay:word-equations (relay:in-words)))) $texts LNil))

; ---- first and rest ----
; Relay has no pattern for the first element and the rest of a list. (decons-atom X)
; gives the pair of them, and for all that is no such list a value that is no pair.
;
; (some (Pair FIRST REST)) for a pattern of a list whose end is a variable, or none.
(= (relay:open $pattern)
   (case $pattern
     (((form (LCons (token "\"Expr\"") (LCons $list LNil))) (relay:open-list $list))
      ($_ (relay:open-list $pattern)))))
(= (relay:open-list $list)
   (case $list
     (((form (LCons (token "\"Cons\"") (LCons $first (LCons $rest LNil)))) (if (relay:ends-open? $rest) (some (Pair $first $rest)) none))
      ($_ none))))
(= (relay:ends-open? $list)
   (case $list
     (((token $text) (petta:formal? $text))
      ((form (LCons (token "\"Cons\"") (LCons $_ (LCons $rest LNil)))) (relay:ends-open? $rest))
      ($_1 False))))
; Whether Relay can match this pattern as it is, where KNOWN have a value. A name
; that has one would be another variable there.
(= (relay:plain? $known $pattern)
   (case ((relay:open $pattern) (relay:kind $pattern))
     ((((some $_) $_0) False)
      (($_1 (some $_2)) False)
      ($_3 (case $pattern (((form $fields) (relay:all-plain? $known $fields)) ((token $text) (not (gslt:member $text $known)))))))))
; A pattern for any number, text, name or lambda is a test in Relay: (some (Kind KIND
; NAMES)), where NAMES are the variables for what it consists of.
(= (relay:kind $pattern)
   (case $pattern
     (((form (LCons (token "\"Lit\"") (LCons $literal LNil))) (case $literal (((token $any) (if (petta:formal? $any) (some (Kind "literal" (LCons $any LNil))) none)) ($_ (relay:kind $literal)))))
      ((form (LCons (token "\"Int\"") (LCons (token $m) LNil))) (if (petta:formal? $m) (some (Kind "whole" (LCons $m LNil))) none))
      ((form (LCons (token "\"Float\"") (LCons (token $f) LNil))) (if (petta:formal? $f) (some (Kind "float" (LCons $f LNil))) none))
      ((form (LCons (token "\"Str\"") (LCons (token $s) LNil))) (if (petta:formal? $s) (some (Kind "text" (LCons $s LNil))) none))
      ((form (LCons (token "\"Symbol\"") (LCons (token $n) LNil))) (if (petta:formal? $n) (some (Kind "name" (LCons $n LNil))) none))
      ((form (LCons (token "\"Closure\"") $parts)) (some (Kind "lambda" (gslt:collect-fields petta:formals $parts))))
      ($_1 none))))
; TREE after TERM has this kind. A text or a literal as a whole can go on as the value.
(= (relay:of-kind $kind $term $tree $others)
   (let (some (Kind $what $names)) $kind
     (Test (Call (petta:form2 "@kind?" (token $what) $term))
       (if (relay:none-used? $names $tree) $tree
           (if (or (== $what "text") (== $what "literal")) (let (LCons $name $_) $names (code:map code:put (LCons ($name $term) LNil) $tree))
               (Leaf (gslt:bad "Relay does not take a number, a name or a lambda apart" $what)))) $others)))
(= (relay:none-used? LNil $tree) True)
(= (relay:none-used? (LCons $name $names) $tree) (if (== (host:uses $name $tree) 0) (relay:none-used? $names $tree) False))
(= (relay:all-plain? $known LNil) True)
(= (relay:all-plain? $known (LCons $field $fields)) (if (relay:plain? $known $field) (relay:all-plain? $known $fields) False))
; (Aside PATTERN LATER N): PATTERN with a new variable for each part that is not
; plain, and LATER the pairs (VARIABLE PART) that have to match afterwards.
(= (relay:aside $known $at $n $pattern)
   (if (relay:plain? $known $pattern) (Aside $pattern LNil $n)
       (case ((if (== (relay:kind $pattern) none) (relay:open $pattern) (relay:kind $pattern)) $pattern)
         ((((some $_) $_1) (let $new (token (gslt:format "$list {}.{}" $at $n)) (Aside $new (LCons ($new $pattern) LNil) (+ $n 1))))
          (($_2 (token $text)) (let $new (token (gslt:format "$same {}.{}" $at $n)) (Aside $new (LCons ($new $pattern) LNil) (+ $n 1))))
          (($_3 (form $fields)) (let (Aside $now $later $n2) (relay:each-aside $known $at $n $fields) (Aside (form $now) $later $n2)))))))
(= (relay:each-aside $known $at $n LNil) (Aside LNil LNil $n))
(= (relay:each-aside $known $at $n (LCons $field $fields))
   (let* (((Aside $now $later $n2) (relay:aside $known $at $n $field)) ((Aside $more $others $n3) (relay:each-aside $known $at $n2 $fields)))
     (Aside (LCons $now $more) (gslt:append $later $others) $n3)))
(= (relay:pair $first $rest) (program:list (LCons $first (LCons $rest LNil))))
; @decons is decons-atom where a decision between lists asks it: no answer says that
; this is no such list, and the last arm is for that too.
(= (relay:decons $term) (Call (petta:form1 "@decons" $term)))
; Whether two values are the same: == there, or petta-same, which gives a variable
; without a value the other one, if the program has such variables: one of its own, or in
; an atom or a type.
(= (relay:same $a $b) (Call (petta:form2 "@same" $a $b)))
(= (relay:open-values? $items $residuals) (or (relay:calls-any? (LCons "@unknown" LNil) (relay:all-terms $residuals)) (relay:open-atom? $items)))
(= (relay:open-atom? LNil) False)
(= (relay:open-atom? (LCons $item $items))
   (if (case $item (((Type $form) (not (== (petta:formals $form) LNil))) ((Fact $form1) (not (== (petta:formals $form1) LNil))) ($_ False))) True (relay:open-atom? $items)))
(= (relay:with-same LNil $open?) LNil)
(= (relay:with-same (LCons $text $texts) $open?)
   (LCons (case $text (((gslt:bad $_ $_1) $text) ($_2 (str:join (if $open? "(petta-same " "(== ") (str:split "(@same " $text))))) (relay:with-same $texts $open?)))
(= (relay:nil? $pattern)
   (case $pattern
     (((form (LCons (token "\"Expr\"") (LCons $list LNil))) (relay:nil? $list)) ((form (LCons (token "\"Nil\"") LNil)) True) ($_ False))))

; TREE for Relay. KNOWN are the formals with a value, AT is a place for new names.
(= (relay:tree $known $at $tree)
   (case $tree
     (((Do ($kind $pattern $value) $rest)
       (relay:matched $known $at $pattern (relay:tree $known (code:into $at 1) $value) $rest $kind))
      ((Choose $value2 $arms)
       (let $now (relay:tree $known (code:into $at 1) $value2)
         (if (relay:arms-plain? $known $arms) (Choose $now (relay:each-arm $known $at 2 $arms))
             (case $now
               (((Leaf $term) (relay:arms $known $at 2 $term $arms))
                ($_ (let $held (token (gslt:format "$value {}" $at)) (Do (Bind $held $now) (relay:arms (LCons (let (token $h) $held $h) $known) $at 2 $held $arms)))))))))
      ((Test $condition $yes $no)
       (Test (relay:tree $known (code:into $at 1) $condition) (relay:tree $known (code:into $at 2) $yes) (relay:tree $known (code:into $at 3) $no)))
      ((Each $trees) (relay:beside (relay:each-tree $known $at 1 $trees)))
      ((Call (form (LCons (token "binding:same") $sides))) (Call (form (LCons (token "==") $sides))))
      ; A variable that nothing has determined yet.
      ((Call (form (LCons (token "@unknown") $_5))) (Leaf (token (gslt:format "$unknown {}" $at))))
      ((Native $word $operands) (Native $word (relay:each-tree $known $at 1 $operands)))
      ((Once $one) (Once (relay:tree $known (code:into $at 1) $one)))
      ((Collapse $all) (Collapse (relay:tree $known (code:into $at 1) $all)))
      ($_1 $tree))))
; Two inferences with opposite conditions are the branches of one if.
(= (relay:beside $trees)
   (case $trees
     (((LCons (Test $a $yes (Each LNil)) (LCons (Test $b (Each LNil) $no) $more))
       (if (relay:same-test? $a $b) (relay:beside (LCons (Test $a $yes $no) $more)) (relay:first-beside $trees)))
      ((LCons (Test $c (Each LNil) $no2) (LCons (Test $d $yes2 (Each LNil)) $more2))
       (if (relay:same-test? $c $d) (relay:beside (LCons (Test $c $yes2 $no2) $more2)) (relay:first-beside $trees)))
      ($_ (relay:first-beside $trees)))))
(= (relay:same-test? $a $b)
   (if (== (Key $a) (Key $b)) True
       (case ($a $b)
         ((((Call (form (LCons (token "==") (LCons $x (LCons $y LNil))))) (Call (form (LCons (token "==") (LCons $z (LCons $w LNil)))))) (and (== (Key $x) (Key $w)) (== (Key $y) (Key $z))))
          ($_ False)))))
(= (relay:first-beside $trees)
   (case $trees (((LCons $first LNil) $first) ((LCons $first2 $rest) (code:together (LCons $first2 (LCons (relay:beside $rest) LNil)))) ($_ (code:none)))))
(= (relay:each-tree $known $at $n LNil) LNil)
(= (relay:each-tree $known $at $n (LCons $tree $trees)) (LCons (relay:tree $known (code:into $at $n) $tree) (relay:each-tree $known $at (+ $n 1) $trees)))
(= (relay:each-arm $known $at $n LNil) LNil)
(= (relay:each-arm $known $at $n (LCons (Arm $pattern $tree) $arms))
   (LCons (Arm $pattern (relay:tree (gslt:append (petta:formals $pattern) $known) (code:into $at $n) $tree)) (relay:each-arm $known $at (+ $n 1) $arms)))
(= (relay:arms-plain? $known LNil) True)
(= (relay:arms-plain? $known (LCons (Arm $pattern $tree) $arms)) (if (relay:plain? $known $pattern) (relay:arms-plain? $known $arms) False))

; What goes on after PATTERN has matched VALUE, or nothing. In a match with the atoms
; of a space a name that has a value stands for it, as in PeTTa, and the index of the
; space finds these atoms.
(= (relay:matched $known $at $pattern $value $rest $kind)
   (if (relay:plain? (case $pattern (((form (LCons (token "@atom") $_0)) LNil) ($_ $known))) $pattern)
       (Do ($kind $pattern $value) (relay:tree (gslt:append (petta:formals $pattern) $known) (code:into $at 2) $rest))
       (case (relay:open $pattern)
         (((some (Pair $first $end))
           (case $value
             (((Leaf $term) (relay:matched $known (code:into $at 3) (relay:pair $first $end) (relay:decons $term) $rest Let))
              ($_ (let $held (gslt:format "$list {}" $at)
                    (Do (Bind (token $held) $value) (relay:matched (LCons $held $known) (code:into $at 3) (relay:pair $first $end) (relay:decons (token $held)) $rest Let)))))))
          ($_1
           (case (if (== (relay:kind $pattern) none) $pattern (OfKind (relay:kind $pattern)))
             (((OfKind $kind1)
               (let* (((some (Kind $_5 $here)) $kind1) ($then1 (relay:tree (gslt:append $here $known) (code:into $at 2) $rest)))
                 (case $value
                   (((Leaf $term1) (relay:of-kind $kind1 $term1 $then1 (code:none)))
                    ($_6 (let $new1 (token (gslt:format "$same {}" $at)) (Do (Bind $new1 $value) (relay:of-kind $kind1 $new1 $then1 (code:none)))))))))
              ((token $text)
               (let $then (relay:tree $known (code:into $at 2) $rest)
                 (case $value
                   (((Leaf $term2) (Test (relay:same $term2 $pattern) $then (code:none)))
                    ($_4 (let $new (token (gslt:format "$same {}" $at)) (Do (Bind $new $value) (Test (relay:same $new $pattern) $then (code:none)))))))))
              ($_2 (let (Aside $now $later $n) (relay:aside $known (code:into $at 4) 1 $pattern)
                     (Do (Let $now $value) (relay:tree (gslt:append (petta:formals $now) $known) (code:into $at 5) (relay:afterwards $later $rest))))))))))))
(= (relay:afterwards LNil $rest) $rest)
(= (relay:afterwards (LCons ($new $part) $later) $rest) (Do (Let $part (Leaf $new)) (relay:afterwards $later $rest)))

; The first of ARMS that takes TERM, one after the other.
(= (relay:arms $known $at $n $term LNil) (code:none))
(= (relay:arms $known $at $n $term (LCons (Arm $pattern $tree) $arms))
   (let* (($here (code:into $at $n)) ($others (if (== $arms LNil) (code:none) (relay:arms $known $at (+ $n 1) $term $arms))))
     (if (relay:nil? $pattern) (Test (relay:same $term (form (LCons (token "\"Nil\"") LNil))) (relay:tree $known (code:into $here 1) $tree) $others)
     (if (relay:any? $known $pattern) (relay:tree $known (code:into $here 1) (code:map code:put (LCons ((relay:name $pattern) $term) LNil) $tree))
         (case (relay:open $pattern)
           (((some (Pair $first $end)) (relay:one-arm $known $here (relay:pair $first $end) (relay:decons $term) $tree $others))
            ($_ (relay:one-arm $known $here $pattern (Leaf $term) $tree $others))))))))
(= (relay:any? $known $pattern) (case $pattern (((token $text) (match:new? $known $text)) ($_ False))))
(= (relay:name (token $text)) $text)
; TREE if VALUE has this pattern, and OTHERS if not.
(= (relay:one-arm $known $at $pattern $value $tree $others)
   (let* (((Aside $now $later $n) (relay:aside $known (code:into $at 1) 1 $pattern)) ($more (gslt:append (petta:formals $now) $known)))
     (if (== $later LNil)
         (let $then (relay:tree $more (code:into $at 2) $tree)
           (if (if (== $others (code:none)) (relay:two-names? $known $now) False) (Do (Let $now $value) $then)
               (Choose $value (LCons (Arm $now $then) (relay:otherwise $at $others)))))
         (Choose $value (LCons (Arm $now (relay:later-arm $more (code:into $at 3) $later $tree $others)) (relay:otherwise $at $others))))))
(= (relay:otherwise $at $others) (if (== $others (code:none)) LNil (LCons (Arm (token (gslt:format "$_ {}" $at)) $others) LNil)))
(= (relay:later-arm $known $at LNil $tree $others) (relay:tree $known (code:into $at 0) $tree))
(= (relay:later-arm $known $at (LCons ($new $part) $later) $tree $others)
   (case (if (== (relay:kind $part) none) $part (OfKind (relay:kind $part)))
     (((OfKind $kind)
       (let (some (Kind $_3 $here)) $kind (relay:of-kind $kind $new (relay:later-arm (gslt:append $here $known) (code:into $at 1) $later $tree $others) $others)))
      ((token $text) (Test (relay:same $new $part) (relay:later-arm $known (code:into $at 1) $later $tree $others) $others))
      ($_ (case (relay:open $part)
            (((some (Pair $first $end))
              (let* (((Aside $now $inner $n) (relay:aside $known (code:into $at 2) 1 (relay:pair $first $end))) ($more (gslt:append (petta:formals $now) $known)))
                (Choose (relay:decons $new) (LCons (Arm $now (relay:later-arm $more (code:into $at 3) (gslt:append $inner $later) $tree $others)) (relay:otherwise $at $others)))))
             ($_1 (Leaf (gslt:bad "Relay has no form for this pattern" $part)))))))))
; Two variables take every pair.
(= (relay:two-names? $known $pattern)
   (case (petta:formals $pattern)
     (((LCons $a (LCons $b LNil)) (if (== $a $b) False (== (Key $pattern) (Key (relay:pair (token $a) (token $b)))))) ($_ False))))

; ---- one function ----
; Equations with such patterns in their heads become one, in which each question is
; asked once: a list is empty, or it has a first element and a rest. ROWS are
; (Row PATTERNS TREE), and COLUMNS the terms that the patterns have to match.
; KNOWN are the variables that an arm has matched already. A column decides if every
; row has a constructor there; otherwise the first row is alone and the others follow.
; So each row that matches answers once, as it did (BottomUp.Columns.ordered, and for
; whole definitions of PeTTa Columns.PeTTa.by_columns and all_answers).
(= (relay:decided $known $at $columns LNil) (code:none))
(= (relay:decided $known $at $columns (LCons $row $rows))
   (case (relay:column 0 $columns (LCons $row $rows))
     (((some $i)
       (let* (((Taken $term $others) (relay:taken $i $columns)) ($groups (relay:grouped $i (LCons $row $rows) LNil)))
         (Choose (Leaf $term) (relay:group-arms $known $at 1 $others $groups))))
      ($_ (let $first (relay:one-row $known $columns $row)
            (if (== $rows LNil) $first (code:together (LCons $first (LCons (relay:decided $known (code:into $at 0) $columns $rows) LNil)))))))))
; The first column in which every row has a constructor.
(= (relay:column $i LNil $rows) none)
(= (relay:column $i (LCons $column $columns) $rows)
   (if (relay:all-fronts? $i $rows) (some $i) (relay:column (+ $i 1) $columns $rows)))
(= (relay:all-fronts? $i LNil) True)
(= (relay:all-fronts? $i (LCons (Row $patterns $tree) $rows))
   (let (some $pattern) (gslt:nth $patterns $i) (if (== (relay:front $pattern) none) False (relay:all-fronts? $i $rows))))
; What tells it from others: an empty list, a list with a first element, or itself.
(= (relay:front $pattern)
   (case $pattern
     (((token $text) (if (petta:formal? $text) none $text))
      ((form (LCons (token "\"Expr\"") (LCons $list LNil))) (relay:front $list))
      ((form (LCons (token "\"Nil\"") LNil)) "()")
      ((form (LCons (token "\"Cons\"") $_)) "(..)")
      ($_1 (if (== (petta:formals $pattern) LNil) (gslt:transform-text $pattern) none)))))
(= (relay:taken $i $list)
   (let (LCons $first $rest) $list (if (== $i 0) (Taken $first $rest) (let (Taken $it $others) (relay:taken (- $i 1) $rest) (Taken $it (LCons $first $others))))))
; (Group FRONT ROWS) in the order in which the fronts come first; a row there is
; (Split PATTERN PATTERNS TREE) with the pattern of this column in front.
(= (relay:grouped $i LNil $groups) $groups)
(= (relay:grouped $i (LCons (Row $patterns $tree) $rows) $groups)
   (let* (((Taken $pattern $others) (relay:taken $i $patterns)) ($front (relay:front $pattern)))
     (relay:grouped $i $rows (relay:in-group $front (Split $pattern $others $tree) $groups))))
(= (relay:in-group $front $row LNil) (LCons (Group $front (LCons $row LNil)) LNil))
(= (relay:in-group $front $row (LCons (Group $here $rows) $groups))
   (if (== $here $front) (LCons (Group $here (gslt:append $rows (LCons $row LNil))) $groups) (LCons (Group $here $rows) (relay:in-group $front $row $groups))))
(= (relay:group-arms $known $at $n $columns LNil) LNil)
(= (relay:group-arms $known $at $n $columns (LCons (Group $front $rows) $groups))
   (LCons (relay:group-arm $known (code:into $at $n) $columns $front $rows) (relay:group-arms $known $at (+ $n 1) $columns $groups)))
(= (relay:group-arm $known $at $columns $front $rows)
   (case ($front $rows)
     ((($_ (LCons (Split $pattern $patterns $tree) LNil))
       (Arm $pattern (relay:decided (gslt:append (petta:formals $pattern) $known) $at $columns (LCons (Row $patterns $tree) LNil))))
      (("(..)" $_1)
       (let* (($first (token (gslt:format "$x {}.1" $at))) ($end (token (gslt:format "$xs {}.2" $at))))
         (Arm (program:made2 "Cons" $first $end) (relay:decided $known (code:into $at 1) (LCons $first (LCons $end $columns)) (relay:parts $rows)))))
      ($_2 (let (LCons (Split $pattern2 $_3 $_4) $_5) $rows (Arm $pattern2 (relay:decided $known $at $columns (relay:without $rows))))))))
(= (relay:without LNil) LNil)
(= (relay:without (LCons (Split $pattern $patterns $tree) $rows)) (LCons (Row $patterns $tree) (relay:without $rows)))
; The first element and the rest as two columns more.
(= (relay:parts LNil) LNil)
(= (relay:parts (LCons (Split $pattern $patterns $tree) $rows))
   (let* (((form (LCons $_ (LCons $first (LCons $end LNil)))) (relay:list-in $pattern))) (LCons (Row (LCons $first (LCons $end $patterns)) $tree) (relay:parts $rows))))
(= (relay:list-in $pattern) (case $pattern (((form (LCons (token "\"Expr\"") (LCons $list LNil))) $list) ($_ $pattern))))
; The matches that are left for a row alone.
; A name for a column is put in its place, unless something else has to be equal to it.
(= (relay:one-row $known LNil (Row LNil $tree)) $tree)
(= (relay:one-row $known (LCons $column $columns) (Row (LCons $pattern $patterns) $tree))
   (let $later (relay:one-row (gslt:append (petta:formals $pattern) $known) $columns (Row $patterns $tree))
     (case $pattern
       (((token $text)
         (if (if (match:new? $known $text) (not (gslt:member $text (gslt:collect-fields petta:formals $patterns))) False)
             (code:map code:put (LCons ($text $column) LNil) $later) (Do (Let $pattern (Leaf $column)) $later)))
        ($_ (Do (Let $pattern (Leaf $column)) $later))))))

; ---- truth values ----
; An if needs one in Relay. (Truths NAMES) are the functions whose answers are
; never anything else: all of them at first, without those that a tree refutes.
(= (relay:truths $residuals) (relay:truths-among $residuals (gslt:dedup (host:residual-names $residuals))))
(= (relay:truths-among $residuals $names)
   (let $left (relay:not-refuted $residuals $names) (if (== (gslt:length $left) (gslt:length $names)) $names (relay:truths-among $residuals $left))))
(= (relay:not-refuted LNil $names) $names)
(= (relay:not-refuted (LCons (Residual $name $patterns $tree $origin) $rest) $names)
   (relay:not-refuted $rest (if (if (gslt:member $name $names) (not (relay:truth? $names $tree)) False) (gslt:filter-out $names (LCons $name LNil)) $names)))
(= (relay:truth? $names $tree)
   (case $tree
     (((Leaf (form (LCons (token $text) LNil))) (or (== $text "\"True\"") (== $text "\"False\"")))
      ((Leaf (token $text2)) (or (== $text2 "True") (== $text2 "False")))
      ((Call (form (LCons (token $word) $_))) (or (gslt:member $word $names) (gslt:member $word (relay:truth-words))))
      ((Do $step $rest) (relay:truth? $names $rest))
      ((Test $condition $yes $no) (if (relay:truth? $names $yes) (relay:truth? $names $no) False))
      ((Choose $value $arms) (relay:truth-arms? $names $arms))
      ((Each $trees) (relay:truth-trees? $names $trees))
      ((Once $one) (relay:truth? $names $one))
      ($_1 False))))
(= (relay:truth-trees? $names LNil) True)
(= (relay:truth-trees? $names (LCons $tree $trees)) (if (relay:truth? $names $tree) (relay:truth-trees? $names $trees) False))
(= (relay:truth-arms? $names LNil) True)
(= (relay:truth-arms? $names (LCons (Arm $pattern $tree) $arms)) (if (relay:truth? $names $tree) (relay:truth-arms? $names $arms) False))
(= (relay:truth-words) (gslt:tuple-list (quote ("==" "@same" "<" ">" "<=" ">="))))
; A case for True and everything else, as an if where the value is a truth value.
(= (relay:ifs $names $tree)
   (case $tree
     (((Choose $value $arms)
       (let $now (relay:ifs $names $value)
         (case $arms
           (((LCons (Arm (form (LCons (token "\"True\"") LNil)) $yes) (LCons (Arm $other $no) LNil))
             (if (if (relay:truth? $names $value) (relay:else? $other $no) False) (Test $now (relay:ifs $names $yes) (relay:ifs $names $no)) (Choose $now (relay:ifs-arms $names $arms))))
            ($_ (Choose $now (relay:ifs-arms $names $arms)))))))
      ((Do ($kind $pattern $value2) $rest) (Do ($kind $pattern (relay:ifs $names $value2)) (relay:ifs $names $rest)))
      ((Test $condition $yes2 $no2) (Test (relay:ifs $names $condition) (relay:ifs $names $yes2) (relay:ifs $names $no2)))
      ((Each $trees) (Each (relay:ifs-each $names $trees)))
      ((Native $word $operands) (Native $word (relay:ifs-each $names $operands)))
      ((Once $one) (Once (relay:ifs $names $one)))
      ((Collapse $all) (Collapse (relay:ifs $names $all)))
      ($_1 $tree))))
(= (relay:else? $pattern $tree)
   (case $pattern (((token $text) (if (petta:formal? $text) (== (host:uses $text $tree) 0) False)) ((form (LCons (token "\"False\"") LNil)) True) ($_ False))))
(= (relay:ifs-each $names LNil) LNil)
(= (relay:ifs-each $names (LCons $tree $trees)) (LCons (relay:ifs $names $tree) (relay:ifs-each $names $trees)))
(= (relay:ifs-arms $names LNil) LNil)
(= (relay:ifs-arms $names (LCons (Arm $pattern $tree) $arms)) (LCons (Arm $pattern (relay:ifs $names $tree)) (relay:ifs-arms $names $arms)))
(= (relay:ifs-residuals $names LNil) LNil)
(= (relay:ifs-residuals $names (LCons (Residual $name $patterns $tree $origin) $rest))
   (LCons (Residual $name $patterns (relay:ifs $names $tree) $origin) (relay:ifs-residuals $names $rest)))

; ---- all functions ----
; FUNCTIONS are (Relation NAME COUNT RESIDUALS), in the order in which they come first.
; The equations of a word that the program changes stay APART, see below.
(= (relay:relations $apart LNil $so-far) $so-far)
(= (relay:relations $apart (LCons (Residual $name $patterns $tree $origin) $rest) $so-far)
   (relay:relations $apart $rest
     (let $residual (Residual $name $patterns $tree $origin)
       (if (gslt:member $name $apart) (gslt:append $so-far (LCons (Relation $name (gslt:length $patterns) (LCons $residual LNil)) LNil))
           (relay:into-relation $name (gslt:length $patterns) $residual $so-far)))))
(= (relay:into-relation $name $count $residual LNil) (LCons (Relation $name $count (LCons $residual LNil)) LNil))
(= (relay:into-relation $name $count $residual (LCons (Relation $here $n $residuals) $rest))
   (if (and (== $here $name) (== $n $count)) (LCons (Relation $here $n (gslt:append $residuals (LCons $residual LNil))) $rest)
       (LCons (Relation $here $n $residuals) (relay:into-relation $name $count $residual $rest))))
; Its equations for Relay. A call that none of them fits stays as it is written in
; Relay, as in a language that KEEPS calls. In PeTTa it has no answer: the last one
; says so. Several equations in one leave no call as it is.
(= (relay:equations-of $keeps (Relation $name $count $residuals))
   (let $arguments (relay:arguments $count 1)
     (if (relay:heads-plain? $residuals)
         (gslt:append (relay:each-residual $residuals) (if (or $keeps (relay:any-total? $residuals)) LNil (LCons (Residual $name $arguments (code:none) (Origin LNil none)) LNil)))
         (let $names (gslt:collect-fields petta:formals $arguments)
           (LCons (Residual $name $arguments (relay:tree $names "r" (relay:decided LNil "d" $arguments (relay:rows $residuals))) (Origin LNil none)) LNil)))))
(= (relay:arguments $count $n) (if (> $n $count) LNil (LCons (token (gslt:format "$arg{} a{}" $n $n)) (relay:arguments $count (+ $n 1)))))
(= (relay:rows LNil) LNil)
(= (relay:rows (LCons (Residual $name $patterns $tree $origin) $rest)) (LCons (Row $patterns $tree) (relay:rows $rest)))
(= (relay:heads-plain? LNil) True)
(= (relay:heads-plain? (LCons (Residual $name $patterns $tree $origin) $rest)) (if (relay:all-plain? LNil $patterns) (relay:heads-plain? $rest) False))
(= (relay:each-residual LNil) LNil)
(= (relay:each-residual (LCons (Residual $name $patterns $tree $origin) $rest))
   (LCons (Residual $name $patterns (relay:tree (gslt:collect-fields petta:formals $patterns) "r" $tree) $origin) (relay:each-residual $rest)))
; Whether an equation takes all operands: each is a variable of its own.
(= (relay:any-total? LNil) False)
(= (relay:any-total? (LCons (Residual $name $patterns $tree $origin) $rest))
   (let $names (gslt:collect-fields petta:formals $patterns)
     (if (if (relay:all-names? $patterns) (== (gslt:length $names) (gslt:length (gslt:dedup $names))) False) True (relay:any-total? $rest))))
(= (relay:all-names? LNil) True)
(= (relay:all-names? (LCons $pattern $patterns)) (case $pattern (((token $text) (if (petta:formal? $text) (relay:all-names? $patterns) False)) ($_ False))))
(= (relay:all-equations $keeps LNil) LNil)
(= (relay:all-equations $keeps (LCons $relation $relations)) (gslt:append (relay:equations-of $keeps $relation) (relay:all-equations $keeps $relations)))

; ---- words ----
; What is written so far has the forms of PeTTa. Data that begins with one of these
; words is under quote, see host:function?.
(= (relay:word? $name) (or (program:word-of? relay $name) (gslt:member $name (relay:forms))))
(= (relay:forms) (gslt:tuple-list (quote ("collapse" "once" "cons" "|->" "let" "let*" "case" "match" "forall" "foldall" "hyperpose" "catch"))))
(= (relay:words $form)
   (case $form
     (((form (LCons (token "quote") $_)) $form)
      ((form (LCons (token "=") (LCons $head (LCons $body0 LNil)))) (petta:form2 "=" $head (relay:words $body0)))
      ((form (LCons (token "collapse") (LCons $all LNil))) (petta:form1 "answers:values" (petta:form1 "reify" (relay:words $all))))
      ((form (LCons (token "@live") (LCons $all2 LNil))) (petta:form1 "petta-all" (petta:form1 "work:live" (relay:words $all2))))
      ; Its members are no call, whatever the first one is. Relay takes them for one if
      ; that is a word of its own.
      ((form (LCons (token "superpose") (LCons (form $members) LNil))) (petta:form1 "superpose" (form (relay:first-quoted (relay:each-words $members)))))
      ((form (LCons (token "once") (LCons $one LNil))) (petta:form1 "work:once" (relay:words $one)))
      ((form (LCons (token "cons") (LCons $first (LCons $rest LNil)))) (petta:form2 "cons-atom" (relay:words $first) (relay:words $rest)))
      ((form (LCons (token "|->") (LCons (form $parameters) (LCons $body LNil)))) (relay:lambda $parameters (relay:words $body)))
      ((form (LCons (token "let") (LCons $pattern (LCons $value (LCons $rest2 LNil))))) (petta:form3 "let" $pattern (relay:words $value) (relay:words $rest2)))
      ((form (LCons (token "case") (LCons $asked (LCons (form $arms) LNil)))) (petta:form2 "case" (relay:words $asked) (form (relay:arms-words $arms))))
      ((form (LCons (token "match") (LCons $space (LCons $pattern2 (LCons $body2 LNil))))) (petta:form3 "match" (relay:space $space) $pattern2 (relay:words $body2)))
      ((form (LCons (token "get-atoms") (LCons $space2 LNil))) (petta:form1 "get-atoms" (relay:space $space2)))
      ((form (LCons (token $word) $operands))
       (case (relay:changes-equation $word $operands)
         (((some $name) (form (LCons (token $name) LNil)))
          ($_2
           (let* (($count (gslt:length $operands)) ($written (relay:each-words (if (gslt:member $word (relay:arithmetic)) (relay:with-numbers $operands) $operands))) ($word1 (relay:looked-at $word $operands)))
             ; A lambda takes its operands one after the other. Everything else takes them
             ; together, also if it is no function and this is data.
             (if (if (petta:formal? $word) (> $count 1) False) (form (LCons (token (gslt:format "petta-apply-{}" $count)) (LCons (token $word) $written)))
                 (form (LCons (token (relay:in-relay $word1)) $written))))))))
      ((form $fields) (form (relay:each-words $fields)))
      ($_1 $form))))
; The operands of arithmetic can be names of numbers in PeTTa, see
; langdef/basis/MathConsts.module. Everywhere else these are names like all others.
(= (relay:arithmetic)
   (gslt:tuple-list (quote ("+" "-" "*" "/" "%" "<" ">" "<=" ">=" "abs-math" "pow-math" "floor-math" "ceil-math" "trunc-math" "round-math" "sqrt-math" "isnan-math" "isinf-math" "log-math" "sin-math" "cos-math" "tan-math" "asin-math" "acos-math" "atan-math"))))
(= (relay:with-numbers LNil) LNil)
(= (relay:with-numbers (LCons $operand $operands))
   (LCons
     (case $operand
       (((token "pi") (token "3.141592653589793"))
        ((token "e") (token "2.718281828459045"))
        ((token "epsilon") (token "2.220446049250313e-16"))
        ((token "inf") (petta:form1 "float:parse" (token "\"inf\"")))
        ((token "nan") (petta:form1 "float:parse" (token "\"nan\"")))
        ($_ $operand)))
     (relay:with-numbers $operands)))
; The function that adds or removes the equation with this name.
(= (relay:changes-equation $word $operands)
   (case (if (or (== $word "petta-added") (== $word "petta-removed")) $operands none)
     (((LCons $_ (LCons (token $name) LNil))
       (if (str:starts-with $name "@equation-")
           (let $n (str:char-slice $name 9 (str:char-length $name)) (some (str:concat (if (== $word "petta-added") "petta-define" "petta-undefine") $n))) none))
      ($_1 none))))
; An atom that a variable holds can be an equation or a type. The program looks at it
; before it adds or removes it, and stops there if it is one.
(= (relay:looked-at $word $operands)
   (case (if (or (== $word "petta-added") (== $word "petta-removed")) $operands none)
     (((LCons $_ (LCons $atom LNil)) (if (relay:only-a-run-knows? $atom) (str:concat $word "-data") $word)) ($_1 $word))))
(= (relay:only-a-run-knows? $atom)
   (case $atom
     (((token $text) (petta:formal? $text))
      ((form (LCons (token "quote") (LCons $quoted LNil))) (relay:only-a-run-knows? $quoted))
      ((form (LCons (token $head) $_)) (or (petta:formal? $head) (== $head "cons")))
      ($_1 False))))
; A name that the text has is bound, and everything else is looked up.
(= (relay:space $space)
   (case $space (((token $text) (if (relay:space-name? $text) $space (petta:form1 "petta-there" $space))) ($_ (petta:form1 "petta-there" (relay:words $space))))))
(= (relay:first-quoted $members)
   (case $members
     (((LCons (token $word) $more) (if (or (gslt:member $word (relay:forms)) (program:word-of? relay $word)) (LCons (petta:form1 "quote" (token $word)) $more) $members)) ($_ $members))))
(= (relay:each-words LNil) LNil)
(= (relay:each-words (LCons $form $forms)) (LCons (relay:words $form) (relay:each-words $forms)))
(= (relay:arms-words LNil) LNil)
(= (relay:arms-words (LCons (form (LCons $pattern (LCons $body LNil))) $arms)) (LCons (form (LCons $pattern (LCons (relay:words $body) LNil))) (relay:arms-words $arms)))
; (fn x BODY) binds the word x, and takes one operand.
(= (relay:lambda LNil $body) $body)
(= (relay:lambda (LCons (token $name) $parameters) $body)
   (let* (($inner (relay:lambda $parameters $body)) ($own (relay:own-word (str:join "" (str:split "$" $name)) (relay:all-tokens $inner) 1)))
     (petta:form2 "fn" (token $own) (code:put (LCons ($name (token $own)) LNil) $inner))))
(= (relay:own-word $wish $taken $n)
   (let $word (if (== $n 1) $wish (gslt:format "{}{}" $wish $n)) (if (or (gslt:member $word $taken) (program:word-of? relay $word)) (relay:own-word $wish $taken (+ $n 1)) $word)))
(= (relay:all-tokens $form)
   (case $form (((token $text) (LCons $text LNil)) ((form $fields) (gslt:collect-fields relay:all-tokens $fields)) ($_ LNil))))

; ---- collections ----
; What Relay collects with reify may only read. A program that prints, adds, removes or
; parses is collected as live work. WRITING are the functions that do so, or call one
; that does. If there is one, or a lambda that does so, a function that a variable holds
; can be one too. The answers of live work can have variables, and those of reify may
; not: so what has a variable without a value is collected in this way as well, and what
; asks for a declared type, if one of ITEMS declares a type with a variable.
(= (relay:writing $items $residuals)
   (let* (($first (gslt:append (if (relay:open-type? $items) (LCons "petta-declared" LNil) LNil) (gslt:tuple-list (quote ("@unknown" "petta-printed" "petta-tested" "petta-added" "petta-removed" "petta-parsed"))))) ($all (relay:with-callers $residuals $first)))
     (if (if (== (gslt:length $all) (gslt:length $first)) (relay:lambda-calls-any? $all (relay:all-terms $residuals)) True) (relay:with-callers $residuals (LCons Handed $all)) $all)))
(= (relay:open-type? LNil) False)
(= (relay:open-type? (LCons $item $items))
   (if (case $item (((Type $form) (not (== (petta:formals $form) LNil))) ($_ False))) True (relay:open-type? $items)))
(= (relay:lambda-calls-any? $names LNil) False)
(= (relay:lambda-calls-any? $names (LCons $term $terms))
   (if (case $term
         (((form (LCons (token "@lambda") $inside)) (relay:calls-any? $names $inside))
          ((form $fields) (relay:lambda-calls-any? $names $fields)) ((Run $tree) (relay:lambda-calls-any? $names (host:terms-of $tree))) ($_ False)))
       True (relay:lambda-calls-any? $names $terms)))
(= (relay:live-residuals $writing LNil) LNil)
(= (relay:live-residuals $writing (LCons (Residual $name $patterns $tree $origin) $rest))
   (LCons (Residual $name $patterns (relay:live $writing $tree) $origin) (relay:live-residuals $writing $rest)))
(= (relay:live $writing $tree)
   (case $tree
     (((Collapse $all) (let $now (relay:live $writing $all) (if (relay:calls-any? $writing (host:terms-of $all)) (Native "@live" (LCons $now LNil)) (Collapse $now))))
      ((Do ($kind $pattern $value) $rest) (Do ($kind $pattern (relay:live $writing $value)) (relay:live $writing $rest)))
      ((Choose $value2 $arms) (Choose (relay:live $writing $value2) (relay:live-arms $writing $arms)))
      ((Test $c $yes $no) (Test (relay:live $writing $c) (relay:live $writing $yes) (relay:live $writing $no)))
      ((Each $trees) (Each (relay:live-each $writing $trees)))
      ((Native $word $operands) (Native $word (relay:live-each $writing $operands)))
      ((Once $one) (Once (relay:live $writing $one)))
      ($_ $tree))))
(= (relay:live-each $writing LNil) LNil)
(= (relay:live-each $writing (LCons $tree $trees)) (LCons (relay:live $writing $tree) (relay:live-each $writing $trees)))
(= (relay:live-arms $writing LNil) LNil)
(= (relay:live-arms $writing (LCons (Arm $pattern $tree) $arms)) (LCons (Arm $pattern (relay:live $writing $tree)) (relay:live-arms $writing $arms)))
; The variables of a match go out of a collection in Relay, and so do unknowns. A
; function keeps them to itself, and gets those that have a value before: (Lifted TREE
; FUNCTIONS N) with a call in the place of what is collected.
(= (relay:lifted $n LNil) (LiftedAll LNil LNil $n))
(= (relay:lifted $n (LCons (Residual $f $patterns $tree $origin) $rest))
   (let* (((Lifted $now $new $n2) (relay:lift (if (== $f "") "asked" $f) (gslt:collect-fields petta:formals $patterns) $n $tree)) ((LiftedAll $more $others $n3) (relay:lifted $n2 $rest)))
     (LiftedAll (LCons (Residual $f $patterns $now $origin) $more) (gslt:append $new $others) $n3)))
(= (relay:lift $name $known $n $tree)
   (case $tree
     (((Collapse $all)
       (let (Lifted $inner $new $n2) (relay:lift $name $known $n $all)
         (if (relay:matches? $inner)
             (let* (($f (gslt:format "{}-{}" $name $n2)) ($formals (relay:tokens (relay:among $known (gslt:dedup (gslt:collect-fields petta:formals (host:terms-of $inner)))))))
               (Lifted (Collapse (Call (form (LCons (token $f) $formals)))) (gslt:append $new (LCons (Residual $f $formals $inner (Origin LNil none)) LNil)) (+ $n2 1)))
             (Lifted (Collapse $inner) $new $n2))))
      ((Do ($kind $pattern $value) $rest)
       (let* (((Lifted $value1 $new1 $n3) (relay:lift $name $known $n $value))
              ((Lifted $rest1 $new2 $n4) (relay:lift $name (gslt:append (petta:formals $pattern) $known) $n3 $rest)))
         (Lifted (Do ($kind $pattern $value1) $rest1) (gslt:append $new1 $new2) $n4)))
      ((Choose $value2 $arms)
       (let* (((Lifted $value3 $new3 $n5) (relay:lift $name $known $n $value2)) ((LiftedAll $arms1 $new4 $n6) (relay:lift-arms $name $known $n5 $arms)))
         (Lifted (Choose $value3 $arms1) (gslt:append $new3 $new4) $n6)))
      ((Test $c $yes $no)
       (let (LiftedAll (LCons $c1 (LCons $yes1 (LCons $no1 LNil))) $new5 $n7) (relay:lift-each $name $known $n (LCons $c (LCons $yes (LCons $no LNil)))) (Lifted (Test $c1 $yes1 $no1) $new5 $n7)))
      ((Each $trees) (let (LiftedAll $trees1 $new6 $n8) (relay:lift-each $name $known $n $trees) (Lifted (Each $trees1) $new6 $n8)))
      ((Native $word $operands) (let (LiftedAll $operands1 $new7 $n9) (relay:lift-each $name $known $n $operands) (Lifted (Native $word $operands1) $new7 $n9)))
      ((Once $one) (let (Lifted $one1 $new8 $n10) (relay:lift $name $known $n $one) (Lifted (Once $one1) $new8 $n10)))
      ($_ (Lifted $tree LNil $n)))))
(= (relay:lift-each $name $known $n LNil) (LiftedAll LNil LNil $n))
(= (relay:lift-each $name $known $n (LCons $tree $trees))
   (let* (((Lifted $now $new $n2) (relay:lift $name $known $n $tree)) ((LiftedAll $more $others $n3) (relay:lift-each $name $known $n2 $trees)))
     (LiftedAll (LCons $now $more) (gslt:append $new $others) $n3)))
(= (relay:lift-arms $name $known $n LNil) (LiftedAll LNil LNil $n))
(= (relay:lift-arms $name $known $n (LCons (Arm $pattern $tree) $arms))
   (let* (((Lifted $now $new $n2) (relay:lift $name (gslt:append (petta:formals $pattern) $known) $n $tree)) ((LiftedAll $more $others $n3) (relay:lift-arms $name $known $n2 $arms)))
     (LiftedAll (LCons (Arm $pattern $now) $more) (gslt:append $new $others) $n3)))
(= (relay:tokens LNil) LNil)
(= (relay:tokens (LCons $name $names)) (LCons (token $name) (relay:tokens $names)))
(= (relay:among $known LNil) LNil)
(= (relay:among $known (LCons $name $names)) (let $more (relay:among $known $names) (if (gslt:member $name $known) (LCons $name $more) $more)))
; Whether it asks for the atoms of a space, or has an unknown.
(= (relay:matches? $tree)
   (case $tree
     (((Do ($kind (form (LCons (token "@atom") $_)) $value) $rest) True)
      ((Do ($kind0 $pattern0 (Call (form (LCons (token "@unknown") $_0)))) $rest0) True)
      ((Do ($kind2 $pattern $value2) $rest2) (if (relay:matches? $value2) True (relay:matches? $rest2)))
      ((Choose $value3 $arms) (if (relay:matches? $value3) True (relay:matches-arm? $arms)))
      ((Test $c $yes $no) (relay:matches-any? (LCons $c (LCons $yes (LCons $no LNil)))))
      ((Each $trees) (relay:matches-any? $trees))
      ((Native $word $operands) (relay:matches-any? $operands))
      ((Once $one) (relay:matches? $one))
      ($_1 False))))
(= (relay:matches-any? LNil) False)
(= (relay:matches-any? (LCons $tree $trees)) (if (relay:matches? $tree) True (relay:matches-any? $trees)))
(= (relay:matches-arm? LNil) False)
(= (relay:matches-arm? (LCons (Arm $pattern $tree) $arms)) (if (relay:matches? $tree) True (relay:matches-arm? $arms)))

; ---- unknowns ----
; PeTTa runs append backwards: called with a variable that has no value it tries all
; lists. Relay asks whether the list is empty, and for that it needs one. So a
; variable without a value may not go to a function that takes a list apart or asks what
; kind of value it has, nor to one that calls such a function. One that only compares
; can have it, see relay:same.
(= (relay:asking $residuals) (relay:with-askers $residuals (relay:first-asking $residuals)))
(= (relay:first-asking LNil) LNil)
(= (relay:first-asking (LCons (Residual $name $patterns $tree $origin) $rest))
   (let $more (relay:first-asking $rest) (if (if (relay:all-plain? LNil $patterns) (relay:tree-plain? $tree) False) $more (LCons $name $more))))
; With all functions that call one of these, except where the function has seen before
; that its operand is no variable.
(= (relay:with-askers $residuals $names)
   (let $more (gslt:dedup (gslt:append $names (relay:askers $residuals $names))) (if (== (gslt:length $more) (gslt:length (gslt:dedup $names))) $more (relay:with-askers $residuals $more))))
(= (relay:askers LNil $names) LNil)
(= (relay:askers (LCons (Residual $name $patterns $tree $origin) $rest) $names)
   (let $more (relay:askers $rest $names) (if (relay:calls-any? $names (host:terms-of (relay:unsure LNil $tree))) (LCons $name $more) $more)))
; TREE without the calls whose operands have a value for certain: VALUED.
(= (relay:unsure $valued $tree)
   (case $tree
     (((Choose $value $arms) (Choose (relay:unsure $valued $value) (relay:unsure-arms $valued (relay:guards $value) $arms)))
      ((Call (form (LCons $head $operands)))
       (let $asked (gslt:collect-fields petta:formals $operands) (if (if (== $asked LNil) False (relay:all-in? $asked $valued)) (Leaf (token "True")) $tree)))
      ((Do ($kind $pattern $value1) $rest) (Do ($kind $pattern (relay:unsure $valued $value1)) (relay:unsure $valued $rest)))
      ((Test $c $yes $no) (Test (relay:unsure $valued $c) (relay:unsure $valued $yes) (relay:unsure $valued $no)))
      ((Each $trees) (Each (relay:each-unsure $valued $trees)))
      ((Native $word $operands1) (Native $word (relay:each-unsure $valued $operands1)))
      ((Once $one) (Once (relay:unsure $valued $one)))
      ((Collapse $all) (Collapse (relay:unsure $valued $all)))
      ($_ $tree))))
(= (relay:all-in? LNil $names) True)
(= (relay:all-in? (LCons $one $more) $names) (if (gslt:member $one $names) (relay:all-in? $more $names) False))
(= (relay:each-unsure $valued LNil) LNil)
(= (relay:each-unsure $valued (LCons $tree $trees)) (LCons (relay:unsure $valued $tree) (relay:each-unsure $valued $trees)))
(= (relay:unsure-arms $valued $guarded LNil) LNil)
(= (relay:unsure-arms $valued $guarded (LCons (Arm $pattern $tree) $arms))
   (LCons (Arm $pattern (relay:unsure (if (== $pattern (token "Empty")) (gslt:append $guarded $valued) $valued) $tree)) (relay:unsure-arms $valued $guarded $arms)))
; The variable that has a value if this question has no answer.
(= (relay:guards $value)
   (case $value (((Do ($_ $_1 (Test (Call (form (LCons (token "petta-variable?") (LCons (token $x) LNil)))) (Leaf $_2) (Each LNil))) (Leaf $_3)) (LCons $x LNil)) ($_4 LNil))))
(= (relay:tree-plain? $tree)
   (case $tree
     (((Do ($kind $pattern $value) $rest) (if (relay:plain? LNil $pattern) (relay:trees-plain? (LCons $value (LCons $rest LNil))) False))
      ((Choose $value2 $arms) (if (relay:tree-plain? $value2) (relay:arms-all-plain? $arms) False))
      ((Test $c $yes $no) (relay:trees-plain? (LCons $c (LCons $yes (LCons $no LNil)))))
      ((Each $trees) (relay:trees-plain? $trees))
      ((Native $word $operands) (relay:trees-plain? $operands))
      ((Once $one) (relay:tree-plain? $one))
      ((Collapse $all) (relay:tree-plain? $all))
      ($_ True))))
(= (relay:trees-plain? LNil) True)
(= (relay:trees-plain? (LCons $tree $trees)) (if (relay:tree-plain? $tree) (relay:trees-plain? $trees) False))
(= (relay:arms-all-plain? LNil) True)
(= (relay:arms-all-plain? (LCons (Arm $pattern $tree) $arms))
   (if (relay:plain? LNil $pattern) (if (relay:tree-plain? $tree) (relay:arms-all-plain? $arms) False) False))
; With all functions that call one of these.
(= (relay:with-callers $residuals $names)
   (let $more (gslt:dedup (gslt:append $names (relay:callers $residuals $names))) (if (== (gslt:length $more) (gslt:length (gslt:dedup $names))) $more (relay:with-callers $residuals $more))))
(= (relay:callers LNil $names) LNil)
(= (relay:callers (LCons (Residual $name $patterns $tree $origin) $rest) $names)
   (let $more (relay:callers $rest $names) (if (relay:calls-any? $names (host:terms-of $tree)) (LCons $name $more) $more)))
(= (relay:calls-any? $names LNil) False)
(= (relay:calls-any? $names (LCons $term $terms))
   (if (case $term
         (((form (LCons (token $head) $fields))
           (if (or (gslt:member $head $names) (and (relay:unknown-head? $head) (gslt:member Handed $names))) True (relay:calls-any? $names $fields)))
          ((form $fields2) (relay:calls-any? $names $fields2)) ((Run $tree) (relay:calls-any? $names (host:terms-of $tree))) ($_ False)))
       True (relay:calls-any? $names $terms)))
; The first equation or question that hands an unknown to one of them.
(= (relay:unknown-asked $names LNil) none)
(= (relay:unknown-asked $names (LCons (Residual $name $patterns $tree $origin) $rest))
   (case (relay:unknown-in $names $tree) (((some $x) (some ((unfold:own-name $x) (if (== $name "") "a question" $name)))) ($_ (relay:unknown-asked $names $rest)))))
(= (relay:unknown-in $names $tree)
   (case $tree
     (((Do ($kind (token $x) (Call (form (LCons (token "@unknown") $_)))) $rest)
       (if (relay:handed-to? $x $names (host:terms-of $rest)) (some $x) (relay:unknown-in $names $rest)))
      ((Do $step $rest2) (relay:unknown-in $names $rest2))
      ((Choose $value $arms) (relay:unknown-in-arms $names $arms))
      ((Test $c $yes $no) (relay:unknown-in-any $names (LCons $c (LCons $yes (LCons $no LNil)))))
      ((Each $trees) (relay:unknown-in-any $names $trees))
      ((Once $one) (relay:unknown-in $names $one))
      ((Collapse $all) (relay:unknown-in $names $all))
      ($_1 none))))
(= (relay:unknown-in-any $names LNil) none)
(= (relay:unknown-in-any $names (LCons $tree $trees)) (case (relay:unknown-in $names $tree) (((some $x) (some $x)) ($_ (relay:unknown-in-any $names $trees)))))
(= (relay:unknown-in-arms $names LNil) none)
(= (relay:unknown-in-arms $names (LCons (Arm $pattern $tree) $arms)) (case (relay:unknown-in $names $tree) (((some $x) (some $x)) ($_ (relay:unknown-in-arms $names $arms)))))
(= (relay:handed-to? $x $names LNil) False)
(= (relay:handed-to? $x $names (LCons $term $terms))
   (if (case $term
         (((form (LCons (token $head) $fields)) (if (if (gslt:member $head $names) (gslt:member $x (gslt:collect-fields petta:formals $fields)) False) True (relay:handed-to? $x $names $fields)))
          ((form $fields2) (relay:handed-to? $x $names $fields2)) ((Run $tree) (relay:handed-to? $x $names (host:terms-of $tree))) ($_ False)))
       True (relay:handed-to? $x $names $terms)))

; ---- a file ----
; (Relay COUNT TEXTS): the functions of the definition first, then every part of the
; file at its place. The equations between two questions belong together. A type is
; what the unfolding has used already, and Relay would check more by it.
(= (relay:program $host $unfolded)
   (case $unfolded
     (((Unfolded $residuals0 $declared (File $items $changes $questions0 $made0))
       (let* (($names (relay:truths (gslt:append $made0 $residuals0)))
              ((LiftedAll $made1 $new1 $n1) (relay:lifted 1 (relay:ifs-residuals $names $made0)))
              ((LiftedAll $residuals1 $new2 $n2) (relay:lifted $n1 (relay:ifs-residuals $names $residuals0)))
              ((LiftedAll $questions1 $new3 $n3) (relay:lifted $n2 (relay:ifs-residuals $names $questions0)))
              ($made2 (gslt:append $made1 (gslt:append $new1 (gslt:append $new2 $new3))))
              ($writing (relay:writing $items (gslt:append $made2 (gslt:append $residuals1 $questions1)))) ($made (relay:live-residuals $writing $made2))
              ($residuals (relay:live-residuals $writing $residuals1)) ($questions (relay:live-residuals $writing $questions1))
              ($as (relay:with-words $host (gslt:append $made (gslt:append $residuals $questions)) (relay:with-bodies $declared (host:with-file $host $declared $changes (gslt:append $made $residuals))))) ($count (gslt:length (file:bodies $items)))
              ((Cut $own $more) (relay:cut $count $residuals)) ($reached (relay:reached $as $made)) ($first (relay:written $as (relay:all-equations False (relay:relations LNil $reached LNil))))
              ($keeps (let (Host $constants $functions $same) $host (gslt:member Keeps $same))) ($apart (relay:changing $changes))
              ($removed (relay:each-removal $changes (relay:equations-there $items $changes)))
              ($rest (relay:in-order $keeps $apart $removed 1 $as $items $own $questions (relay:reached $as $more))) ($defined (relay:definitions $keeps $as $items $changes $removed $own)) ($all0 (relay:with-facts (gslt:append $first (gslt:append $defined $rest)))) ($every (gslt:append $reached (relay:reached $as (gslt:append $residuals $questions)))))
         (case (Refused (relay:reads-own $items) (relay:unknown-asked (relay:asking $every) $every))
           (((Refused (some $name) $_0) (gslt:invalid "a program that reads its own equations or types has others in Relay" $name))
            ((Refused $_2 (some $what)) (gslt:invalid "Relay decides here on a variable that nothing has determined" $what))
            ($_ (case (gslt:bad-in $all0) (((some $bad) (gslt:diagnostic $bad)) ($_1 (let* (($all (relay:with-same $all0 (relay:open-values? $items $every))) ($support (relay:support-for $all)) ($texts (gslt:append $support $all)) ($spaces (relay:spaces $texts)) ($whole (gslt:append $spaces $texts))) (MeTTa (gslt:length $whole) $whole))))))))))
      ($bad2 $bad2))))
; A value that Relay has no form for exists in no run, as a program that makes one is
; refused. So a clause that waits for one is never reached, and neither is an arm.
(= (relay:reached $as LNil) LNil)
(= (relay:reached $as (LCons (Residual $name $patterns $tree $origin) $rest))
   (let $more (relay:reached $as $rest)
     (if (relay:exists? $as $patterns) (LCons (Residual $name $patterns (relay:reached-tree $as $tree) $origin) $more) $more)))
(= (relay:exists? $as $patterns)
   (case (program:wrong (host:terms (host:use $as input) $patterns)) (((some (gslt:bad "PeTTa has no form for this value" $_)) False) ($_1 True))))
(= (relay:reached-tree $as $tree)
   (case $tree
     (((Do ($kind $pattern $value) $rest)
       (if (relay:exists? $as (LCons $pattern LNil)) (Do ($kind $pattern (relay:reached-tree $as $value)) (relay:reached-tree $as $rest)) (Each LNil)))
      ((Choose $value2 $arms) (Choose (relay:reached-tree $as $value2) (relay:reached-arms $as $arms)))
      ((Test $c $yes $no) (Test (relay:reached-tree $as $c) (relay:reached-tree $as $yes) (relay:reached-tree $as $no)))
      ((Each $trees) (Each (relay:reached-each $as $trees)))
      ((Native $word $operands) (Native $word (relay:reached-each $as $operands)))
      ((Once $one) (Once (relay:reached-tree $as $one)))
      ((Collapse $all) (Collapse (relay:reached-tree $as $all)))
      ($_ $tree))))
(= (relay:reached-each $as LNil) LNil)
(= (relay:reached-each $as (LCons $tree $trees)) (LCons (relay:reached-tree $as $tree) (relay:reached-each $as $trees)))
(= (relay:reached-arms $as LNil) LNil)
(= (relay:reached-arms $as (LCons (Arm $pattern $tree) $arms))
   (let $more (relay:reached-arms $as $arms) (if (relay:exists? $as (LCons $pattern LNil)) (LCons (Arm $pattern (relay:reached-tree $as $tree)) $more) $more)))
; The answer of a checked function is one of its body, f-body, and so the body is what is
; written as data for the type Atom.
(= (relay:with-bodies $declared (As $use $functions $words $runs)) (As $use (relay:bodies-answer $declared $functions) $words $runs))
(= (relay:bodies-answer $declared LNil) LNil)
(= (relay:bodies-answer $declared (LCons $entry $rest))
   (LCons (case $entry (((Answers $name $count) (if (program:checked? $name $count $declared) (Answers (str:concat $name "-body") $count) $entry)) ($_ $entry))) (relay:bodies-answer $declared $rest)))
; A word of the language is written as it is, also where Relay has another function of
; this name, if the program applies nothing that only a run knows.
(= (relay:with-words (Host $constants $own $same) $residuals (As $use $functions $words $runs))
   (As $use $functions (gslt:append $words (if (relay:applies-unknown? (relay:all-terms $residuals)) (gslt:append (relay:no-functions $constants $own) (relay:compared $constants)) $constants)) $runs))
(= (relay:compared LNil) LNil)
(= (relay:compared (LCons ($word $constructor) $rest)) (LCons (Compared $word $constructor) (relay:compared $rest)))
; Those of the constants that are no function of the language, as a type.
(= (relay:no-functions LNil $own) LNil)
(= (relay:no-functions (LCons ($word $constructor) $rest) $own)
   (let $more (relay:no-functions $rest $own) (if (program:named-function? $word $own) $more (LCons ($word $constructor) $more))))
(= (relay:all-terms LNil) LNil)
(= (relay:all-terms (LCons $residual $rest)) (gslt:append (case $residual (((Residual $name $patterns $tree $origin) (host:terms-of $tree)) ($_ LNil))) (relay:all-terms $rest)))
(= (relay:unknown-head? $head) (or (petta:formal? $head) (or (== $head "@called") (== $head "@quiet"))))
(= (relay:applies-unknown? LNil) False)
(= (relay:applies-unknown? (LCons $term $terms))
   (if (case $term
         (((form (LCons (token $head) $fields)) (if (relay:unknown-head? $head) True (relay:applies-unknown? $fields)))
          ((form $fields2) (relay:applies-unknown? $fields2)) ((Run $tree) (relay:applies-unknown? (host:terms-of $tree))) ($_ False)))
       True (relay:applies-unknown? $terms)))
(= (relay:cut $n $list) (if (== $n 0) (Cut LNil $list) (case $list (((LCons $first $rest) (let (Cut $own $more) (relay:cut (- $n 1) $rest) (Cut (LCons $first $own) $more))) ($_ (Cut LNil LNil))))))
(= (relay:written $as LNil) LNil)
(= (relay:written $as (LCons $residual $rest))
   (LCons (case (host:equation $as (relay:no-answer-in $residual)) (((gslt:bad $why $what) (gslt:bad $why $what)) ($form (gslt:transform-text (relay:words $form))))) (relay:written $as $rest)))
; If the subject of a case has no answer, Relay asks the arms about the word Empty, and
; a variable takes it. In PeTTa only an arm for Empty does, so such a case gets one
; without an answer. One arm alone is a let.
(= (relay:no-answer-in $residual)
   (case $residual (((Residual $name $patterns $tree $origin) (Residual $name $patterns (relay:no-answer $tree) $origin)) ($_ $residual))))
(= (relay:no-answer $tree)
   (case $tree
     (((Choose $value $arms)
       (let* (($now (relay:no-answer $value)) ($then (relay:no-answer-arms $arms)))
         (case $then
           (((LCons (Arm $pattern $only) LNil) (if (== $pattern (token "Empty")) (Choose $now $then) (Do ((case $pattern (((token $text) (if (petta:formal? $text) Bind Let)) ($_ Let))) $pattern $now) $only)))
            ($_1 (Choose $now (if (if (case $now (((Leaf $_2) False) ((Call (form (LCons (token "@decons") $_5))) False) ($_3 True))) (relay:takes-empty? $then) False) (LCons (Arm (token "Empty") (code:none)) $then) $then)))))))
      ((Do ($kind $pattern2 $value2) $rest) (Do ($kind $pattern2 (relay:no-answer $value2)) (relay:no-answer $rest)))
      ((Test $c $yes $no) (Test (relay:no-answer $c) (relay:no-answer $yes) (relay:no-answer $no)))
      ((Each $trees) (Each (relay:no-answer-each $trees)))
      ((Native $word $operands) (Native $word (relay:no-answer-each $operands)))
      ((Once $one) (Once (relay:no-answer $one)))
      ((Collapse $all) (Collapse (relay:no-answer $all)))
      ($_4 $tree))))
(= (relay:no-answer-each LNil) LNil)
(= (relay:no-answer-each (LCons $tree $trees)) (LCons (relay:no-answer $tree) (relay:no-answer-each $trees)))
(= (relay:no-answer-arms LNil) LNil)
(= (relay:no-answer-arms (LCons (Arm $pattern $tree) $arms)) (LCons (Arm $pattern (relay:no-answer $tree)) (relay:no-answer-arms $arms)))
; Whether one of these arms is a variable, with none for Empty before it.
(= (relay:takes-empty? LNil) False)
(= (relay:takes-empty? (LCons (Arm $pattern $tree) $arms))
   (case $pattern (((token $text) (if (== $text "Empty") False (if (petta:formal? $text) True (relay:takes-empty? $arms)))) ($_ (relay:takes-empty? $arms)))))
(= (relay:quoted-type $form) (case $form (((token $text) $text) ($_ (gslt:transform-text (petta:form1 "quote" $form))))))
; Without the facts if nothing asks for them.
(= (relay:with-facts $texts)
   (let $others (relay:without-facts $texts) (if (relay:any-says? "(petta-declared " $others) $texts $others)))
(= (relay:without-facts LNil) LNil)
(= (relay:without-facts (LCons $text $texts))
   (let $more (relay:without-facts $texts) (if (case $text (((gslt:bad $_ $_1) False) ($_2 (str:starts-with $text "(= (petta-declared ")))) $more (LCons $text $more))))
; N is the number of the next equation. One that can go is noted as soon as it is there.
(= (relay:in-order $keeps $apart $removed $n $as LNil $residuals $questions $before) (relay:written $as (relay:all-equations $keeps (relay:relations $apart $before LNil))))
(= (relay:in-order $keeps $apart $removed $n $as (LCons $item $items) $residuals $questions $before)
   (case $item
     (((Equation $_)
       (let* (((LCons $residual $others) $residuals) ($id (relay:own-id $n)) ($next (+ $n 1)))
         (if (relay:can-go? $id $removed)
             (gslt:append (relay:written $as (relay:all-equations $keeps (relay:relations $apart (gslt:append $before (LCons $residual LNil)) LNil)))
               (LCons (gslt:formatted "!(let $_ (add-atom &petta-equations (there {})) (empty))" ($id)) (relay:in-order $keeps $apart $removed $next $as $items $others $questions LNil)))
             (relay:in-order $keeps $apart $removed $next $as $items $others $questions (gslt:append $before (LCons $residual LNil))))))
      ((Asks $asked)
       (let* (((LCons $question $later) $questions) ($equations (relay:written $as (relay:all-equations $keeps (relay:relations $apart $before LNil)))))
         (gslt:append $equations (LCons (relay:question $as $question) (relay:in-order $keeps $apart $removed $n $as $items $residuals $later LNil)))))
      ; What it declares is a fact before the next question, see relay:with-facts.
      ((Type (form (LCons $_4 (LCons $declares (LCons $its LNil)))))
       (LCons (gslt:formatted "(= (petta-declared {}) {})" ((gslt:transform-text $declares) (relay:quoted-type (file:plain $its))))
         (relay:in-order $keeps $apart $removed $n $as $items $residuals $questions $before)))
      ((Added $form1) (relay:in-order $keeps $apart $removed $n $as $items $residuals $questions $before))
      ; A type of an expression, as (: (item 1) A), is one as well.
      ((Fact (form (LCons (token ":") (LCons (form $expression) (LCons $its1 LNil)))))
       (LCons (gslt:formatted "(= (petta-declared {}) {})" ((gslt:transform-text (file:plain (form $expression))) (relay:quoted-type (file:plain $its1))))
         (relay:in-order $keeps $apart $removed $n $as $items $residuals $questions $before)))
      ((Fact $form2) (LCons (gslt:transform-text (file:plain $form2)) (relay:in-order $keeps $apart $removed $n $as $items $residuals $questions $before))))))

; ---- equations that come and go ----
; In PeTTa a word is a function as long as it has an equation. So each one brings its own
; last equation, (= (f $x) (empty)), and takes it away again. remove-atom takes all
; equations that can be equal to the one it has. Which these are, the text says, and
; &petta-equations holds how many of each there are: (there N) for one that was added, and
; (there own-N) for the Nth of the file.
(= (relay:own-id $n) (gslt:format "own-{}" $n))
(= (relay:changing $changes) (gslt:dedup (relay:each-changing $changes)))
(= (relay:each-changing LNil) LNil)
(= (relay:each-changing (LCons $change $rest))
   (let $more (relay:each-changing $rest) (case $change (((Change $n $word (form (LCons $_ (LCons $head $_1)))) (LCons (file:word-of $head) $more)) ($_2 $more)))))
; (There ID EQUATION) for all that can be there.
(= (relay:equations-there $items $changes) (gslt:append (relay:own-there 1 $items) (relay:added-there $changes)))
(= (relay:own-there $n LNil) LNil)
(= (relay:own-there $n (LCons $item $rest)) (case $item (((Equation $form) (LCons (There (relay:own-id $n) $form) (relay:own-there (+ $n 1) $rest))) ($_ (relay:own-there $n $rest)))))
(= (relay:added-there LNil) LNil)
(= (relay:added-there (LCons $change $rest))
   (let $more (relay:added-there $rest) (case $change (((Change $n "add-atom" $form) (LCons (There (repr $n) $form) $more)) ($_ $more)))))
; (Removal N IDS) for each remove-atom.
(= (relay:each-removal LNil $there) LNil)
(= (relay:each-removal (LCons $change $rest) $there)
   (let $more (relay:each-removal $rest $there) (case $change (((Change $n "remove-atom" $form) (LCons (Removal $n (relay:equal-ones (relay:apart $form) $there)) $more)) ($_ $more)))))
(= (relay:equal-ones $form LNil) LNil)
(= (relay:equal-ones $form (LCons (There $id $here) $rest))
   (let $more (relay:equal-ones $form $rest) (if (== (petta:unified $form $here LNil) none) $more (LCons $id $more))))
(= (relay:apart $form)
   (case $form (((token $text) (if (petta:formal? $text) (token (str:concat $text " ~")) $form)) ((form $fields) (form (relay:each-apart $fields))) ($_ $form))))
(= (relay:each-apart LNil) LNil)
(= (relay:each-apart (LCons $form $forms)) (LCons (relay:apart $form) (relay:each-apart $forms)))
(= (relay:can-go? $id LNil) False)
(= (relay:can-go? $id (LCons (Removal $n $ids) $rest)) (if (gslt:member $id $ids) True (relay:can-go? $id $rest)))
; The functions that add and remove them.
(= (relay:definitions $keeps $as $items $changes $removed $own)
   (let* (($count (relay:count-own $items)) ((Cut $first $added) (relay:cut $count $own)))
     (gslt:append (relay:each-definition $keeps $as $removed $changes $added) (gslt:append (relay:each-takes $keeps $as $removed 1 $first) (relay:each-undefinition $removed)))))
(= (relay:count-own LNil) 0)
(= (relay:count-own (LCons $item $rest)) (let $more (relay:count-own $rest) (case $item (((Equation $_) (+ $more 1)) ($_1 $more)))))
(= (relay:texts-of $keeps $as $residual) (relay:written $as (relay:all-equations $keeps (relay:relations LNil (LCons $residual LNil) LNil))))
(= (relay:each-definition $keeps $as $removed LNil $added) LNil)
(= (relay:each-definition $keeps $as $removed (LCons $change $rest) $added)
   (case $change
     (((Change $n "add-atom" $form)
       (let* (((LCons $residual $others) $added) ($texts (relay:texts-of $keeps $as $residual)) ($id (repr $n)) ($more (relay:each-definition $keeps $as $removed $rest $others)))
         (case (gslt:bad-in $texts)
           (((some $bad) (LCons $bad $more))
            ($_0 (LCons (gslt:formatted "(= (petta-define-{}) {})" ($n (relay:doing "add-atom" $texts (gslt:formatted "(let $_ (add-atom &petta-equations (there {})) True)" ($id)))))
                   (gslt:append (relay:takes $removed $id $texts) $more)))))))
      ($_ (relay:each-definition $keeps $as $removed $rest $added)))))
(= (relay:doing $word LNil $end) $end)
(= (relay:doing $word (LCons $text $texts) $end) (gslt:formatted "(let $_ ({} &self {}) {})" ($word $text (relay:doing $word $texts $end))))
(= (relay:takes $removed $id $texts)
   (if (relay:can-go? $id $removed) (LCons (gslt:formatted "(= (petta-take {}) {})" ($id (relay:doing "remove-atom" $texts "True"))) LNil) LNil))
(= (relay:each-takes $keeps $as $removed $n LNil) LNil)
(= (relay:each-takes $keeps $as $removed $n (LCons $residual $rest))
   (let* (($id (relay:own-id $n)) ($more (relay:each-takes $keeps $as $removed (+ $n 1) $rest)))
     (if (relay:can-go? $id $removed) (gslt:append (relay:takes $removed $id (relay:texts-of $keeps $as $residual)) $more) $more)))
(= (relay:each-undefinition LNil) LNil)
(= (relay:each-undefinition (LCons (Removal $n $ids) $rest)) (LCons (gslt:formatted "(= (petta-undefine-{}) {})" ($n (relay:without-all $ids))) (relay:each-undefinition $rest)))
(= (relay:without-all $ids)
   (case $ids
     ((LNil "False") ((LCons $only LNil) (gslt:formatted "(petta-without {})" ($only)))
      ((LCons $id $more) (gslt:formatted "(let $first (petta-without {}) (let $others {} (if $first True $others)))" ($id (relay:without-all $more)))))))
(= (relay:question $as $question)
   (case $question
     (((Residual $name $patterns $tree $origin)
       (case (host:equation $as (Residual $name $patterns (relay:no-answer (relay:tree LNil "q" $tree)) $origin))
         (((form (LCons (token "=") (LCons $_ (LCons $body LNil)))) (let $text (gslt:transform-text (file:asking (relay:words $body))) (str:concat "!" $text)))
          ($bad $bad))))
      ($bad2 $bad2))))
; An equation of the program that it can read itself has another form here.
(= (relay:reads-own $items)
   (let* (($self (file:self $items)) ($reads (file:only-read (file:reads-of-each $self (file:running-meant $items))))) (relay:first-read $reads $items)))
(= (relay:first-read $reads LNil) none)
(= (relay:first-read $reads (LCons $item $items))
   (case $item
     (((Equation $form) (if (file:any-may-match? $reads $form) (some (gslt:transform-text (file:plain $form))) (relay:first-read $reads $items)))
      ((Type $form1) (if (file:any-may-match? $reads $form1) (some (gslt:transform-text $form1)) (relay:first-read $reads $items)))
      ((Fact (form (LCons (token ":") $declares))) (if (file:any-may-match? $reads (form (LCons (token ":") $declares))) (some (gslt:transform-text (form (LCons (token ":") $declares)))) (relay:first-read $reads $items)))
      ($_ (relay:first-read $reads $items)))))
