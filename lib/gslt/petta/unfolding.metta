; A definition unfolded into a program.
;
; A program asks judgments of its language about terms of which most is known
; beforehand. Such a question is replaced by what the equations of the judgment
; say, if the known part of its operands decides which of them apply, and so
; are the questions in it. What stays needs a value that only a run has:
;
;    (small:value ("If" ("Quote" $c) ("Red") ("Quote" $b)))
;
; becomes (case $c ((("True") ("Red")) ($u $b))). The answers stay the same, each
; as often as before: all equations that apply are taken, and a value goes to
; the places of its variable.
;
; A question that has a name becomes a call of that name, so the functions of a
; program stay functions. A question that contains an earlier one of its kind
; could go on for ever and stays as it is.

; (World TABLE MORE NAMES LAWFUL): the equations of a function as (Clause INPUTS
; TREE), in a table and as pairs (FUNCTION CLAUSE) of the program, the questions
; with a name, (Named NAME FORMALS FUNCTION OPERANDS) for a function and (Asked
; FUNCTION WORD) for what only a run can answer, and (Normal FUNCTION
; LABELS), the function that builds normal forms and the constructors that it
; changes.

; ---- what is known ----

; True, False, or Open if only a run can tell.
(= (unfold:same $a $b)
   (case ($a $b)
     ((((token $x) (token $y)) (if (code:same-formal $x $y) True (if (or (petta:formal? $x) (petta:formal? $y)) Open False)))
      (((form $xs) (form $ys)) (unfold:same-fields $xs $ys))
      (((token $x2) $_) (if (petta:formal? $x2) Open False))
      (($_2 (token $y2)) (if (petta:formal? $y2) Open False)))))
(= (unfold:same-fields $xs $ys)
   (case ($xs $ys)
     (((LNil LNil) True)
      (((LCons $x $more) (LCons $y $rest))
       (case (unfold:same $x $y)
         ((False False)
          (True (unfold:same-fields $more $rest))
          (Open (case (unfold:same-fields $more $rest) ((False False) ($_ Open)))))))
      ($_2 False))))

; (Yes VALUES), No or Open. VALUES are pairs (FORMAL TERM), and a formal that has
; one already is compared.
(= (unfold:match $pattern $term $values)
   (case $pattern
     (((token $p)
       (if (petta:formal? $p)
           (case (gslt:lookup-type $values $p)
             ((none (Yes (LCons ($p $term) $values)))
              ((some $before) (case (unfold:same $before $term) ((True (Yes $values)) (False No) ($_ Open))))))
           (case $term (((token $t) (if (== $p $t) (Yes $values) (if (petta:formal? $t) Open No))) ($_2 No)))))
      ((form $ps)
       (case $term
         (((form $ts) (unfold:match-all $ps $ts $values))
          ((token $t2) (if (petta:formal? $t2) Open No))))))))
(= (unfold:match-all $ps $ts $values)
   (case ($ps $ts)
     (((LNil LNil) (Yes $values))
      (((LCons $p $more) (LCons $t $rest))
       (case (unfold:match $p $t $values)
         (((Yes $now) (unfold:match-all $more $rest $now))
          (No No)
          (Open (case (unfold:match-all $more $rest $values) ((No No) ($_ Open)))))))
      ($_2 No))))

; (Fits VALUES STEPS) or No. Where only a run can tell, a step for it stays:
; PATTERN has to match a value of the run, for which VALUES have "$that N".
(= (unfold:fit $pattern $term $values $steps)
   (case $pattern
     (((token $p)
       (if (petta:formal? $p)
           (case (gslt:lookup-type $values $p)
             ((none (Fits (LCons ($p $term) $values) $steps))
              ((some $before)
               (case (unfold:same $before $term)
                 ((True (Fits $values $steps)) (False No) ($_ (unfold:later $pattern $term $values $steps)))))))
           (case $term
             (((token $t) (if (== $p $t) (Fits $values $steps) (if (petta:formal? $t) (unfold:later $pattern $term $values $steps) No)))
              ($_2 No)))))
      ((form $ps)
       (case $term
         (((form $ts) (unfold:fit-all $ps $ts $values $steps))
          ((token $t2) (if (petta:formal? $t2) (unfold:later $pattern $term $values $steps) No))))))))
(= (unfold:fit-all $ps $ts $values $steps)
   (case ($ps $ts)
     (((LNil LNil) (Fits $values $steps))
      (((LCons $p $more) (LCons $t $rest))
       (case (unfold:fit $p $t $values $steps) (((Fits $now $then) (unfold:fit-all $more $rest $now $then)) ($_ No))))
      ($_2 No))))
(= (unfold:later $pattern $term $values $steps)
   (let $that (gslt:format "$that {}" (gslt:length $steps))
     (Fits (LCons ($that $term) $values) (gslt:append $steps (LCons (Let $pattern (Leaf (token $that))) LNil)))))

; ---- a tree ----
; VALUES are those of the formals of TREE. ABOVE holds the questions that led
; here, and AT gives the formals that stay a name that no other place has: the
; place is AT with the name in the pattern.

(= (unfold:tree $world $above $at $values $tree)
   (case $tree
     (((Leaf $term) (Leaf (code:put $values $term)))
      ((Call $call) (unfold:call $world $above $at (code:put $values $call)))
      ((Do ($kind $pattern $value) $rest)
       (let (Parts $steps $core) (code:parts (unfold:tree $world $above (code:into $at 1) $values $value))
         (code:after $steps (unfold:bound $world $above (code:into $at 2) $values $pattern $core $rest))))
      ((Choose $value2 $arms)
       (let $asked (unfold:tree $world $above (code:into $at 1) $values $value2)
         (case $arms
           (((LCons (Arm (token "Empty") $none) $others)
             (let $without (unfold:tree $world $above (code:into $at 0) $values $none) (unfold:or-none $world $above $at $values $asked $others $without)))
            ($_3 (unfold:answered $world $above $at $values $asked $arms))))))
      ((Test $condition $yes $no)
       (let (Parts $steps3 $core3) (code:parts (unfold:tree $world $above (code:into $at 1) $values $condition))
           (case $core3
             (((Leaf (token "True")) (code:after $steps3 (unfold:tree $world $above (code:into $at 2) $values $yes)))
              ((Leaf (token "False")) (code:after $steps3 (unfold:tree $world $above (code:into $at 3) $values $no)))
              ((Each LNil) (code:after $steps3 (code:none)))
              ; An inference with "not J" that cannot go on has no derivation.
              ; Another one of the same judgment asks J already.
              ($_ (let* (($then (unfold:tree $world $above (code:into $at 2) $values $yes)) ($else (unfold:tree $world $above (code:into $at 3) $values $no)))
                    (if (and (== $then (code:none)) (== $else (code:none))) (code:none)
                        (case (case (unfold:collected $steps3 $core3) (((some $question) (unfold:decision $question True (Always $else) $then)) ($_1 none)))
                          (((some $decided) $decided)
                           ($_4 (code:after $steps3 (Test $core3 $then $else))))))))))))
      ((Each $trees) (code:together (unfold:trees $world $above $at 1 $values $trees)))
      ((Once $one)
       (case (unfold:tree $world $above (code:into $at 1) $values $one)
         (((Leaf $term2) (Leaf $term2)) ((Each LNil) (code:none))
          ($tree2 (case (unfold:known-answers $tree2)
                    (((some (LCons $term3 $terms)) (if (unfold:all-same? $term3 $terms) (Leaf $term3) (Once $tree2)))
                     ($_1 (unfold:one-of $world $tree2))))))))
      ((Collapse $all)
       (let $answers (unfold:tree $world $above (code:into $at 1) $values $all)
         (case (unfold:known-answers $answers)
           (((some $terms) (Leaf (form $terms))) ($_2 (Collapse $answers)))))))))
; The question of (== (collapse QUESTION) ()), if that is all there is.
(= (unfold:collected $steps $core)
   (case ($steps $core)
     ((((LCons (Bind (token $v) (Collapse $question)) LNil) (Call (form (LCons (token "==") (LCons (token $w) (LCons (form LNil) LNil))))))
       (if (== $v $w) (some $question) none))
      ($_ none))))
; Whether a decision has an answer is a decision: QUESTION with FOUND in the place of
; each answer and NONE where it has none, as (some TREE), or none if the question is
; more than matches and tests. With several answers each would go on, so there may
; be SEVERAL only if one is as good as all. FOUND is (Always TREE), or (Arms WORLD
; ABOVE AT VALUES ARMS) for the arms of a case that take the answer.
(= (unfold:decision $question $several $found $none)
   (case $question
     (((Each LNil) (some $none))
      ((Leaf $term)
       (some (case $found (((Always $tree) $tree) ((Arms $world $above $at $values $arms) (unfold:selected $world $above $at 1 $values $term $arms LNil))))))
      ((Do (Let (token "True") (Call $test)) $rest)
       (case (unfold:decision $rest $several $found $none) (((some $then) (some (Test (Call $test) $then $none))) ($_ none))))
      ((Do ($kind $pattern (Leaf $value)) $rest2)
       (case (if (== $kind Bind) none (unfold:decision $rest2 $several $found $none))
         (((some $then2) (some (Choose (Leaf $value) (LCons (Arm $pattern $then2) (LCons (Arm (token "$_") $none) LNil))))) ($_1 none))))
      ; A question with no other answer than True.
      ((Do (Let (token "True") $asked) $rest3)
       (case (if (unfold:only-true? $asked) (unfold:decision $rest3 $several $found $none) none)
         (((some $then3) (unfold:decision $asked True (Always $then3) $none)) ($_5 none))))
      ((Test $condition $yes $no)
       (case ((unfold:decision $yes $several $found $none) (unfold:decision $no $several $found $none))
         ((((some $a) (some $b)) (some (Test $condition $a $b))) ($_2 none))))
      ((Once $one) (unfold:decision $one True $found $none))
      ((Each (LCons $first $more))
       (if $several
           (case (unfold:decision (Each $more) True $found $none) (((some $others) (unfold:decision $first True $found $others)) ($_3 none)))
           none))
      ($_4 none))))
(= (unfold:trees $world $above $at $n $values LNil) LNil)
(= (unfold:trees $world $above $at $n $values (LCons $tree $trees))
   (LCons (unfold:tree $world $above (code:into $at $n) $values $tree) (unfold:trees $world $above $at (+ $n 1) $values $trees)))
(= (unfold:all-same? $term LNil) True)
(= (unfold:all-same? $term (LCons $other $more)) (if (== (unfold:same $term $other) True) (unfold:all-same? $term $more) False))
; One listing of the bag that is made from a list is this list.
(= (unfold:one-of (World $table $more $names $lawful) $tree)
   (case $tree
     (((Call (form (LCons (token $function) (LCons (form (LCons (token "collection:bag") (LCons $list LNil))) LNil))))
       (if (gslt:member (Lists $function) $names) (Leaf (unfold:as-list $list)) (Once $tree)))
      ($_ (Once $tree)))))
(= (unfold:as-list $list) (case $list (((form $terms) (program:list $terms)) ($_ $list))))
(= (unfold:known-answers $tree)
   (case $tree
     (((Leaf $term) (some (LCons $term LNil)))
      ((Each $trees) (unfold:all-known $trees))
      ($_ none))))
(= (unfold:all-known LNil) (some LNil))
(= (unfold:all-known (LCons $tree $trees))
   (case $tree
     (((Leaf $term) (case (unfold:all-known $trees) (((some $terms) (some (LCons $term $terms))) ($_ none))))
      ($_2 none))))

(= (unfold:bound $world $above $at $values $pattern $core $rest)
   (case $core
     (((Each LNil) (code:none))
      ((Leaf $term)
       (case (unfold:match $pattern $term $values)
         (((Yes $now) (unfold:tree $world $above $at $now $rest))
          (No (code:none))
          (Open (unfold:kept $world $above $at $values $pattern $core $rest)))))
      ; Each of several answers goes on by itself if the host has no value for
      ; one, or if a question in REST needs to know it.
      ((Each $trees)
       (let $kept (if (unfold:any-code? $trees) none (unfold:kept $world $above $at $values $pattern $core $rest))
         (if (if (== $kept none) True (or (unfold:decided? $pattern $kept) (unfold:asks? $world $kept)))
             (code:together (unfold:each-bound $world $above $at 1 $values $pattern $trees $rest)) $kept)))
      ($_ (unfold:kept $world $above $at $values $pattern $core $rest)))))
(= (unfold:each-bound $world $above $at $n $values $pattern LNil $rest) LNil)
(= (unfold:each-bound $world $above $at $n $values $pattern (LCons $tree $trees) $rest)
   (let (Parts $steps $core) (code:parts $tree)
     (LCons (code:after $steps (unfold:bound $world $above (code:into $at $n) $values $pattern $core $rest))
       (unfold:each-bound $world $above $at (+ $n 1) $values $pattern $trees $rest))))
; Whether known answers are compared with a constant and nothing else is left.
(= (unfold:decided? $pattern $kept)
   (case ($pattern $kept)
     ((((token $text) (Do ($kind $_ $answers) (Leaf $term)))
       (if (petta:formal? $text) False (not (== (unfold:known-answers $answers) none))))
      ($_1 False))))
(= (unfold:any-code? LNil) False)
(= (unfold:any-code? (LCons $tree $trees))
   (let (Parts $steps $core) (code:parts $tree)
     (case $core (((Leaf $term) (if (host:value? $term) (unfold:any-code? $trees) True)) ($_ (unfold:any-code? $trees))))))
; Whether a question for the definition is left in TREE. A listing is one that
; the host answers.
(= (unfold:asks? $world $tree) (unfold:any-asks? $world (host:terms-of $tree)))
(= (unfold:any-asks? $world LNil) False)
(= (unfold:any-asks? $world (LCons $term $terms))
   (if (case $term
         (((form (LCons (token $head) $fields)) (if (unfold:definition-asked? $world $head) True (unfold:any-asks? $world $fields)))
          ((form $fields2) (unfold:any-asks? $world $fields2))
          ($_ False)))
       True (unfold:any-asks? $world $terms)))
(= (unfold:definition-asked? (World $table $more $names $lawful) $head)
   (if (gslt:member (Lists $head) $names) False (not (== (unfold:table-get $table $head) LNil))))
(= (unfold:kept $world $above $at $values $pattern $core $rest)
   (let $now (unfold:renamed $at (petta:formals $pattern) $values)
     (Do ((unfold:kind $values $pattern) (code:put $now $pattern) $core) (unfold:tree $world $above $at $now $rest))))
(= (unfold:kind $values $pattern)
   (case $pattern
     (((token $text) (if (petta:formal? $text) (case (gslt:lookup-type $values $text) ((none Bind) ($_ Let))) Let))
      ($_2 Let))))
(= (unfold:renamed $at LNil $values) $values)
(= (unfold:renamed $at (LCons $formal $formals) $values)
   (let $now (case (gslt:lookup-type $values $formal)
               ((none (LCons ($formal (token (gslt:format "{} {}{}" (unfold:own-name $formal) $at (unfold:own-name $formal)))) $values)) ($_ $values)))
     (unfold:renamed $at $formals $now)))
(= (unfold:own-name $formal) (let* (($parts (str:split " " $formal)) (($name $_) (decons-atom $parts))) $name))

(= (unfold:answered $world $above $at $values $asked $arms)
   (let (Parts $steps $core) (code:parts $asked) (code:after $steps (unfold:chosen $world $above (code:into $at 2) $values $core $arms))))
; ARMS for the answers of ASKED, and WITHOUT if it has none. If ASKED only
; compares and then gives a known term, the arms go on with that term, and
; matching.metta makes one case of both.
(= (unfold:or-none $world $above $at $values $asked $arms $without)
   (if (== $without (code:none)) (unfold:answered $world $above $at $values $asked $arms)
       (case $asked
         (((Each LNil) $without)
          ((Leaf $_) (unfold:answered $world $above $at $values $asked $arms))
          ($_1
           (case (if (unfold:only-tests? $asked) (unfold:decision $asked False (Arms $world $above $at $values $arms) $without) none)
             (((some $decided) $decided)
              ($_2
           (if (unfold:only-compares? $asked)
               (let $found (token (gslt:format "$v {}$v" $at))
                 (code:together
                   (LCons (unfold:answered $world $above $at $values $asked $arms)
                     (LCons (Do (Bind $found (Collapse $asked)) (Test (Call (petta:form2 "==" $found (form LNil))) $without (code:none))) LNil))))
               (Choose $asked (LCons (Arm (token "Empty") $without) (unfold:arms $world $above (code:into $at 2) 1 $values $arms))))))))))))
(= (unfold:only-true? $tree)
   (case $tree
     (((Leaf $term) (== $term (token "True")))
      ((Do $step $rest) (unfold:only-true? $rest))
      ((Test $condition $yes $no) (if (unfold:only-true? $yes) (unfold:only-true? $no) False))
      ((Once $one) (unfold:only-true? $one))
      ((Each $trees) (unfold:each-only-true? $trees))
      ($_ False))))
(= (unfold:each-only-true? LNil) True)
(= (unfold:each-only-true? (LCons $tree $trees)) (if (unfold:only-true? $tree) (unfold:each-only-true? $trees) False))
; A test of the host is asked, not only a match.
(= (unfold:only-tests? $tree)
   (case $tree
     (((Do (Let (token "True") (Call $test)) $rest) True)
      ((Once $one) (unfold:only-tests? $one))
      ((Test $condition $yes $no) True)
      ($_ False))))
(= (unfold:only-compares? $tree)
   (case $tree
     (((Do (Let $pattern (Leaf $_)) $rest) (unfold:only-compares? $rest))
      ((Leaf $_1) True)
      ($_2 False))))
(= (unfold:chosen $world $above $at $values $core $arms)
   (case $core
     (((Each LNil) (code:none))
      ((Leaf $term) (unfold:selected $world $above $at 1 $values $term $arms LNil))
      ((Each $trees)
       (case (if (unfold:any-code? $trees) (unfold:known-answers $core) none)
         (((some $terms) (code:together (unfold:each-chosen $world $above $at 1 $values $terms $arms)))
          ($_1 (Choose $core (unfold:arms $world $above $at 1 $values $arms))))))
      ; A test with a known term in one of its branches: the arms go into both.
      ((Test $condition $yes $no)
       (if (or (unfold:known-term? $yes) (unfold:known-term? $no))
           (Test $condition (unfold:answered $world $above (code:into $at 1) $values $yes $arms) (unfold:answered $world $above (code:into $at 2) $values $no $arms))
           (Choose $core (unfold:arms $world $above $at 1 $values $arms))))
      ((Call (form (LCons (token $function) $_2)))
       (let (World $table $more $names $lawful) $world
         (Choose $core (unfold:arms $world $above $at 1 $values (if (gslt:member (TruthOnly $function) $names) (unfold:for-truths $arms) $arms)))))
      ($_ (Choose $core (unfold:arms $world $above $at 1 $values $arms))))))
(= (unfold:known-term? $tree) (case $tree (((Leaf (form $_)) True) ($_1 False))))
; ARMS for a value that is True or False. The second one can take what is left.
(= (unfold:for-truths $arms)
   (case $arms
     (((LCons (Arm $first $yes) (LCons (Arm $second $no) $_))
       (case ((unfold:truth-in $first) (unfold:truth-in $second))
         ((("True" "False") (LCons (Arm $first $yes) (LCons (Arm (token "$_") $no) LNil)))
          (("False" "True") (LCons (Arm $second $no) (LCons (Arm (token "$_") $yes) LNil)))
          ($_1 $arms))))
      ($_2 $arms))))
(= (unfold:truth-in $pattern)
   (case $pattern
     (((form (LCons (token "\"True\"") LNil)) "True") ((form (LCons (token "\"False\"") LNil)) "False") ($_ none))))
(= (unfold:each-chosen $world $above $at $n $values LNil $arms) LNil)
(= (unfold:each-chosen $world $above $at $n $values (LCons $term $terms) $arms)
   (LCons (unfold:selected $world $above (code:into $at $n) 1 $values $term $arms LNil) (unfold:each-chosen $world $above $at (+ $n 1) $values $terms $arms)))
; The arms that can take TERM, up to the first that surely does.
(= (unfold:selected $world $above $at $n $values $term LNil $before) (unfold:undecided $term $before))
(= (unfold:selected $world $above $at $n $values $term (LCons (Arm $pattern $tree) $rest) $before)
   (case (unfold:match $pattern $term $values)
     ((No (unfold:selected $world $above $at (+ $n 1) $values $term $rest $before))
      ((Yes $now)
       (if (== $before LNil) (unfold:tree $world $above (code:into $at $n) $now $tree)
           (unfold:undecided $term (LCons (unfold:arm $world $above (code:into $at $n) $values $pattern $tree) $before))))
      (Open (let $arm (unfold:arm $world $above (code:into $at $n) $values $pattern $tree)
              (unfold:selected $world $above $at (+ $n 1) $values $term $rest (LCons $arm $before)))))))
(= (unfold:undecided $term $before)
   (if (== $before LNil) (code:none) (Choose (Leaf $term) (gslt:reverse $before))))
(= (unfold:arm $world $above $at $values $pattern $tree)
   (let $now (unfold:renamed $at (petta:formals $pattern) $values)
     (Arm (code:put $now $pattern) (unfold:tree $world $above $at $now $tree))))
(= (unfold:arms $world $above $at $n $values LNil) LNil)
(= (unfold:arms $world $above $at $n $values (LCons (Arm $pattern $tree) $arms))
   (LCons (unfold:arm $world $above (code:into $at $n) $values $pattern $tree)
          (unfold:arms $world $above $at (+ $n 1) $values $arms)))

; ---- a question ----

(= (unfold:call $world $above $at $call)
   (let* (((form (LCons (token $function) $operands)) $call) ((World $table $more $names (Normal $normal $labels)) $world))
     (case (if (== $function $normal) (normal) $function)
       (((normal)
         (let (LCons $term LNil) $operands
           (if (== (petta:only (petta:labels-in $term) $labels) LNil) (Leaf $term) (Call $call))))
        ("binding:at"
         (case $operands
           (((LCons (form (LCons (token "binding:scope") $body)) (LCons $term LNil)) (Leaf (code:opened $body $term)))
            ($_ (Call $call)))))
        ("binding:same" (unfold:compared $call $operands))
        ("==" (unfold:compared $call $operands))
        ($_2 (unfold:asked $world $above $at $call $function $operands))))))
(= (unfold:compared $call (LCons $a (LCons $b LNil)))
   (case (unfold:same $a $b)
     ((True (Leaf (token "True"))) (False (Leaf (token "False"))) ($_ (Call $call)))))
(= (unfold:asked $world $above $at $call $function $operands)
   (case (let (World $_ $_1 $names $_2) $world (unfold:named $names $function $operands none))
     (((some $here) (Call $here))
      ((word $word $kinds $unevaluated $parts) (Native $word (unfold:parts $world $above $at 1 $function $unevaluated $kinds $parts)))
      ((read $term) (Leaf $term))
      ; Where nothing can go wrong, there is no error to keep.
      ((quiet $applied $here) (let $tree (unfold:call $world $above $at $applied) (if (unfold:harmless? $tree) $tree (Call $here))))
      (nothing (code:none))
      ((yes-or-no $test) (Test (Call $test) (Leaf (token "True")) (code:none)))
      (other (Call $call))
      (none
       (let* (($clauses (unfold:clauses-of $world $function $operands)) ($size (unfold:sizes $operands)))
         (if (== $clauses LNil) (if (unfold:defined? $world $function) (code:none) (Call $call))
             (if (unfold:growing $above $function $operands $size) (Call $call)
                 (case (unfold:taken $clauses $operands)
                   (((Taken $found)
                     (code:together (unfold:found $world (LCons (Asked $function $operands $size) $above) $at 1 $found)))
                    ; Facts that are only asked for whether one is there.
                    ($_ (if (let (World $_3 $_4 $names2 $_5) $world (gslt:member (Heads $function) $names2))
                            (code:together (unfold:found $world $above $at 1 (unfold:fitting $clauses $operands))) (Call $call))))))))))))

(= (unfold:harmless? $tree)
   (case $tree
     (((Leaf $_) True)
      ((Call (form (LCons (token $head) $_1))) (gslt:member $head (LCons "==" (LCons "@unknown" (LCons "@made" LNil)))))
      ((Do ($kind $pattern $value) $rest) (if (unfold:harmless? $value) (unfold:harmless? $rest) False))
      ((Test $condition $yes $no) (if (unfold:harmless? $condition) (if (unfold:harmless? $yes) (unfold:harmless? $no) False) False))
      ((Each $trees) (unfold:all-harmless? $trees))
      ($_2 False))))
(= (unfold:all-harmless? LNil) True)
(= (unfold:all-harmless? (LCons $tree $trees)) (if (unfold:harmless? $tree) (unfold:all-harmless? $trees) False))
(= (unfold:clauses-of (World $table $more $names $lawful) $function $operands)
   (gslt:append (unfold:added $function $more) (unfold:clauses-for $table $function $operands)))
; Whether there are clauses at all. If only none fits, there is no answer.
(= (unfold:defined? (World $table $more $names $lawful) $function) (not (== (unfold:table-get $table $function) LNil)))
; A table is a map from functions to their clauses. A function with many has them
; also by the constructors at the front of the first input, "FUNCTION|C/D" for
; (C (D ...) ...), "FUNCTION|C" and "FUNCTION|*", if the table is (Grouped MAP).
(= (unfold:table-get $table $key)
   (case $table (((Grouped $map) (case (gslt:str-map-get $map $key) (((LCons $clauses LNil) $clauses) ($_ LNil)))) ($map2 (gslt:str-map-get $map2 $key)))))
(= (unfold:clauses-for $table $function $operands)
   (case (case $operands (((LCons $first $_) (unfold:front $first)) ($_1 none)))
     ((none (unfold:table-get $table $function))
      ($fronts
       (case (unfold:table-get $table (gslt:format "{}|" $function))
         ((LNil (unfold:table-get $table $function))
          ($_2 (unfold:clauses-with $table $function (LCons "*" $fronts)))))))))
(= (unfold:clauses-with $table $function LNil) LNil)
(= (unfold:clauses-with $table $function (LCons $front $fronts))
   (gslt:append (unfold:table-get $table (gslt:format "{}|{}" $function $front)) (unfold:clauses-with $table $function $fronts)))
; The keys that can have clauses for a term, or none if only a run knows.
(= (unfold:front $term)
   (case $term
     (((form (LCons (token $c) $fields))
       (if (petta:formal? $c) none
           (case $fields
             (((LCons (token $x) $_) (if (petta:formal? $x) none (LCons $c LNil)))
              ((LCons (form (LCons (token $d) $_1)) $_2) (if (petta:formal? $d) none (LCons $c (LCons (gslt:format "{}/{}" $c $d) LNil))))
              ($_3 (LCons $c LNil))))))
      ($_4 none))))
; The one key of a clause.
(= (unfold:key-of (Clause $inputs $tree))
   (case $inputs
     (((LCons (form (LCons (token $c) $fields)) $_)
       (if (petta:formal? $c) "*"
           (case $fields (((LCons (form (LCons (token $d) $_1)) $_2) (if (petta:formal? $d) $c (gslt:format "{}/{}" $c $d))) ($_3 $c)))))
      ($_4 "*"))))
(= (unfold:added $function LNil) LNil)
(= (unfold:added $function (LCons ($name $clause) $rest))
   (let $others (unfold:added $function $rest) (if (== $name $function) (LCons $clause $others) $others)))

; The call that a name stands for, other if the function has names but none for
; these operands, or none.
(= (unfold:named LNil $function $operands $so-far) $so-far)
; What the host can test in a value that only a run knows.
(= (unfold:named (LCons (Tests $judgment $word) $rest) $function $operands $so-far)
   (case (if (== $function $judgment) $operands none)
     (((LCons (token $value) LNil) (yes-or-no (petta:form1 $word (token $value))))
      ($_ (unfold:named $rest $function $operands $so-far)))))
; Whether a value is a variable: a term with a constructor is none.
(= (unfold:named (LCons (Unknowns $judgment $word) $rest) $function $operands $so-far)
   (case (if (== $function $judgment) $operands none)
     (((LCons (token $value) LNil) (yes-or-no (petta:form1 $word (token $value))))
      ((LCons (form $_) LNil) nothing)
      ($_1 (unfold:named $rest $function $operands $so-far)))))
(= (unfold:named (LCons (Outside $asked) $rest) $function $operands $so-far)
   (if (== $function $asked) (if (== $so-far none) other $so-far) (unfold:named $rest $function $operands $so-far)))
(= (unfold:named (LCons (TruthOnly $word) $rest) $function $operands $so-far) (unfold:named $rest $function $operands $so-far))
(= (unfold:named (LCons (Heads $applies) $rest) $function $operands $so-far) (unfold:named $rest $function $operands $so-far))
; A listing stays a question, and once answers it, see unfold:one-of.
(= (unfold:named (LCons (Lists $listed) $rest) $function $operands $so-far)
   (unfold:named $rest $function $operands (if (== $function $listed) other $so-far)))
; What the run answers, the program asks it.
(= (unfold:named (LCons (Asked $asked $word) $rest) $function $operands $so-far)
   (if (== $function $asked) (some (form (LCons (token $word) $operands))) (unfold:named $rest $function $operands $so-far)))
; The members of a list that only a run knows.
(= (unfold:named (LCons (Members $member) $rest) $function $operands $so-far)
   (case (if (== $function $member) $operands none)
     (((LCons (token $list) LNil) (some (petta:form1 "superpose" (petta:form1 (repr "Expr") (token $list)))))
      ($_ (unfold:named $rest $function $operands $so-far)))))
; A term that the host evaluates in the same way, by its WORD and with a program
; for each of its parts: (word WORD KINDS UNEVALUATED PARTS).
(= (unfold:named (LCons (Evaluates $value $unevaluated $constructor $word $kinds) $rest) $function $operands $so-far)
   (case (if (== $function $value) $operands none)
     (((LCons (form (LCons (token $here) $fields)) LNil)
       (if (== $here $constructor)
           (case $word
             (("hyperpose" (let (LCons $list LNil) $fields (word $word $kinds $unevaluated (program:items $list))))
              ; A call with too many operands is the call of this function.
              ("excess" (let* (((LCons $f (LCons $list2 LNil)) $fields) ((some $name) (host:name-of $f))) (word $name $kinds $unevaluated (program:items $list2))))
              ($_1 (word $word $kinds $unevaluated $fields))))
           (unfold:named $rest $function $operands $so-far)))
      ($_ (unfold:named $rest $function $operands $so-far)))))
; A word whose equations change while the program runs, see files.metta.
(= (unfold:named (LCons (Changing $apply $words) $rest) $function $operands $so-far)
   (case (if (== $function $apply) $operands none)
     (((LCons $f (LCons $list LNil))
       (case (host:name-of $f)
         (((some $word)
           (if (gslt:member $word $words) (if (unfold:listed? $list) (some (form (LCons (token $word) (program:items $list)))) other)
               (unfold:named $rest $function $operands $so-far)))
          ($_ (unfold:named $rest $function $operands $so-far)))))
      ($_1 (unfold:named $rest $function $operands $so-far)))))
; What a value of the run is applied to, the host applies it to. (@called F A) is
; written as (F A), and there F is no variable if the program has a term for it: an
; error comes out of such a call. In (@quiet F A) it stays a variable.
(= (unfold:named (LCons (Applied $apply) $rest) $function $operands $so-far)
   (case (if (== $function $apply) $operands none)
     (((LCons (token $f) (LCons $list LNil))
       (if (and (petta:formal? $f) (unfold:listed? $list)) (some (form (LCons (token "@called") $operands)))
           (unfold:named $rest $function $operands $so-far)))
      ($_ (unfold:named $rest $function $operands $so-far)))))
(= (unfold:named (LCons (Quietly $quietly $apply) $rest) $function $operands $so-far)
   (case (if (== $function $quietly) $operands none)
     ((none (unfold:named $rest $function $operands $so-far))
      ((LCons $f (LCons $list LNil))
       (if (unfold:listed? $list)
           (case $f
             (((token $name) (if (petta:formal? $name) (some (form (LCons (token $name) (program:items $list)))) (quiet (form (LCons (token $apply) $operands)) (form (LCons (token "@quiet") $operands)))))
              ($_ (quiet (form (LCons (token $apply) $operands)) (form (LCons (token "@quiet") $operands))))))
           other)))))
(= (unfold:listed? $list)
   (case $list
     (((form (LCons (token "\"Cons\"") (LCons $_ (LCons $rest LNil)))) (unfold:listed? $rest))
      ((form (LCons (token "\"Nil\"") LNil)) True)
      ($_1 False))))
; A word of the language that the host lacks stays a word: its call is a question of
; its own, see asked.metta. With constants alone it is worked out here.
(= (unfold:named (LCons (Worded $call) $rest) $function $operands $so-far)
   (unfold:named $rest $function $operands
     (case (if (if (== $function $call) (not (== (gslt:collect-fields petta:formals $operands) LNil)) False) $operands none)
       (((LCons (form (LCons (token "\"Lit\"") (LCons (form (LCons (token $constructor) LNil)) LNil))) $_) (if (== $so-far none) other $so-far)) ($_1 $so-far)))))
; All names for calls of functions in one, so that other questions pass them by.
(= (unfold:named (LCons (Calls $call $calls) $rest) $function $operands $so-far)
   (if (== $function $call) (case (unfold:named $calls $function $operands $so-far) (((some $here) (some $here)) ($now (unfold:named $rest $function $operands $now))))
       (unfold:named $rest $function $operands $so-far)))
(= (unfold:named (LCons (Named $name $formals $f $pattern) $rest) $function $operands $so-far)
   (if (== $f $function)
       (case (unfold:match-all $pattern $operands LNil)
         (((Yes $values) (some (form (LCons (token $name) (code:put-all $values $formals)))))
          ($_ (unfold:named $rest $function $operands (if (unfold:other-function? $pattern $operands) $so-far other)))))
       (unfold:named $rest $function $operands $so-far)))
; Whether these operands are for another function than the one with this name:
; the first says which.
(= (unfold:other-function? $pattern $operands)
   (case ($pattern $operands)
     ((((LCons $here $_) (LCons $there $_1)) (== (unfold:same $here $there) False))
      ($_2 False))))

; Data that is read as a program is a term, (@program DATA). Its value is what
; eval gives, if the language is WHOLE the one of the host.
(= (unfold:named (LCons (Reads $program $value $whole) $rest) $function $operands $so-far)
   (if (== $function $program) (read (form (LCons (token "@program") $operands)))
       (case (if (== $function $value) $operands none)
         (((LCons (form (LCons (token "@program") $data)) LNil) (if $whole (some (form (LCons (token "@eval") $data))) other))
          ($_ (unfold:named $rest $function $operands $so-far))))))
(= (unfold:named (LCons (Stops $wrong $same) $rest) $function $operands $so-far)
   (case (if (== $function $wrong) $operands none)
     (((LCons (form (LCons (token "\"Lit\"") (LCons (form (LCons (token $constructor) $_)) LNil))) $_1)
       (if (gslt:member (Constant $constructor) $same) nothing (unfold:named $rest $function $operands $so-far)))
      ($_2 (unfold:named $rest $function $operands $so-far)))))
(= (unfold:parts $world $above $at $n $value $unevaluated $kinds LNil) LNil)
(= (unfold:parts $world $above $at $n $value $unevaluated $kinds (LCons $part $parts))
   (let* ((($kind $more) (case $kinds (((LCons $k $ks) ($k $ks)) ($_ (Evaluated LNil))))) ($place (code:into $at $n)))
     (LCons
       (if (== $kind Written)
           (case (unfold:call $world $above $place (petta:form1 $unevaluated $part)) (((Leaf $data) (Leaf (petta:form1 "@written" $data))) ($other $other)))
           (unfold:call $world $above $place (petta:form1 $value $part)))
       (unfold:parts $world $above $at (+ $n 1) $value $unevaluated $more $parts))))

; The equations that apply. If only one can, it is taken with what it leaves to
; compare. If the run decides between several, the question stays.
(= (unfold:taken $clauses $operands)
   (let $found (unfold:fitting $clauses $operands)
     (case $found
       (((LCons $only LNil) (Taken $found))
        ($_ (if (unfold:all-decided $found) (Taken $found) Open))))))
(= (unfold:fitting LNil $operands) LNil)
(= (unfold:fitting (LCons (Clause $inputs $tree) $rest) $operands)
   (let $more (unfold:fitting $rest $operands)
     (case (unfold:fit-all $inputs $operands LNil LNil)
       (((Fits $values $steps) (LCons (From $values $steps $tree) $more)) ($_ $more)))))
(= (unfold:all-decided LNil) True)
(= (unfold:all-decided (LCons (From $values $steps $tree) $rest)) (if (== $steps LNil) (unfold:all-decided $rest) False))
(= (unfold:found $world $above $at $n LNil) LNil)
(= (unfold:found $world $above $at $n (LCons (From $values $steps $tree) $rest))
   (LCons (unfold:tree $world $above (code:into $at $n) $values (code:after $steps $tree)) (unfold:found $world $above $at (+ $n 1) $rest)))

; ---- an end ----
; An endless chain of terms has one that contains an earlier one, if constructors
; may be left out between its parts (Kruskal). A smaller term never does.

(= (unfold:growing LNil $function $operands $size) False)
(= (unfold:growing (LCons (Asked $f $before $before-size) $above) $function $operands $size)
   (if (if (== $f $function) (if (< $size $before-size) False (unfold:inside-each $before $operands)) False) True
       (unfold:growing $above $function $operands $size)))
(= (unfold:sizes LNil) 0)
(= (unfold:sizes (LCons $term $terms))
   (+ (case $term (((form $fields) (+ 1 (unfold:sizes $fields))) ($_ 1))) (unfold:sizes $terms)))
(= (unfold:inside $a $b)
   (if (unfold:alike $a $b) True (case $b (((form $fields) (unfold:inside-any $a $fields)) ($_ False)))))
(= (unfold:inside-any $a LNil) False)
(= (unfold:inside-any $a (LCons $b $bs)) (if (unfold:inside $a $b) True (unfold:inside-any $a $bs)))
(= (unfold:alike $a $b)
   (case ($a $b)
     ((((token $x) (token $y)) (if (== $x $y) True (and (petta:formal? $x) (petta:formal? $y))))
      ; A head can be computed, so it is looked into as well.
      (((form (LCons $x $more)) (form (LCons $y $rest))) (if (unfold:inside $x $y) (unfold:fields-inside $more $rest) False))
      (((form LNil) (form $_1)) True)
      ($_ False))))
; Fields may be left out between the others. One pass from the left finds a way if
; there is one.
(= (unfold:fields-inside LNil $ys) True)
(= (unfold:fields-inside (LCons $x $more) LNil) False)
(= (unfold:fields-inside (LCons $x $more) (LCons $y $rest))
   (if (unfold:inside $x $y) (unfold:fields-inside $more $rest) (unfold:fields-inside (LCons $x $more) $rest)))
(= (unfold:inside-each $xs $ys)
   (case ($xs $ys)
     (((LNil LNil) True)
      (((LCons $x $more) (LCons $y $rest)) (if (unfold:inside $x $y) (unfold:inside-each $more $rest) False))
      ($_ False))))
