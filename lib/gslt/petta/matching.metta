; Matches put together.
;
; A definition takes a value apart piece by piece, and says for the arms of
; case that one is taken and that it is not. Unfolded that is
;
;    (let ("Data" $h $vs) $u (let ("plus") $h (let ("Cons" $a $vs1) $vs ...)))
;    A if the pattern matches, and B if there is no answer to the same match
;
; One pattern says the first, and case the second. The laws used here are:
; what a pattern gives to a variable that is only matched once more can be
; matched there at once; and case takes the first arm that matches.
;
; KNOWN are the formals with a value. A pattern compares them.
;
; The laws compare variables by their names. A variable has one from the
; definition, and one from the program after a scope was opened with it.

(= (match:simplified $known $tree)
   (let* (($placed (host:placed (gslt:dedup (gslt:collect-fields petta:formals (host:terms-of $tree)))))
          ($names (host:renaming $placed (match:one-name-each (host:places $placed) (host:owns $placed LNil)))))
     (match:joined $known (match:tested LNil (if (== $names LNil) $tree (code:map code:put $names $tree))))))
; What kind of value a variable has does not change. TESTS are (Is CONDITION YES)
; for those that came out that way before.
(= (match:tested $tests $tree)
   (case $tree
     (((Test (Call (form (LCons (token "@number?") $value))) $yes $no)
       (let $condition (Call (form (LCons (token "@number?") $value)))
         (if (gslt:member (Is $condition True) $tests) (match:tested $tests $yes)
             (if (gslt:member (Is $condition False) $tests) (match:tested $tests $no)
                 (Test $condition (match:tested (LCons (Is $condition True) $tests) $yes) (match:tested (LCons (Is $condition False) $tests) $no))))))
      ((Test $condition2 $yes2 $no2) (Test (match:tested $tests $condition2) (match:tested $tests $yes2) (match:tested $tests $no2)))
      ((Do ($kind $pattern $asked) $rest)
       (let (Parts $steps $core) (code:parts (match:tested $tests $asked)) (code:after $steps (Do ($kind $pattern $core) (match:tested $tests $rest)))))
      ((Choose $value2 $arms) (Choose (match:tested $tests $value2) (match:tested-arms $tests $arms)))
      ((Each $trees) (Each (match:tested-each $tests $trees)))
      ((Native $word $operands) (Native $word (match:tested-each $tests $operands)))
      ((Once $one) (Once (match:tested $tests $one)))
      ((Collapse $all) (Collapse (match:tested $tests $all)))
      ($_ $tree))))
(= (match:tested-each $tests LNil) LNil)
(= (match:tested-each $tests (LCons $tree $trees)) (LCons (match:tested $tests $tree) (match:tested-each $tests $trees)))
(= (match:tested-arms $tests LNil) LNil)
(= (match:tested-arms $tests (LCons (Arm $pattern $tree) $arms)) (LCons (Arm $pattern (match:tested $tests $tree)) (match:tested-arms $tests $arms)))
(= (match:one-name-each LNil $owns) LNil)
(= (match:one-name-each (LCons $place $places) $owns)
   (let (some $name) (gslt:lookup-type $owns $place) (LCons ($place (gslt:format "{} {}" $name $place)) (match:one-name-each $places $owns))))

(= (match:joined $known $tree)
   (case $tree
     (((Do ($kind $pattern $value) $rest)
       (let* (($now (gslt:append (petta:formals $pattern) $known)))
         (match:step $known (match:turned $known ($kind $pattern (match:joined $known $value))) (match:joined $now $rest))))
      ((Choose $value2 $arms)
       (let $value3 (match:joined $known $value2) (Choose $value3 (match:one-question $known $value3 (match:one-case $known (match:joined-arms $known $arms))))))
      ((Test $condition $yes $no) (Test (match:joined $known $condition) (match:joined $known $yes) (match:joined $known $no)))
      ((Each $trees) (match:alternatives $known (match:joined-each $known $trees)))
      ((Native $word $operands) (Native $word (match:joined-each $known $operands)))
      ((Once $one) (Once (match:joined $known $one)))
      ((Collapse $all) (Collapse (match:joined $known $all)))
      ($_ $tree))))
(= (match:joined-arms $known LNil) LNil)
(= (match:joined-arms $known (LCons (Arm $pattern $tree) $arms))
   (LCons (Arm $pattern (match:joined (gslt:append (petta:formals $pattern) $known) $tree)) (match:joined-arms $known $arms)))
(= (match:joined-each $known LNil) LNil)
(= (match:joined-each $known (LCons $tree $trees)) (LCons (match:joined $known $tree) (match:joined-each $known $trees)))

; A comparison of a value with a term matches the value. The definition has the
; value first and then the variable that it is compared with, PeTTa the other way
; round.
(= (match:turned $known $step)
   (case $step
     (((Let (token $x) (Leaf (form $fields))) (if (petta:formal? $x) (Let (form $fields) (Leaf (token $x))) $step))
      ((Let (token $x) (Leaf (token $y))) (if (and (gslt:member $x $known) (gslt:member $y $known)) (Let (token $y) (Leaf (token $x))) $step))
      ($_ $step))))

; If the last arm takes every value and asks at once what it is, its arms are arms
; of the same case.
(= (match:one-case $known $arms)
   (case $arms
     (((LCons (Arm (token $u) $tree) LNil)
       (if (match:new? $known $u)
           (case $tree
             (((Choose (Leaf (token $x)) $inner)
               (let $renamed (match:named-last $known $u $inner)
                 (if (if (== $x $u) (== (host:uses-in-arms $u (match:all-but-last $known $renamed)) 0) False) $renamed $arms)))
              ((Do (Let $pattern (Leaf (token $y))) $rest)
               (if (if (== $y $u) (== (+ (host:uses-in $u $pattern) (host:uses $u $rest)) 0) False) (LCons (Arm $pattern $rest) LNil) $arms))
              ($_ $arms)))
           $arms))
      ((LCons $arm $more) (LCons $arm (match:one-case $known $more)))
      ($_1 $arms))))

; Also if the last arm asks the same variable again.
(= (match:one-question $known $value $arms)
   (case $arms
     (((LCons (Arm (token $u) (Choose $again $inner)) LNil)
       (if (if (match:new? $known $u) (if (== $again $value) (or (== $u "$_") (== (host:uses-in-arms $u $inner) 0)) False) False)
           (case $value (((Leaf (token $x)) $inner) ($_ $arms))) $arms))
      ((LCons $arm $more) (LCons $arm (match:one-question $known $value $more)))
      ($_1 $arms))))

; ---- one pattern ----
; The matches at the front of REST that take apart what PATTERN gives go into it.
(= (match:step $known ($kind $pattern $value) $rest)
   (let* (((Parts $steps $core) (code:parts $rest)) ((Put $now $left) (match:put $known $pattern LNil $steps $core)))
     (match:asked $known (if (== $now $pattern) $kind Let) $now $value (code:after $left $core))))
(= (match:put $known $pattern $before $steps $core)
   (case $steps
     (((LCons (Let $inner (Leaf (token $x))) $more)
       (if (match:only-here $known $pattern $x $inner $before $more $core)
           (match:put $known (code:put (LCons ($x $inner) LNil) $pattern) LNil (gslt:append (gslt:reverse $before) $more) $core)
           ; Two variables are compared in either direction, and the rest of
           ; an expression with a value: (@list $x) is the list that $x holds.
           (case (match:formal-in $inner)
             (((some $y)
               (if (match:only-here $known $pattern $y (token $x) $before $more $core)
                   (match:put $known (code:put (LCons ($y (token $x)) LNil) $pattern) LNil (gslt:append (gslt:reverse $before) $more) $core)
                   (match:put $known $pattern (LCons (Let $inner (Leaf (token $x))) $before) $more $core)))
              ((rest $ts)
               (if (match:only-here $known $pattern $ts (token $x) $before $more $core)
                   (match:put $known (code:put (LCons ($ts (petta:form1 "@list" (token $x))) LNil) $pattern) LNil (gslt:append (gslt:reverse $before) $more) $core)
                   (match:put $known $pattern (LCons (Let $inner (Leaf (token $x))) $before) $more $core)))
              ($_1 (match:put $known $pattern (LCons (Let $inner (Leaf (token $x))) $before) $more $core))))))
      ($_ (Put $pattern (gslt:append (gslt:reverse $before) $steps))))))
(= (match:formal-in $term)
   (case $term
     (((token $text) (if (petta:formal? $text) (some $text) none))
      ((form (LCons (token "\"Expr\"") (LCons (token $list) LNil))) (if (petta:formal? $list) (rest $list) none))
      ($_ none))))
; Whether PATTERN gives X its value, and nothing else uses it.
(= (match:only-here $known $pattern $x $inner $before $more $core)
   (if (gslt:member $x $known) False
       (if (gslt:member $x (petta:formals $pattern))
           (== (+ (host:uses-in $x $inner) (host:uses $x (code:after $before (code:after $more $core)))) 0) False)))
; A value that is only asked by case goes there. The last arm can use it.
(= (match:asked $known $kind $pattern $value $rest)
   (case (Asked $kind $pattern $rest)
     (((Asked Bind (token $u) (Choose (Leaf (token $u)) $arms))
       (let $renamed (match:named-last $known $u $arms)
         (if (== (host:uses-in-arms $u (match:all-but-last $known $renamed)) 0) (Choose $value $renamed) (Do (Bind $pattern $value) $rest))))
      ($_ (Do ($kind $pattern $value) $rest)))))
(= (match:named-last $known $u $arms)
   (case $arms
     (((LCons (Arm (token $any) $tree) LNil)
       (if (and (match:new? $known $any) (== (host:uses $any $tree) 0)) (LCons (Arm (token $u) $tree) LNil) $arms))
      ((LCons $arm $more) (LCons $arm (match:named-last $known $u $more)))
      ($_ $arms))))
(= (match:new? $known $name) (if (petta:formal? $name) (not (gslt:member $name $known)) False))
; The arms, but of a last one that takes everything only its pattern does not count.
(= (match:all-but-last $known $arms)
   (case $arms
     (((LCons (Arm (token $any) $tree) LNil) (if (match:new? $known $any) LNil $arms))
      ((LCons $arm $more) (LCons $arm (match:all-but-last $known $more)))
      ($_ $arms))))

; ---- case ----
(= (match:alternatives $known $trees)
   (case $trees
     (((LCons $first (LCons $second $more))
       (case (match:no-answer $second)
         (((NoAnswer $question $then)
           (case (match:instead $known $first $question $then)
             (((some $tree) (match:alternatives $known (LCons $tree $more)))
              ($_ (match:beside $first (match:alternatives $known (LCons $second $more)))))))
          ($_1 (match:beside $first (match:alternatives $known (LCons $second $more)))))))
      ((LCons $only LNil) $only)
      ($_2 (code:none)))))
(= (match:beside $first $others) (code:together (LCons $first (LCons $others LNil))))
; THEN if QUESTION has no answer: what not gives in a definition.
(= (match:no-answer $tree)
   (case $tree
     (((Do (Bind (token $v) (Collapse $question)) (Test (Call (form (LCons (token "==") (LCons (token $v) (LCons (form LNil) LNil))))) $then (Each LNil)))
       (NoAnswer $question $then))
      ($_ none))))
; FIRST for the answers of QUESTION, or THEN if it has none.
(= (match:instead $known $first $question $then)
   (case (Pair $first $question)
     (((Pair (Do (Let $pattern (Leaf (token $u))) $tree) (Do (Let $pattern2 (Leaf (token $u))) (Leaf $_)))
       (if (match:alike $known $pattern $pattern2) (some (match:choose $u (Arm $pattern $tree) $then)) none))
      ($_1
       (if (match:alike $known (code:form (match:question $first)) (code:form $question))
           (case $then (((Each LNil) (some $first)) ($_2 (some (match:with-empty $first $then))))) none)))))
(= (match:alike $known $a $b) (case (petta:match-term $a $b (petta:themselves $known)) (((Names $_) True) ($_1 False))))
(= (match:choose $u $arm $then)
   (Choose (Leaf (token $u))
     (LCons $arm
       (case $then
         (((Each LNil) LNil)
          ((Choose (Leaf (token $u)) $arms) $arms)
          ((Do (Let $pattern (Leaf (token $u))) $tree) (LCons (Arm $pattern $tree) LNil))
          ($_ (LCons (Arm (token (gslt:format "$_ {}else" (code:place $u))) $then) LNil)))))))
; What a tree asks first.
(= (match:question $tree)
   (case $tree (((Do ($kind $pattern $value) $rest) $value) ((Choose $value2 $arms) $value2) ($_ $tree))))
(= (match:with-empty $first $then)
   (case $first
     (((Choose $value $arms) (Choose $value (LCons (Arm (token "Empty") $then) $arms)))
      ((Do ($kind $pattern $value2) $rest) (Choose $value2 (LCons (Arm (token "Empty") $then) (LCons (Arm $pattern $rest) LNil))))
      ; The answers of FIRST are the ones of its question.
      ($_ (let $any (token "$any any")
            (Choose $first (LCons (Arm (token "Empty") $then) (LCons (Arm $any (Leaf $any)) LNil))))))))
