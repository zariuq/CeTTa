; Inferences that ask the same question first share its answer.
;
;    value(c, True),  value(a, v)  |-  value(If c a b, v)
;    value(c, False), value(b, v)  |-  value(If c a b, v)
;
; become one equation that evaluates c once and then chooses. Inferences of one
; judgment with the same inputs, up to the names of their formals, are joined as
; long as their next question is the same. A bag of answers stays what it was,
; since each answer of the question goes to every inference that takes it.
;
; J and "not J" as the first premises of two inferences are one question as well:
; what goes on if there is no answer stands in the arm Empty of a case.
;
; KNOWN are the formals that have a value before a tree. In a pattern such a
; formal is a comparison, so it is like no other formal.
;
; A tree is (Leaf ANSWER), (Do STEP TREE), (Choose VALUE ARMS) or (Each TREES).
; The first arm (Arm PATTERN TREE) of Choose that matches is the only one that
; does. (Meet VALUE ARMS) tries every arm, and Each every tree. (Test CONDITION
; TREE TREE) goes on in one of two ways.

(= (petta:tree LNil $answer) (Leaf $answer))
(= (petta:tree (LCons $step $steps) $answer) (Do $step (petta:tree $steps $answer)))

; ---- the same up to names ----
; (Names PAIRS) with pairs (HERE THERE), or none.

(= (petta:match-term $here $there $pairs)
   (case ($here $there)
     ((((token $a) (token $b))
       (if (and (petta:formal? $a) (petta:formal? $b)) (petta:match-name $a $b $pairs)
           (if (== $a $b) (Names $pairs) none)))
      (((form $xs) (form $ys)) (petta:match-terms $xs $ys $pairs))
      ($_ none))))
(= (petta:match-terms $xs $ys $pairs)
   (case ($xs $ys)
     (((LNil LNil) (Names $pairs))
      (((LCons $x $more) (LCons $y $rest))
       (case (petta:match-term $x $y $pairs)
         (((Names $now) (petta:match-terms $more $rest $now)) ($_ none))))
      ($_2 none))))
(= (petta:match-name $a $b $pairs)
   (case ((gslt:lookup-type $pairs $a) (petta:lookup-back $pairs $b))
     (((none none) (Names (LCons ($a $b) $pairs)))
      (((some $x) (some $y)) (if (and (== $x $b) (== $y $a)) (Names $pairs) none))
      ($_ none))))
(= (petta:lookup-back LNil $name) none)
(= (petta:lookup-back (LCons ($x $y) $rest) $name) (if (== $y $name) (some $x) (petta:lookup-back $rest $name)))

; A formal takes its name from PAIRS. One without a pair that would meet a
; name in TAKEN gets another.
(= (petta:rename $pairs $taken $term)
   (case $term
     (((token $text)
       (if (petta:formal? $text)
           (case (gslt:lookup-type $pairs $text)
             (((some $name) (token $name))
              (none (token (petta:unused $text $taken 1)))))
           (token $text)))
      ((form $fields) (form (petta:rename-all $pairs $taken $fields))))))
(= (petta:rename-all $pairs $taken LNil) LNil)
(= (petta:rename-all $pairs $taken (LCons $x $xs))
   (LCons (petta:rename $pairs $taken $x) (petta:rename-all $pairs $taken $xs)))
(= (petta:rename-tree $p $t $tree)
   (case $tree
     (((Leaf $answer) (Leaf (petta:rename $p $t $answer)))
      ((Do ($kind $pattern $value) $rest) (Do ($kind (petta:rename $p $t $pattern) (petta:rename $p $t $value)) (petta:rename-tree $p $t $rest)))
      ((Do ($kind2 $condition) $rest2) (Do ($kind2 (petta:rename $p $t $condition)) (petta:rename-tree $p $t $rest2)))
      ($other $other))))

; ---- joining ----

; Whether no value matches both patterns.
(= (petta:exclude $a $b)
   (case ($a $b)
     ((((token $x) (token $y)) (not (or (or (petta:formal? $x) (petta:formal? $y)) (== $x $y))))
      (((form $xs) (form $ys)) (petta:exclude-fields $xs $ys))
      (((token $x2) $_) (not (petta:formal? $x2)))
      (($_2 (token $y2)) (not (petta:formal? $y2))))))
(= (petta:exclude-fields $xs $ys)
   (case ($xs $ys)
     (((LNil LNil) False)
      (((LCons $x $more) (LCons $y $rest)) (if (petta:exclude $x $y) True (petta:exclude-fields $more $rest)))
      ($_ True))))
(= (petta:excluded-by-all $pattern LNil) True)
(= (petta:excluded-by-all $pattern (LCons (Arm $other $_) $rest))
   (and (petta:exclude $pattern $other) (petta:excluded-by-all $pattern $rest)))
(= (petta:arms-exclude LNil) True)
(= (petta:arms-exclude (LCons (Arm $pattern $_) $rest))
   (and (petta:excluded-by-all $pattern $rest) (petta:arms-exclude $rest)))

; One arm can take every value that is none of the others: its pattern is a
; formal, and its first tests say that the formal is not one of their terms.
; It goes last and needs those tests no more. (Arms ...) or none.
(= (petta:arranged $known $arms)
   (if (petta:arms-exclude $arms) (Arms $arms)
       (case (petta:else-arm $known $arms LNil)
         (((Else $formal $tree $others)
           (if (and (petta:arms-exclude $others) (petta:closed-arms $others))
               (case (petta:untested $formal (petta:arm-patterns $others) $tree)
                 (((Untested LNil $rest) (Arms (gslt:append $others (LCons (Arm (token $formal) $rest) LNil))))
                  ($_ none)))
               none))
          ($_2 none)))))
(= (petta:else-arm $known LNil $before) none)
(= (petta:else-arm $known (LCons (Arm $pattern $tree) $rest) $before)
   (case $pattern
     (((token $text)
       (if (and (petta:formal? $text) (not (gslt:member $text $known))) (Else $text $tree (gslt:append (gslt:reverse $before) $rest))
           (petta:else-arm $known $rest (LCons (Arm $pattern $tree) $before))))
      ($_ (petta:else-arm $known $rest (LCons (Arm $pattern $tree) $before))))))
(= (petta:arm-patterns LNil) LNil)
(= (petta:arm-patterns (LCons (Arm $pattern $_) $rest)) (LCons $pattern (petta:arm-patterns $rest)))
(= (petta:closed-arms $arms) (== (gslt:collect-fields petta:formals (petta:arm-patterns $arms)) LNil))
; The terms of TERMS that no test at the front of TREE excludes, and TREE
; without those tests.
(= (petta:untested $formal $terms $tree)
   (case $tree
     (((Do (MustNot (form (LCons (token "binding:same") (LCons $left (LCons $right LNil))))) $rest)
       (let $other (if (== $left (token $formal)) $right (if (== $right (token $formal)) $left none))
         (if (gslt:member $other $terms) (petta:untested $formal (gslt:remove-name $other $terms) $rest)
             (Untested $terms $tree))))
      ($_ (Untested $terms $tree)))))

; The trees whose first question is VALUE, as arms, and the others.
(= (petta:asking $value LNil) (Parted LNil LNil))
(= (petta:asking $value (LCons $tree $trees))
   (let (Parted $arms $others) (petta:asking $value $trees)
     (case $tree
       (((Do ($kind $pattern $asked) $rest)
         (if (== (Key $asked) (Key $value)) (Parted (LCons (Arm $pattern $rest) $arms) $others)
             (Parted $arms (LCons $tree $others))))
        ($_ (Parted $arms (LCons $tree $others)))))))

; What TREE goes on with if CALL has no answer: (Denied CALL REST), or none if it
; asks for less than that.
(= (petta:denied $known $tree)
   (case $tree
     (((Do (Must (form (LCons (token "==") (LCons (form (LCons (token "collapse") (LCons $asked LNil))) (LCons (form LNil) LNil))))) $rest)
       (case $asked
         (((form (LCons (token "let") (LCons $pattern (LCons $call (LCons $_ LNil)))))
           (if (petta:any-answer? $known $pattern) (Denied $call $rest) none))
          ($call2 (Denied $call2 $rest)))))
      ($_1 none))))
; Every answer matches a pattern of new formals only, and True if a judgment has
; no outputs.
(= (petta:any-answer? $known $pattern)
   (case $pattern
     (((token "True") True)
      ((token $text) (if (petta:formal? $text) (not (gslt:member $text $known)) False))
      ((form (LCons (token $judgment) $formals))
       (let $names (gslt:collect-fields petta:formals $formals)
         (and (== (gslt:length $names) (gslt:length $formals)) (and (== (gslt:dedup $names) $names) (== (petta:known-among $known $names) LNil)))))
      ($_ False))))
(= (petta:known-among $known $names) (gslt:filter-out $names (gslt:filter-out $names $known)))
; The rests of the trees that go on if VALUE has no answer, and the others.
(= (petta:without-answer $known $value LNil) (Parted LNil LNil))
(= (petta:without-answer $known $value (LCons $tree $trees))
   (let (Parted $rests $others) (petta:without-answer $known $value $trees)
     (case (petta:denied $known $tree)
       (((Denied $call $rest) (if (== (Key $call) (Key $value)) (Parted (LCons $rest $rests) $others) (Parted $rests (LCons $tree $others))))
        ($_ (Parted $rests (LCons $tree $others)))))))
(= (petta:asks-first? $value LNil) False)
(= (petta:asks-first? $value (LCons $tree $trees))
   (if (case $tree (((Do ($kind $pattern $asked) $rest) (== (Key $asked) (Key $value))) ($_ False))) True (petta:asks-first? $value $trees)))
; ARMS for the answers of VALUE, and TREES if there is none.
(= (petta:chosen-or-none $known $value $arms $trees)
   (let $none (Arm (token "Empty") (petta:together $trees))
     (case (petta:arranged $known $arms)
       (((Arms $ordered) (Choose $value (LCons $none $ordered)))
        ($_ (let $seen (petta:unused "$_answer" (gslt:append $known (gslt:collect-fields petta:arm-formals $arms)) 1)
              (Choose $value (LCons $none (LCons (Arm (token $seen) (Each (petta:each-met (token $seen) $arms))) LNil)))))))))
(= (petta:each-met $seen LNil) LNil)
(= (petta:each-met $seen (LCons (Arm $pattern $tree) $rest)) (LCons (Do (Let $pattern $seen) $tree) (petta:each-met $seen $rest)))

(= (petta:joined $known LNil) LNil)
(= (petta:joined $known (LCons $tree $trees))
   (case $tree
     (((Do ($kind $pattern $value) $rest)
       (let* (((Parted $arms $some) (petta:asking $value $trees)) ((Parted $rests $others) (petta:without-answer $known $value $some)))
         (LCons (if (== $rests LNil)
                    (if (== $arms LNil) $tree (petta:chosen $known $value (petta:same-arms $known (LCons (Arm $pattern $rest) $arms))))
                    (petta:chosen-or-none $known $value (petta:same-arms $known (LCons (Arm $pattern $rest) $arms)) (petta:joined $known $rests)))
                (petta:joined $known $others))))
      ((Do ($yes-or-no $condition) $rest2)
       ; "not J" waits for an inference that asks J.
       (if (case (petta:denied $known $tree) (((Denied $call $_1) (petta:asks-first? $call $trees)) ($_2 False)))
           (petta:joined $known (gslt:append $trees (LCons $tree LNil)))
       (let (Tested $holds $fails $others2) (petta:testing $condition (LCons $tree $trees))
         (LCons (if (or (== $holds LNil) (== $fails LNil)) $tree
                    (Test $condition (petta:together (petta:joined $known $holds)) (petta:together (petta:joined $known $fails))))
                (petta:joined $known (if (or (== $holds LNil) (== $fails LNil)) $trees $others2))))))
      ($other (LCons $other (petta:joined $known $trees))))))

; The trees that go on where CONDITION holds, those that go on where it fails,
; and the ones that do not ask for it.
(= (petta:testing $condition LNil) (Tested LNil LNil LNil))
(= (petta:testing $condition (LCons $tree $trees))
   (let (Tested $holds $fails $others) (petta:testing $condition $trees)
     (case $tree
       (((Do (Must $asked) $rest)
         (if (== (Key $asked) (Key $condition)) (Tested (LCons $rest $holds) $fails $others) (Tested $holds $fails (LCons $tree $others))))
        ((Do (MustNot $asked2) $rest2)
         (if (== (Key $asked2) (Key $condition)) (Tested $holds (LCons $rest2 $fails) $others) (Tested $holds $fails (LCons $tree $others))))
        ($_ (Tested $holds $fails (LCons $tree $others)))))))

; Arms with one pattern, up to the names it gives, are one arm, whose next
; questions are joined in turn.
(= (petta:same-arms $known LNil) LNil)
(= (petta:same-arms $known (LCons (Arm $pattern $tree) $arms))
   (let* (($now (gslt:append (petta:formals $pattern) $known)) ((Alike $trees $others) (petta:arms-like $known $pattern $now $arms)))
     (LCons (Arm $pattern (if (== $trees LNil) $tree (petta:together (petta:joined $now (LCons $tree $trees)))))
       (petta:same-arms $known $others))))
(= (petta:themselves LNil) LNil)
(= (petta:themselves (LCons $name $names)) (LCons ($name $name) (petta:themselves $names)))
(= (petta:arms-like $known $pattern $taken LNil) (Alike LNil LNil))
(= (petta:arms-like $known $pattern $taken (LCons (Arm $other $tree) $arms))
   (let (Alike $trees $others) (petta:arms-like $known $pattern $taken $arms)
     (case (petta:match-term $other $pattern (petta:themselves $known))
       (((Names $pairs) (Alike (LCons (petta:rename-tree $pairs $taken $tree) $trees) $others))
        ($_ (Alike $trees (LCons (Arm $other $tree) $others)))))))
(= (petta:together $trees) (case $trees (((LCons $only LNil) $only) ($several (Each $several)))))
(= (petta:chosen $known $value $arms)
   (case $arms
     (((LCons (Arm $pattern $tree) LNil) (Do (Let $pattern $value) $tree))
      ($several (case (petta:arranged $known $several)
                  (((Arms $ordered) (Choose $value $ordered)) ($_ (Meet $value $several))))))))

; Equations with the inputs of the first one, their trees in its names.
(= (petta:alike $judgment $inputs $taken LNil) (Alike LNil LNil))
(= (petta:alike $judgment $inputs $taken (LCons (Equation $j $in $steps $answer $name) $rest))
   (let (Alike $trees $others) (petta:alike $judgment $inputs $taken $rest)
     (case (if (== $j $judgment) (petta:match-terms $in $inputs LNil) none)
       (((Names $pairs)
         (Alike (LCons (petta:rename-tree $pairs $taken (petta:tree $steps $answer)) $trees) $others))
        ($_ (Alike $trees (LCons (Equation $j $in $steps $answer $name) $others)))))))

; (Joined JUDGMENT INPUTS TREE), one for each equation of the program. Only
; inferences of one judgment can join, so each judgment is looked at alone.
(= (petta:shared $judgments $equations)
   (let $by-judgment (gslt:str-map-build (petta:keyed $equations)) (petta:share-each $by-judgment $judgments)))
(= (petta:keyed LNil) LNil)
(= (petta:keyed (LCons (Equation $judgment $inputs $steps $answer $name) $rest))
   (LCons ($judgment (Equation $judgment $inputs $steps $answer $name)) (petta:keyed $rest)))
(= (petta:share-each $by-judgment LNil) LNil)
(= (petta:share-each $by-judgment (LCons $judgment $rest))
   (let $here (gslt:str-map-get $by-judgment $judgment)
     (gslt:append (petta:share $here) (petta:share-each $by-judgment $rest))))
(= (petta:share LNil) LNil)
(= (petta:share (LCons (Equation $judgment $inputs $steps $answer $name) $rest))
   (let* (($known (gslt:collect-fields petta:formals $inputs)) ((Alike $trees $others) (petta:alike $judgment $inputs $known $rest))
          ($joined (petta:joined $known (LCons (petta:tree $steps $answer) $trees))))
     (gslt:append (petta:as-equations $judgment $inputs $joined) (petta:share $others))))
(= (petta:as-equations $judgment $inputs LNil) LNil)
(= (petta:as-equations $judgment $inputs (LCons $tree $trees))
   (LCons (Joined $judgment $inputs $tree) (petta:as-equations $judgment $inputs $trees)))
