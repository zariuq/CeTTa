; Questions that stay, as functions of the program.
;
; Often only a run can tell which inferences of the definition answer a question, or
; they would go on for ever. Then the question becomes the call of a function, and
; the inferences are its equations. A call of append stays as it is written if the
; host has no such function, and there are
;
;    (= (append $arg1 $arg2) (listAppend $arg1 $arg2))
;    (= (listAppend () $arg2) $arg2)
;    (= (listAppend (cons $x $xs) $arg2) (cons $x (listAppend $xs $arg2)))
;
; A part of the question that the host can hold as a value is an operand of the
; call. What it cannot hold, as the operands of a call each under Quote, stays in
; the function, and so does the name of a function: there is one function for each
; such form. A form that contains one of those that led to it could go on growing and
; is refused. Forms that led to nothing but each other are finitely many, so this
; comes to an end.
;
; A question about the value of a term that only a run knows asks for the whole
; language. That is no function here, and the program is refused.

; ---- one question ----
; (Split PATTERN ACTUALS N) for the operands of a question: PATTERN with a new
; variable, $arg N, for each part that the host can hold, and ACTUALS these parts.
(= (asked:split $n $terms) (asked:split-in Alone $n $terms))
(= (asked:split-in $where $n LNil) (Split LNil LNil $n))
(= (asked:split-in $where $n (LCons $term $terms))
   (let* (((Split $one $actual $n2) (asked:split-one $where $n $term)) ((Split $more $actuals $n3) (asked:split-in $where $n2 $terms)))
     (Split (LCons $one $more) (gslt:append $actual $actuals) $n3)))
; The end of a list of operands belongs to that form.
(= (asked:split-one $where $n $term)
   (if (if (asked:held? $term) (if (== $where Alone) True (not (asked:constant? $term))) False) (Split (token (gslt:format "$arg{}" $n)) (LCons $term LNil) (+ $n 1))
       (case $term
         (((form (LCons $head $fields)) (let (Split $now $actuals $n2) (asked:split-in Inside $n $fields) (Split (form (LCons $head $now)) $actuals $n2)))
          ($_ (Split $term LNil $n))))))
(= (asked:constant? $term) (== $term (form (LCons (token "\"Nil\"") LNil))))
; Whether the host can hold it. A function that is known decides which inferences
; there are, so it stays.
(= (asked:held? $term)
   (case $term
     (((token $text) (petta:formal? $text))
      ((form (LCons (token "\"Lit\"") (LCons $literal LNil)))
       ; That it is a literal is known even if only a run knows which one.
       (case $literal (((token $_0) False) ((form (LCons (token $_) LNil)) False) ((form (LCons (token "\"Int\"") $_1)) True) ((form (LCons (token "\"Float\"") $_2)) True)
                       ((form (LCons (token "\"Str\"") $_3)) True) ((form (LCons (token "\"Symbol\"") $_4)) False) ($_5 True))))
      ((form (LCons (token $head) $fields))
       (if (gslt:member $head (LCons "\"Expr\"" (LCons "\"Cons\"" (LCons "\"Partial\"" (LCons "\"Nil\"" (LCons "\"True\"" (LCons "\"False\"" LNil))))))) (asked:all-values? $fields)
           (gslt:member $head (LCons "@lambda" (LCons "@list" LNil)))))
      ($_6 False))))
; Inside of a value a name is a value too.
(= (asked:all-values? LNil) True)
(= (asked:all-values? (LCons $term $terms)) (if (asked:value? $term) (asked:all-values? $terms) False))
(= (asked:value? $term) (case $term (((form (LCons (token "\"Lit\"") $_)) True) ($_1 (asked:held? $term)))))

; ---- all of them ----
; (Closed RESIDUALS QUESTIONS MADE): the trees with calls in the place of the
; questions, and the equations of the functions that they call. Otherwise what
; is wrong.
(= (asked:closed $env $world $words $residuals $questions) (asked:all-closed $env $world $words (asked:possible-in $world $residuals) (asked:possible-in $world $questions)))
(= (asked:possible-in $world LNil) LNil)
(= (asked:possible-in $world (LCons $residual $rest))
   (LCons (case $residual (((Residual $name $patterns $tree $origin) (Residual $name $patterns (asked:conditions $world (asked:possible $world $tree)) $origin)) ($_ $residual))) (asked:possible-in $world $rest)))
; A test of the host answers True or False. A question of the definition answers True, or
; it has no answer, so a decision by one is a case.
(= (asked:conditions $world $tree)
   (case $tree
     (((Test $c $yes $no)
       (let* (($then (asked:conditions $world $yes)) ($else (asked:conditions $world $no)))
         (if (case $c (((Call (form (LCons (token $function) $_))) (let (World $table $more $names $normal) $world (not (== (unfold:table-get $table $function) LNil)))) ($_1 False)))
             (Choose (Once $c) (LCons (Arm (token "True") $then) (LCons (Arm (token "Empty") $else) LNil)))
             (Test (asked:conditions $world $c) $then $else))))
      ((Do ($kind $pattern $value) $rest) (Do ($kind $pattern (asked:conditions $world $value)) (asked:conditions $world $rest)))
      ((Choose $value2 $arms) (Choose (asked:conditions $world $value2) (asked:arm-conditions $world $arms)))
      ((Each $trees) (Each (asked:each-condition $world $trees)))
      ((Native $word $operands) (Native $word (asked:each-condition $world $operands)))
      ((Once $one) (Once (asked:conditions $world $one)))
      ((Collapse $all) (Collapse (asked:conditions $world $all)))
      ($_2 $tree))))
(= (asked:each-condition $world LNil) LNil)
(= (asked:each-condition $world (LCons $tree $trees)) (LCons (asked:conditions $world $tree) (asked:each-condition $world $trees)))
(= (asked:arm-conditions $world LNil) LNil)
(= (asked:arm-conditions $world (LCons (Arm $pattern $tree) $arms)) (LCons (Arm $pattern (asked:conditions $world $tree)) (asked:arm-conditions $world $arms)))
(= (asked:all-closed $env $world $words $residuals $questions)
   (let* (($prefix (asked:prefix $env)) ($first (asked:led-by LNil (gslt:append (asked:in-residuals $prefix $residuals) (asked:in-residuals $prefix $questions)))))
     (if (== $first LNil) (Closed $residuals $questions LNil)
         (case (asked:functions $env $world $words $first LNil)
           (((Made $made)
             (Closed (asked:with-calls $prefix $made $residuals) (asked:with-calls $prefix $made $questions) (asked:equations $prefix $made $made)))
            ($bad $bad))))))
(= (asked:prefix (Env $prefix $ports $deep $runs $types $laws)) (gslt:format "{}:" $prefix))

; A function is (Function-for QUESTION OPERANDS NAME COUNT TREES), with one tree for
; each inference that can answer. (Led TERM PATH) is a question with those that led to it.
(= (asked:led-by $path LNil) LNil)
(= (asked:led-by $path (LCons $term $terms)) (LCons (Led $term $path) (asked:led-by $path $terms)))
(= (asked:functions $env $world $words LNil $made) (Made (gslt:reverse $made)))
(= (asked:functions $env $world $words (LCons (Led (form (LCons (token $question) $operands)) $path) $rest) $made)
   (let (Split $pattern $actuals $n) (asked:split 1 $operands)
     (if (not (== (asked:function-for $question $pattern $made) none)) (asked:functions $env $world $words $rest $made)
         (case (asked:refused $env $world $question $pattern $path)
           (((some $why) (gslt:bad $why (gslt:transform-text (form (LCons (token $question) $operands)))))
            (none
             (let* (($trees (asked:trees $world $question $pattern)) ($name (asked:name $env $words $made $question $pattern)) ($prefix (asked:prefix $env)))
               (asked:functions $env $world $words (gslt:append $rest (asked:led-by (LCons (Before $question $pattern) $path) (asked:in-trees $prefix $trees)))
                 (LCons (Function-for $question $pattern $name (- $n 1) $trees) $made)))))))))
(= (asked:function-for $question $pattern LNil) none)
(= (asked:function-for $question $pattern (LCons (Function-for $here $form $name $count $trees) $rest))
   (if (and (== $here $question) (== (Key $form) (Key $pattern))) (some $name) (asked:function-for $question $pattern $rest)))
; One tree for each inference that can answer. The question itself is among those
; that led here, so it is not unfolded once more.
(= (asked:trees $world $question $pattern)
   (asked:answering (asked:each-condition $world (asked:each-possible $world (unfold:found $world (LCons (Asked $question $pattern (unfold:sizes $pattern)) LNil) "0" 1
     (unfold:fitting (unfold:clauses-of $world $question $pattern) $pattern))))))
; Without the parts that wait for an answer that no inference can give, as when
; metaType is asked whether a value is a Number.
(= (asked:each-possible $world LNil) LNil)
(= (asked:each-possible $world (LCons $tree $trees)) (LCons (asked:possible $world $tree) (asked:each-possible $world $trees)))
(= (asked:possible $world $tree)
   (case $tree
     (((Do ($kind $pattern $value) $rest)
       ; What VALUE does is done also if nothing comes after it.
       (let* (($first (asked:possible $world $value)) ($now (if (asked:can-be? $world $pattern $value LNil) (asked:possible $world $rest) (code:none))))
         (if (if (== $now (code:none)) (asked:quiet? $world $first LNil) False) (code:none) (Do ($kind $pattern $first) $now))))
      ((Choose $value2 $arms) (Choose (asked:possible $world $value2) (asked:possible-arms $world $value2 $arms)))
      ((Test $c $yes $no) (Test (asked:possible $world $c) (asked:possible $world $yes) (asked:possible $world $no)))
      ((Each $trees) (code:together (asked:answering (asked:each-possible $world $trees))))
      ((Once $one) (let $now2 (asked:possible $world $one) (if (== $now2 (code:none)) $now2 (Once $now2))))
      ((Collapse $all) (Collapse (asked:possible $world $all)))
      ($_ $tree))))
(= (asked:possible-arms $world $value LNil) LNil)
(= (asked:possible-arms $world $value (LCons (Arm $pattern $tree) $arms))
   (let $more (asked:possible-arms $world $value $arms) (if (asked:can-be? $world $pattern $value LNil) (LCons (Arm $pattern (asked:possible $world $tree)) $more) $more)))
; Whether TREE only answers, and changes and prints nothing. SEEN are the questions on
; the way. What the run answers can do something, except for these.
(= (asked:only-read) (gslt:tuple-list (quote ("isUnknown" "clpIsUnknown" "declared" "registered" "holds" "stateRead" "alphaSame" "alphaMatch" "unknown" "termRepra"))))
(= (asked:quiet? $world $tree $seen)
   (case $tree
     (((Leaf $_) True)
      ((Call (form (LCons (token $head) $_1)))
       (if (or (gslt:member $head $seen) (gslt:member $head (LCons "==" (LCons "@unknown" (LCons "@kind?" (LCons "petta-variable?" (LCons "petta-declared" LNil))))))) True
           (let* (((World $table $more $names $normal) $world) ($clauses (unfold:table-get $table $head)))
             (if (== $clauses LNil) False
                 (if (asked:open? $clauses) (let* (($parts (str:split ":" $head)) (($_2 $name) (decons-atom $parts)) ($short (str:join ":" $name)) ($judgment (str:join "" (str:split "-normal" $short)))) (gslt:member $judgment (asked:only-read)))
                     (asked:quiet-clauses? $world $clauses (LCons $head $seen)))))))
      ((Do ($kind $pattern $value) $rest) (if (asked:quiet? $world $value $seen) (asked:quiet? $world $rest $seen) False))
      ((Choose $value2 $arms) (if (asked:quiet? $world $value2 $seen) (asked:quiet-arms? $world $arms $seen) False))
      ((Test $c $yes $no) (asked:all-quiet? $world (LCons $c (LCons $yes (LCons $no LNil))) $seen))
      ((Each $trees) (asked:all-quiet? $world $trees $seen))
      ((Once $one) (asked:quiet? $world $one $seen))
      ((Collapse $all) (asked:quiet? $world $all $seen))
      ($_3 False))))
(= (asked:all-quiet? $world LNil $seen) True)
(= (asked:all-quiet? $world (LCons $tree $trees) $seen) (if (asked:quiet? $world $tree $seen) (asked:all-quiet? $world $trees $seen) False))
(= (asked:quiet-arms? $world LNil $seen) True)
(= (asked:quiet-arms? $world (LCons (Arm $pattern $tree) $arms) $seen) (if (asked:quiet? $world $tree $seen) (asked:quiet-arms? $world $arms $seen) False))
(= (asked:quiet-clauses? $world LNil $seen) True)
(= (asked:quiet-clauses? $world (LCons (Clause $inputs $tree) $rest) $seen) (if (asked:quiet? $world $tree $seen) (asked:quiet-clauses? $world $rest $seen) False))
; Whether an answer of TREE can have this form. SEEN are the questions on the way: one
; that leads back to itself answers nothing else by that.
(= (asked:can-be? $world $pattern $tree $seen)
   (if (case $pattern (((token $text) (or (petta:formal? $text) (== $text "Empty"))) ($_ False))) True
       (case $tree
         (((Leaf $term) (not (== (petta:unified (relay:apart $pattern) $term LNil) none)))
          ((Call (form (LCons (token $function) $operands))) (asked:answer-can-be? $world $pattern $function $operands $seen))
          ((Do $step $rest) (asked:can-be? $world $pattern $rest $seen))
          ((Choose $value $arms) (asked:arm-can-be? $world $pattern $arms $seen))
          ((Test $c $yes $no) (if (asked:can-be? $world $pattern $yes $seen) True (asked:can-be? $world $pattern $no $seen)))
          ((Each $trees) (asked:any-can-be? $world $pattern $trees $seen))
          ((Once $one) (asked:can-be? $world $pattern $one $seen))
          ($_1 True)))))
(= (asked:any-can-be? $world $pattern LNil $seen) False)
(= (asked:any-can-be? $world $pattern (LCons $tree $trees) $seen) (if (asked:can-be? $world $pattern $tree $seen) True (asked:any-can-be? $world $pattern $trees $seen)))
(= (asked:arm-can-be? $world $pattern LNil $seen) False)
(= (asked:arm-can-be? $world $pattern (LCons (Arm $here $tree) $arms) $seen) (if (asked:can-be? $world $pattern $tree $seen) True (asked:arm-can-be? $world $pattern $arms $seen)))
(= (asked:answer-can-be? $world $pattern $function $operands $seen)
   (if (gslt:member $function $seen) False
       (let $clauses (unfold:clauses-of $world $function $operands)
         (if (or (== $clauses LNil) (asked:open? $clauses)) True (asked:clause-can-be? $world $pattern $clauses (LCons $function $seen))))))
(= (asked:clause-can-be? $world $pattern LNil $seen) False)
(= (asked:clause-can-be? $world $pattern (LCons (Clause $inputs $tree) $rest) $seen)
   (if (asked:can-be? $world $pattern $tree $seen) True (asked:clause-can-be? $world $pattern $rest $seen)))
(= (asked:answering LNil) LNil)
(= (asked:answering (LCons $tree $trees)) (let $more (asked:answering $trees) (if (== $tree (code:none)) $more (LCons $tree $more))))
(= (asked:refused $env $world $question $pattern $path)
   (let* (((token $value) (petta:function $env "value")) ($clauses (unfold:clauses-of $world $question $pattern)))
     (if (== $question $value) (some "only a run can tell what this asks of the definition")
     (if (if (asked:open? $clauses) True (if (== $clauses LNil) (not (unfold:defined? $world $question)) False)) (some "only a run can tell what this asks of the definition")
     (if (asked:grows? $question $pattern $path) (some "a question of this definition contains one that led to it") none)))))
; A judgment without inferences, for which only the note stands that there are none.
(= (asked:open? $clauses)
   (case $clauses (((LCons $only LNil) (program:no-fact? $only)) ($_ False))))
(= (asked:grows? $question $pattern LNil) False)
(= (asked:grows? $question $pattern (LCons (Before $here $form) $rest))
   (if (if (== $here $question) (if (<= (unfold:sizes $form) (unfold:sizes $pattern)) (unfold:inside-each $form $pattern) False) False) True
       (asked:grows? $question $pattern $rest)))

; A call of a word is named by this word, and every other question by its judgment.
(= (asked:name $env $words $made $question $pattern)
   (let* (((Words $functions $labels (Host $constants $own $same)) $words) ((token $call) (petta:function $env "call"))
          ($wish (case (if (== $question $call) $pattern none)
                   (((LCons (form (LCons (token "\"Lit\"") (LCons (form (LCons (token $constructor) LNil)) LNil))) $_)
                     (case (program:word-for $constructor $constants) (((some $word) $word) ($_1 $constructor))))
                    ($_2 (let* (($long (str:join "" (str:split (asked:prefix $env) $question)))) (str:join "" (str:split "-normal" $long))))))))
     (asked:free-name $env (gslt:append (host:function-names (program:only-functions $functions)) (asked:names $made)) $wish 1)))
(= (asked:names LNil) LNil)
(= (asked:names (LCons (Function-for $question $form $name $count $trees) $rest)) (LCons $name (asked:names $rest)))
(= (asked:free-name (Env $prefix $ports $deep $runs $types $laws) $taken $wish $n)
   (let $name (if (== $n 1) $wish (gslt:format "{}-{}" $wish $n))
     (if (or (gslt:member $name $taken) (or (program:word-of? $runs $name) (and (== $runs relay) (gslt:member $name (relay:forms))))) (asked:free-name (Env $prefix $ports $deep $runs $types $laws) $taken $wish (+ $n 1)) $name)))

; ---- the questions in trees ----
(= (asked:in-residuals $prefix LNil) LNil)
(= (asked:in-residuals $prefix (LCons $residual $rest))
   (gslt:append (case $residual (((Residual $name $patterns $tree $origin) (asked:in-terms $prefix (host:terms-of $tree))) ($_ LNil))) (asked:in-residuals $prefix $rest)))
(= (asked:in-trees $prefix LNil) LNil)
(= (asked:in-trees $prefix (LCons $tree $trees)) (gslt:append (asked:in-terms $prefix (host:terms-of $tree)) (asked:in-trees $prefix $trees)))
(= (asked:in-terms $prefix LNil) LNil)
(= (asked:in-terms $prefix (LCons $term $terms))
   (gslt:append
     (case $term
       (((form (LCons (token $head) $fields)) (if (str:starts-with $head $prefix) (LCons $term (asked:in-terms $prefix $fields)) (asked:in-terms $prefix $fields)))
        ((form $fields2) (asked:in-terms $prefix $fields2))
        ((Run $tree) (asked:in-terms $prefix (host:terms-of $tree)))
        ($_ LNil)))
     (asked:in-terms $prefix $terms)))

; ---- calls in their place ----
(= (asked:with-calls $prefix $made LNil) LNil)
(= (asked:with-calls $prefix $made (LCons $residual $rest))
   (LCons (case $residual (((Residual $name $patterns $tree $origin) (Residual $name $patterns (code:map asked:called (Calling $prefix $made) $tree) $origin)) ($_ $residual)))
     (asked:with-calls $prefix $made $rest)))
(= (asked:called (Calling $prefix $made) $term)
   (case $term
     (((form (LCons (token $head) $fields))
       (if (str:starts-with $head $prefix)
           (let* (((Split $pattern $actuals $n) (asked:split 1 $fields)) ((some $name) (asked:function-for $head $pattern $made)))
             (form (LCons (token $name) (asked:each-called (Calling $prefix $made) $actuals))))
           (form (LCons (token $head) (asked:each-called (Calling $prefix $made) $fields)))))
      ((form $fields2) (form (asked:each-called (Calling $prefix $made) $fields2)))
      ((Run $tree) (Run (code:map asked:called (Calling $prefix $made) $tree)))
      ($_ $term))))
(= (asked:each-called $calling LNil) LNil)
(= (asked:each-called $calling (LCons $term $terms)) (LCons (asked:called $calling $term) (asked:each-called $calling $terms)))

; The equations of the functions, as residuals without an origin in the program.
(= (asked:equations $prefix $all LNil) LNil)
(= (asked:equations $prefix $all (LCons (Function-for $question $form $name $count $trees) $rest))
   (gslt:append (asked:each-equation (Calling $prefix $all) $name (program:unknown $count 1) $trees) (asked:equations $prefix $all $rest)))
(= (asked:each-equation $calling $name $arguments LNil)
   LNil)
(= (asked:each-equation $calling $name $arguments (LCons $tree $trees))
   (let* (($known (gslt:collect-fields petta:formals $arguments)) ($now (match:simplified $known (code:map asked:called $calling $tree)))
          ((Headed $patterns $rest) (asked:headed $arguments $now)))
     (LCons (Residual $name $patterns $rest (Origin LNil none)) (asked:each-equation $calling $name $arguments $trees))))
; A match of an operand that comes first goes into the head of the equation. What is
; left of the tree has the pattern in the place of the operand.
(= (asked:headed $patterns $tree)
   (case $tree
     (((Do (Let $pattern (Leaf (token $x))) $rest)
       (if (if (gslt:member (token $x) $patterns) (if (gslt:member $x (petta:formals $pattern)) False (asked:shown? $pattern)) False)
           (let $values (LCons ($x $pattern) LNil) (asked:headed (code:put-all $values $patterns) (code:map code:put $values $rest)))
           (Headed $patterns $tree)))
      ($_ (Headed $patterns $tree)))))
; Whether the host sees in a value what the pattern asks: a list of any length has
; no form of its own.
(= (asked:shown? $pattern)
   (case $pattern
     (((form (LCons (token "\"Expr\"") (LCons (token $_) LNil))) False)
      ((form (LCons $_1 $fields)) (asked:all-shown? $fields))
      ($_2 True))))
(= (asked:all-shown? LNil) True)
(= (asked:all-shown? (LCons $field $fields)) (if (asked:shown? $field) (asked:all-shown? $fields) False))
