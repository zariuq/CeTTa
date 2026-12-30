; Equations as trees that can be computed with.
;
;    (Leaf TERM)             TERM, which holds no call
;    (Call TERM)             what a call answers
;    (Do STEP TREE)          TREE for every answer of the step
;    (Choose TREE ARMS)      the first (Arm PATTERN TREE) that takes an answer
;    (Test TREE TREE TREE)   the first or the second, by a condition
;    (Each TREES)            all of them, so (Each LNil) has no answer
;    (Once TREE)             one answer
;    (Collapse TREE)         all answers as one expression
;
; A step is (Let PATTERN TREE), or (Bind FORMAL TREE) where the formal is new.
; Terms are forms and tokens, as in terms.metta.

(= (code:none) (Each LNil))
(= (code:into $at $n) (gslt:format "{}.{}" $at $n))
(= (code:after LNil $tree) $tree)
(= (code:after (LCons $step $steps) $tree) (Do $step (code:after $steps $tree)))
; The steps at the front of a tree, and what comes after them.
(= (code:parts $tree)
   (case $tree
     (((Do $step $rest) (let (Parts $steps $core) (code:parts $rest) (Parts (LCons $step $steps) $core)))
      ($core2 (Parts LNil $core2)))))
(= (code:together $trees)
   (let $all (code:spliced $trees) (case $all (((LCons $only LNil) $only) ($several (Each $several))))))
(= (code:spliced LNil) LNil)
(= (code:spliced (LCons $tree $trees))
   (let $more (code:spliced $trees)
     (case $tree (((Each $inner) (gslt:append $inner $more)) ($other (LCons $other $more))))))

; ---- from an equation ----
; A call inside a term goes before it as a step of its own. AT gives these
; steps names that no other place has.

; The head of a term that is no call: a constructor, a scope, a name, a sort.
(= (code:data-head? $field)
   (case $field
     (((token $text)
       (or (str:starts-with $text "\"") (or (gslt:member $text (code:data-heads)) (petta:formal? $text))))
      ($_ True))))
(= (code:data-heads) (LCons "idx" (LCons "binding:scope" (LCons "binding:name" (LCons "collection:bag" (LCons "Arrow" LNil))))))

(= (code:of $at $form)
   (case $form
     (((token $text) (Leaf (token $text)))
      ((form (LCons (token "let") (LCons $pattern (LCons $value (LCons $body LNil)))))
       (Do (Let $pattern (code:of (code:into $at 1) $value)) (code:of (code:into $at 2) $body)))
      ((form (LCons (token "case") (LCons $value2 (LCons (form $arms) LNil))))
       (Choose (code:of (code:into $at 1) $value2) (code:arms $at 2 $arms)))
      ((form (LCons (token "if") (LCons $condition (LCons $yes (LCons $no LNil)))))
       (Test (code:of (code:into $at 1) $condition) (code:of (code:into $at 2) $yes) (code:of (code:into $at 3) $no)))
      ((form (LCons (token "superpose") (LCons (form $all) LNil))) (code:together (code:each $at 1 $all)))
      ((form (LCons (token "empty") LNil)) (Each LNil))
      ((form (LCons (token "once") (LCons $one LNil))) (Once (code:of (code:into $at 1) $one)))
      ((form (LCons (token "collapse") (LCons $every LNil))) (Collapse (code:of (code:into $at 1) $every)))
      ((form LNil) (Leaf (form LNil)))
      ((form (LCons $head $operands))
       (let (Parts $steps $terms) (code:operands $at 1 $operands)
         (code:after $steps (if (code:data-head? $head) (Leaf (form (LCons $head $terms))) (Call (form (LCons $head $terms))))))))))
(= (code:each $at $n LNil) LNil)
(= (code:each $at $n (LCons $form $forms)) (LCons (code:of (code:into $at $n) $form) (code:each $at (+ $n 1) $forms)))
(= (code:arms $at $n LNil) LNil)
(= (code:arms $at $n (LCons $arm $arms))
   (let (form (LCons $pattern (LCons $body LNil))) $arm
     (LCons (Arm $pattern (code:of (code:into $at $n) $body)) (code:arms $at (+ $n 1) $arms))))
(= (code:operands $at $n LNil) (Parts LNil LNil))
(= (code:operands $at $n (LCons $operand $operands))
   (let* (((Parts $first $core) (code:parts (code:of (code:into $at $n) $operand)))
          ((Parts $more $terms) (code:operands $at (+ $n 1) $operands)))
     (case $core
       (((Leaf $term) (Parts (gslt:append $first $more) (LCons $term $terms)))
        ($_ (let $name (token (gslt:format "$v {}.{}" $at $n))
              (Parts (gslt:append $first (LCons (Bind $name $core) $more)) (LCons $name $terms))))))))

; ---- back to an equation ----
; (Run TREE) stands in a term for the answer of TREE.

(= (code:form $tree)
   (case $tree
     (((Leaf $term) (code:written $term))
      ((Call $call) (code:written $call))
      ((Do ($kind (form (LCons (token "@atom") (LCons $atom LNil))) (Call (form (LCons (token "get-atoms") (LCons $space LNil))))) $rest2)
       (petta:form3 "match" (code:written $space) (code:written $atom) (code:form $rest2)))
      ((Do ($kind2 $pattern $value) $rest) (petta:form3 "let" (code:written $pattern) (code:form $value) (code:form $rest)))
      ((Choose $asked (LCons (Arm (token "True") $then) LNil)) (petta:form3 "if" (code:form $asked) (code:form $then) (petta:nothing)))
      ((Choose $value2 $arms) (petta:form2 "case" (code:form $value2) (form (code:written-arms $arms))))
      ((Test $condition $yes $no) (petta:form3 "if" (code:form $condition) (code:form $yes) (code:form $no)))
      ((Each LNil) (petta:nothing))
      ((Each $trees) (petta:form1 "superpose" (form (code:forms $trees))))
      ((Native "hyperpose" $members) (petta:form1 "hyperpose" (form (code:forms $members))))
      ((Native "hyperpose of a value" (LCons $value3 LNil)) (petta:form1 "hyperpose" (code:form $value3)))
      ((Native "forall" (LCons $generator2 (LCons $holds LNil))) (petta:form2 "forall" (code:generator-inside (code:form $generator2)) (code:form $holds)))
      ((Native "foldall" (LCons $step (LCons $generator (LCons $first LNil))))
       (petta:form3 "foldall" (code:form $step) (code:generator (code:form $generator)) (code:form $first)))
      ((Native $word $operands) (form (LCons (token $word) (code:forms $operands))))
      ((Once $one) (petta:form1 "once" (code:form $one)))
      ((Collapse $all) (petta:form1 "collapse" (code:form $all))))))
(= (code:forms LNil) LNil)
(= (code:forms (LCons $tree $trees)) (LCons (code:form $tree) (code:forms $trees)))
(= (code:written-arms LNil) LNil)
(= (code:written-arms (LCons (Arm $pattern $tree) $arms))
   (LCons (form (LCons (code:written $pattern) (LCons (code:form $tree) LNil))) (code:written-arms $arms)))
(= (code:written $term)
   (case $term
     (((form (LCons (token "@written") (LCons $written LNil))) (code:written $written))
      ((form $fields) (form (code:all-written $fields)))
      ((Run $tree) (code:form $tree))
      ($token $token))))
(= (code:all-written LNil) LNil)
(= (code:all-written (LCons $term $terms)) (LCons (code:written $term) (code:all-written $terms)))

(= (petta:formals (Run $tree)) (gslt:collect-fields petta:formals (host:terms-of $tree)))

; ---- terms of a tree ----

; TREE with (F ENV TERM) for each of its terms, and (F IN-PATTERNS TERM) for each
; of its patterns.
(= (code:map $f $env $tree) (code:map-with $f $env $env $tree))
(= (code:map-with $f $env $in-patterns $tree)
   (case $tree
     (((Leaf $term) (Leaf ($f $env $term)))
      ((Call $call) (Call ($f $env $call)))
      ((Do ($kind $pattern $value) $rest)
       (Do ($kind ($f $in-patterns $pattern) (code:map-with $f $env $in-patterns $value)) (code:map-with $f $env $in-patterns $rest)))
      ((Choose $value2 $arms) (Choose (code:map-with $f $env $in-patterns $value2) (code:map-arms $f $env $in-patterns $arms)))
      ((Test $condition $yes $no)
       (Test (code:map-with $f $env $in-patterns $condition) (code:map-with $f $env $in-patterns $yes) (code:map-with $f $env $in-patterns $no)))
      ((Each $trees) (Each (code:map-all $f $env $in-patterns $trees)))
      ((Native $word $operands) (Native $word (code:map-all $f $env $in-patterns $operands)))
      ((Once $one) (Once (code:map-with $f $env $in-patterns $one)))
      ((Collapse $all) (Collapse (code:map-with $f $env $in-patterns $all))))))
(= (code:map-all $f $env $in-patterns LNil) LNil)
(= (code:map-all $f $env $in-patterns (LCons $tree $trees))
   (LCons (code:map-with $f $env $in-patterns $tree) (code:map-all $f $env $in-patterns $trees)))
(= (code:map-arms $f $env $in-patterns LNil) LNil)
(= (code:map-arms $f $env $in-patterns (LCons (Arm $pattern $tree) $arms))
   (LCons (Arm ($f $in-patterns $pattern) (code:map-with $f $env $in-patterns $tree)) (code:map-arms $f $env $in-patterns $arms)))

; TERM with the values that (NAME TERM) pairs give to its formals.
(= (code:put $values $term)
   (case $term
     (((token $text)
       (if (petta:formal? $text)
           (case (gslt:lookup-type $values $text) (((some $value) $value) (none (token $text)))) (token $text)))
      ((form $fields) (form (code:put-all $values $fields)))
      ((Run $tree) (Run (code:map code:put $values $tree))))))
(= (code:put-all $values LNil) LNil)
(= (code:put-all $values (LCons $term $terms)) (LCons (code:put $values $term) (code:put-all $values $terms)))

; The body of a scope with TERM for its variable. Below DEPTH more scopes the
; variables that TERM has from outside are counted from there. A scope of a
; program can have the name that the program gives its variable as one more
; field. Then a formal of TERM takes this name, "$u PLACE" becomes "$q PLACE":
; the place alone says which formal it is.
(= (code:open $depth $term $body)
   (case $body
     (((form (LCons (token "idx") (LCons (token $i) LNil)))
       (if (== $i (gslt:format "{}" $depth)) (code:deeper $depth 0 $term) $body))
      ((form (LCons (token "binding:scope") (LCons $inner $name)))
       (form (LCons (token "binding:scope") (LCons (code:open (+ $depth 1) $term $inner) $name))))
      ((form $fields) (form (code:open-all $depth $term $fields)))
      ($token $token))))
(= (code:open-all $depth $term LNil) LNil)
(= (code:open-all $depth $term (LCons $field $fields)) (LCons (code:open $depth $term $field) (code:open-all $depth $term $fields)))
(= (code:deeper $by $below $term)
   (if (== $by 0) $term
       (case $term
         (((form (LCons (token "idx") (LCons (token $i) LNil)))
           (let $n (str:string->number $i) (petta:form1 "idx" (petta:number (if (< $n $below) $n (+ $n $by))))))
          ((form (LCons (token "binding:scope") (LCons $inner $name)))
           (form (LCons (token "binding:scope") (LCons (code:deeper $by (+ $below 1) $inner) $name))))
          ((form $fields) (form (code:all-deeper $by $below $fields)))
          ($token $token)))))
(= (code:all-deeper $by $below LNil) LNil)
(= (code:all-deeper $by $below (LCons $field $fields)) (LCons (code:deeper $by $below $field) (code:all-deeper $by $below $fields)))
(= (code:opened (LCons $body $name) $term)
   (code:open 0 (case $name (((LCons (token $own) LNil) (code:called $own $term)) ($_ $term))) $body))
(= (code:called $own $term)
   (case $term
     (((token $text) (let $place (code:place $text) (if (== $place "") $term (token (gslt:format "{} {}" $own $place)))))
      ((form $fields) (form (code:all-called $own $fields))))))
(= (code:all-called $own LNil) LNil)
(= (code:all-called $own (LCons $term $terms)) (LCons (code:called $own $term) (code:all-called $own $terms)))
; What stands behind the space in a formal that the unfolding has named, or "".
; No variable of a program has a space in its name.
; (@map-atom L F) and its like, as PeTTa writes them: (map-atom L $x BODY), where
; an error comes out of BODY, as it does not out of (map-atom L F). FORM is a text
; of PeTTa.
(= (code:written-out $form)
   (case $form
     (((form (LCons (token "quote") $_)) $form)
      ((form (LCons (token "@called") $called)) (form (code:each-written-out $called)))
      ((form (LCons (token "@map-atom") $fields1)) (code:with-body "map-atom" 1 (code:each-written-out $fields1)))
      ((form (LCons (token "@filter-atom") $fields2)) (code:with-body "filter-atom" 1 (code:each-written-out $fields2)))
      ((form (LCons (token "@foldl-atom") $fields3)) (code:with-body "foldl-atom" 2 (code:each-written-out $fields3)))
      ((form $fields) (form (code:each-written-out $fields)))
      ($_1 $form))))
(= (code:with-body $word $count $fields)
   (let* (((LCons $function $before) (gslt:reverse $fields)) ((Body $names $body) (code:body-of $count $function)))
     (form (LCons (token $word) (gslt:append (gslt:reverse $before) (gslt:append $names (LCons $body LNil)))))))
; The variables and the body of a lambda, or a call of the function with new ones.
(= (code:body-of $count $function)
   (case (case $function
           (((form (LCons (token "|->") (LCons (form $parameters) (LCons $body LNil))))
             (if (if (== (gslt:length $parameters) $count) (code:all-names? $parameters) False) (Body $parameters $body) none))
            ($_ none)))
     ((none (let $names (code:new-names $count 1 (petta:formals $function)) (Body $names (form (LCons $function $names)))))
      ($found $found))))
(= (code:new-names $count $n $used)
   (if (== $count 0) LNil
       (let $name (gslt:format "$e{}" $n)
         (if (gslt:member $name $used) (code:new-names $count (+ $n 1) $used)
             (LCons (token $name) (code:new-names (- $count 1) (+ $n 1) $used))))))
(= (code:each-written-out LNil) LNil)
(= (code:each-written-out (LCons $form $forms)) (LCons (code:written-out $form) (code:each-written-out $forms)))
(= (code:all-names? LNil) True)
(= (code:all-names? (LCons $form $forms)) (case $form (((token $text) (if (petta:formal? $text) (code:all-names? $forms) False)) ($_ False))))
; (@quiet F A) is F applied to A through a variable, as PeTTa keeps an error to
; itself there. The names are new in the whole of FORM.
(= (code:through-variables $form)
   (let (Through $now $n) (code:each-through (gslt:dedup (petta:formals $form)) 1 (LCons $form LNil)) (let (LCons $only $_) $now $only)))
(= (code:each-through $used $n LNil) (Through LNil $n))
(= (code:each-through $used $n (LCons $form $forms))
   (let* (((Through $first $then) (code:one-through $used $n $form)) ((Through $rest $last) (code:each-through $used $then $forms))) (Through (LCons $first $rest) $last)))
(= (code:one-through $used $n $form)
   (case $form
     (((form (LCons (token "@quiet") (LCons $function $given)))
       (let* (((Through (LCons $f $items) $then) (code:each-through $used $n (LCons $function $given))))
         (case $f
           (((token $name)
             (if (petta:formal? $name) (Through (form (LCons $f $items)) $then) (code:called-through $used $then $f $items)))
            ($_ (code:called-through $used $then $f $items))))))
      ((form $fields) (let (Through $now $then2) (code:each-through $used $n $fields) (Through (form $now) $then2)))
      ($_1 (Through $form $n)))))
(= (code:called-through $used $n $f $items)
   (let $name (gslt:format "$f{}" $n)
     (if (gslt:member $name $used) (code:called-through $used (+ $n 1) $f $items)
         (Through (petta:form3 "let" (token $name) $f (form (LCons (token $name) $items))) (+ $n 1)))))
; forall goes over the answers of a call, with its operands inside. A lambda without
; parameters makes a call of anything else.
(= (code:generator-inside $form)
   (if (case $form
         (((form (LCons (token $head) $fields))
           (if (or (gslt:member $head (LCons "let" (LCons "let*" (LCons "match" LNil)))) (program:folds-nothing? $head)) False
               (if (== $head "superpose") (code:all-members? $fields) True)))
          ($_ False)))
       $form (form (LCons (petta:form2 "|->" (form LNil) $form) LNil))))
; What foldall goes through. PeTTa evaluates the operands of a call before it
; folds, so everything else than a let, a match or a call of values gets a let.
(= (code:generator $form)
   (if (case $form
         (((form (LCons (token $head) $fields))
           (if (gslt:member $head (LCons "let" (LCons "let*" (LCons "match" LNil)))) True
               (if (program:folds-nothing? $head) False (if (== $head "superpose") (code:all-members? $fields) (code:all-values? $fields)))))
          ($_ False)))
       $form (petta:form3 "let" (token "$_") (form LNil) $form)))
(= (code:all-values? LNil) True)
(= (code:all-values? (LCons $form $forms))
   (if (case $form (((token $_) True) ((form (LCons (token "quote") $_1)) True) ((form (LCons (token "|->") $_2)) True) ($_3 False))) (code:all-values? $forms) False))
(= (code:all-members? $fields) (case $fields (((LCons (form $members) LNil) (code:all-values? $members)) ($_ (code:all-values? $fields)))))
(= (code:place $text)
   (if (petta:formal? $text) (let $parts (str:split " " $text) (if (== (size-atom $parts) 2) (let ($_ $place) $parts $place) "")) ""))
(= (code:same-formal $a $b)
   (if (== $a $b) True (let $place (code:place $a) (if (== $place "") False (== $place (code:place $b))))))
