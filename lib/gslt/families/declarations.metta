(= (fam:ref $env $name)
   (case (gslt:lookup-type $env $name)
     (((some $v) $v)
      (none (let $symbol (str:string->symbol $name)
        (if (gslt:member $symbol (gslt:tuple-list
             (declared compatible presentation equational same conversion step reach modulo behavior
              yes no top bot forward backward)))
            $symbol (gslt:bad "unknown family name" $name)))))))

; An external stage is relative to the declaring module, independent
; of the directory in which a question is checked.
(= (fam:stage-file $file $other)
   (if (== (get-type $other) String)
       (let $base (gslt:directory $file)
         (if (or (str:starts-with $other "/") (== $base "")) $other
             (str:concat $base (str:concat "/" $other))))
       (gslt:bad "expected a stage file name" $other)))

; The data of the object language have string heads. A named judgment
; has a symbol head. The receiver checks the declaration and its ports.
; Adjacent root steps share their intermediate endpoints. Expand them
; before inspecting an interpretation so that every user of the map
; sees the same open derivation, including its ordered premises.
(= (fam:root-path $sort $from LNil) (Ok LNil))
(= (fam:root-path $sort $from (LCons $clause $more))
   (if (gslt:map-section step $clause)
       (case (gslt:tuple-list $clause)
         (((LCons step (LCons $label (LCons $to $ps)))
           (case (fam:root-path $sort $to $more)
             (((Ok $rest)
               (let $one (if (== $ps LNil)
                             (witness (rewrite $label (at) $to))
                             (witness (rewrite $label (at) $to (gslt:tagged premises $ps))))
                 (Ok (LCons (prove $sort $from ~> $to $one) $rest))))
              ($bad $bad))))
          ($_ (gslt:bad "expected a rule name and its result" $clause))))
       (gslt:bad "expected a step in the path" $clause)))

(= (fam:path-body $body)
   (if (gslt:map-section path $body)
       (case (gslt:tuple-list $body)
         (((LCons path (LCons $sort (LCons $from $steps)))
           (case (fam:root-path $sort $from $steps)
             (((Ok LNil) (by ~>* (witness (prove $sort $from = $from (witness)))))
              ((Ok $rows) (by ~>* (gslt:tagged witness $rows)))
              ($bad $bad))))
          ($_ (gslt:bad "expected a path sort and its starting point" $body))))
       (by ~>* $body)))

(= (fam:node $file $name $args)
   (case ($name $args)
     ((("by" (~>* $proof)) (fam:path-body $proof))
      (("stage" ($theory)) (stage $file $theory))
      (("stage" ($first $second))
       (if (== (get-type $second) String)
           (stage (fam:stage-file $file $first) $second)
           (stage $file $first $second)))
      (("stage" ($other $theory $providers))
       (stage (fam:stage-file $file $other) $theory $providers))
      (("index" ($i $stage)) (stage-at $i $stage))
      (("free" ($sort $var)) ((Free $sort) $var))
      (("claim" ($head $tail))
       (if (== (get-type $head) String)
           (if (== (get-metatype $tail) Expression)
               (gslt:prepend-field (str:string->symbol $head) $tail)
               (gslt:bad "expected a tuple of judgment arguments" $tail))
           (gslt:bad "expected a judgment name" $head)))
      (("next" ($n)) (if (gslt:stage-search-natural $n) (+ 1 $n)
                         (gslt:bad "expected a natural index" $n)))
      (("append" ($expr $item)) (fam:append $expr $item))
      (("append" $_) (gslt:bad "expected a variadic family record and one item" $args))
      ($other (fam:record (str:string->symbol $name) $args)))))

(= (fam:append $expr $item)
   (case (gslt:bad-in ($expr $item))
     (((some $bad) $bad)
      (none
       (if (and (== (get-metatype $expr) Expression) (not (== $expr ())))
           (let ($tag $rest) (decons-atom $expr)
             (if (gslt:member $tag (gslt:tuple-list
                  (relations relation-table sorts tuple operators judgments
                   equations rewrites inferences premises witness stages arrows
                   indices via legs routes word proofs edits assumptions context
                   together points branches)))
                 (gslt:prepend-field $tag
                   (gslt:list-to-tuple (gslt:append (gslt:tuple-list $rest) (LCons $item LNil))))
                 (gslt:bad "expected a variadic family record" $expr)))
           (gslt:bad "expected a variadic family record" $expr))))))

(= (fam:select-node $file $env $args)
   (case $args
     (((LCons $count (LCons $first (LCons $later LNil)))
       (let $n (fam:value $file $env $count)
         (case (gslt:bad-in $n)
           (((some $bad) $bad)
            (none
             (if (gslt:stage-search-natural $n)
                 (if (== $n 0) (fam:value $file $env $first) (fam:value $file $env $later))
                 (gslt:bad "expected a natural index" $n)))))))
      ($other (gslt:bad "expected a natural index and two branches" $other)))))

(= (fam:iter $file $env $k $acc $body $j $limit $cur)
   (case (gslt:bad-in $cur)
     (((some $bad) $bad)
      (none
       (if (== $j $limit) $cur
           (let $next (fam:value $file (LCons ($acc $cur) (LCons ($k $j) $env)) $body)
             (fam:iter $file $env $k $acc $body (+ $j 1) $limit $next)))))))

(= (fam:iter-node $file $env $args)
   (case $args
     (((LCons $count (LCons $base (LCons $step LNil)))
       (if (== (gslt:label $step) "FAbs")
           (let $inner (gslt:child $step 1)
             (if (== (gslt:label $inner) "FAbs")
                 (let $n (fam:value $file $env $count)
                   (case (gslt:bad-in $n)
                     (((some $bad) $bad)
                      (none
                       (if (gslt:stage-search-natural $n)
                           (let* (($k (gslt:token (gslt:child $step 0)))
                                  ($acc (gslt:token (gslt:child $inner 0)))
                                  ($body (gslt:child $inner 1))
                                  ($init (fam:value $file $env $base)))
                             (fam:iter $file $env $k $acc $body 0 $n $init))
                           (gslt:bad "expected a natural index" $n))))))
                 (gslt:bad "expected a two-variable step binder" $step)))
           (gslt:bad "expected a two-variable step binder" $step)))
      ($other (gslt:bad "expected a count, base value and step binder" $other)))))

(= (fam:record $tag $args)
   (if (gslt:member $tag (gslt:tuple-list
       (relations relation-step relation-table collection-members from to sorts tuple
        HashBag HashSet Vec Arrow Pi Multi fact presented-fact member-proof
        relation step path scope fresh fresh-proof each-proof
        interpret operators judgments ports equations rewrites inferences by witness
        prove at rewrite forward backward premises hypothesis rule use input
        stages arrows arrow presented parallel proved proofs edits listed
        cone routes word diagram fragment indices along via legs supported agree-at
        fixed then-map generated refinements representatives postcompose some-stage
        together between judgment-at sequent-at assumptions context binding into assign
        observe modal-question modal-at dia box and or not is point cover points presentations
        branches)))
       (cons-atom $tag $args)
       (gslt:bad "unknown family constructor" $tag)))

; An indexed supplier closes over the free family names in its body.
; Capturing the whole environment nests every older supplier in each
; later one. Both branches of a selection can be needed at later indices.
(= (fam:references LNil $bound $acc) $acc)
(= (fam:references (LCons $v $rest) $bound $acc)
   (fam:references $rest $bound (fam:free-names $v $bound $acc)))

(= (fam:free-names $v $bound $acc)
   (case (gslt:label $v)
     (("FRef" (let $name (gslt:token (gslt:child $v 0))
                (if (gslt:member $name $bound) $acc (LCons $name $acc))))
      ("FTuple" (fam:references (gslt:items (gslt:child $v 0)) $bound $acc))
      ("FTerm" (fam:references (gslt:items (gslt:child $v 1)) $bound $acc))
      ("FNode" (fam:references (gslt:items (gslt:child $v 1)) $bound $acc))
      ("FAbs" (fam:free-names (gslt:child $v 1)
                (LCons (gslt:token (gslt:child $v 0)) $bound) $acc))
      ("FEach" (fam:free-names (gslt:child $v 2)
                 (LCons (gslt:token (gslt:child $v 1)) $bound) $acc))
      ($_ $acc))))

(= (fam:capture LNil $names) LNil)
(= (fam:capture (LCons ($name $value) $rest) $names)
   (if (gslt:member $name $names)
       (LCons ($name $value) (fam:capture $rest (gslt:remove-name $name $names)))
       (fam:capture $rest $names)))

(= (fam:values $file $env LNil) ())
(= (fam:values $file $env (LCons $v $rest))
   (let* (($head (fam:value $file $env $v))
          ($tail (fam:values $file $env $rest)))
     (cons-atom $head $tail)))

(= (fam:value $file $env $v)
   (case (gslt:label $v)
     (("FRef" (fam:ref $env (gslt:token (gslt:child $v 0))))
      ("FText" (gslt:token (gslt:child $v 0)))
      ("FNat" (parse (gslt:token (gslt:child $v 0))))
      ("FPort" (str:string->symbol (str:concat "@" (gslt:token (gslt:child $v 0)))))
      ("FStep" ~>) ("FPath" ~>*) ("FEqual" =)
      ("FTuple" (fam:values $file $env (gslt:items (gslt:child $v 0))))
      ("FTerm"
       (gslt:prepend-field (gslt:token (gslt:child $v 0))
         (fam:values $file $env (gslt:items (gslt:child $v 1)))))
      ("FNode"
       (let* (($name (gslt:token (gslt:child (gslt:child $v 0) 0)))
              ($raw (gslt:items (gslt:child $v 1))))
         (case $name
           (("select" (fam:select-node $file $env $raw))
            ("iter" (fam:iter-node $file $env $raw))
            ($_ (fam:node $file $name (fam:values $file $env $raw)))))))
      ("FAbs"
       (let* (($n (gslt:token (gslt:child $v 0)))
              ($binder (str:string->symbol (str:concat $n ".")))
              ($body (fam:value $file (LCons ($n (str:string->symbol $n)) $env) (gslt:child $v 1))))
         ($binder $body)))
      ("FEach"
       (if (== (gslt:token (gslt:child $v 0)) "each")
           (let* (($n (gslt:token (gslt:child $v 1)))
                  ($body (gslt:child $v 2))
                  ($initial (fam:value $file (LCons ($n 0) $env) $body)))
             (case (gslt:bad-in $initial)
               (((some $bad) $bad)
                (none (let $used (fam:free-names $body (LCons $n LNil) LNil)
                        (with-argument fam:offer (Indexed $file (fam:capture $env $used) $n $body)))))))
           (gslt:bad "expected each" (gslt:token (gslt:child $v 0)))))
      ($other (gslt:bad "expected a family expression" $other)))))

; An indexed expression is a finite syntax tree with one natural input.
; Both the enumerator and the verifier instantiate it at the cited rank.
(= (fam:offer (Indexed $file $env $n $body) $i)
   (let $x (fam:value $file (LCons ($n $i) $env) $body)
     (case (gslt:bad-in $x)
       (((some $bad) $bad) (none (some $x))))))

; A branch list is an ordered multimap. Different representatives of
; the same source can become compatible only at a later stage.
(= (fam:at-stage $stage LNil) (Ok LNil))
(= (fam:at-stage $stage (LCons $entry $rest))
   (case $entry
     ((($from $route)
       (case (fam:at-stage $stage $rest)
         (((Ok $more) (if (gslt:same $from $stage)
                          (Ok (LCons (some $route) $more)) (Ok $more)))
          ($bad $bad))))
      ($_ (gslt:bad "expected a stage and route in branches" $entry)))))

(= (fam:offer $data $stage $i)
   (case (fam:offer $data $i)
     (((some $branches)
       (case (ind:fields branches $branches)
         (((Ok $entries)
           (case (fam:at-stage $stage $entries)
             (((Ok LNil) none)
              ((Ok $choices) (let $options (gslt:list-to-tuple $choices) (superpose $options)))
              ($bad $bad))))
          ($_ (some $branches)))))
      ($bad $bad))))

(= (fam:rows $file LNil $env $queries) (Ok (gslt:reverse $queries)))
(= (fam:rows $file (LCons $b $rest) $env $queries)
   (let* (($ask (== (gslt:label $b) "FAsk"))
          ($name (gslt:token (gslt:child $b (if $ask 1 0)))))
     (if (or (not (== (gslt:lookup-type $env $name) none))
             (not (== (gslt:lookup-type $queries $name) none)))
         (gslt:bad "duplicate family binding" $name)
         (let $v (if $ask
                 (if (== (gslt:token (gslt:child $b 0)) "ask")
                     (Inquiry (fam:value $file $env (gslt:child $b 2))
                              (fam:value $file $env (gslt:child $b 3)))
                     (gslt:bad "expected ask" (gslt:token (gslt:child $b 0))))
                 (fam:value $file $env (gslt:child $b 1)))
           (case (gslt:bad-in $v)
             (((some $bad) $bad)
              (none (if $ask
                        (fam:rows $file $rest $env (LCons ($name $v) $queries))
                        (fam:rows $file $rest (LCons ($name $v) $env) $queries)))))))))

; The host API also accepts callable suppliers. A file can use only a
; finite table or the total indexed syntax above in those positions.
(= (fam:indexed $s)
   (case $s (((with-argument fam:offer (Indexed $_ $_2 $_3 $_4)) True) ($_5 False))))

(= (fam:arrows $a)
   (case $a
     (((presented $edges (listed $s)) (and (fam:arrows $edges) (fam:indexed $s)))
      ((presented $edges $laws) (and (fam:arrows $edges) (gslt:map-section equations $laws)))
      ($_ (or (gslt:finite-arrows $a) (fam:indexed $a))))))

(= (fam:map $d)
   (case $d
     (((diagram $s $a) (and (fam:arrows $a) (gslt:finite-arrows (fam:plain $a))))
      ((diagram $s $a $c) (and (fam:arrows $a) (gslt:finite-arrows (fam:plain $a))))
      ((fragment $s $a $i) (fam:arrows $a))
      ((fragment $s $a $i $c) (fam:arrows $a))
      ((along $from $_ $to) (and (fam:map $from) (fam:map $to)))
      ((supported $from $_2 $to) (and (fam:map $from) (fam:map $to)))
      ((agree-at $from $_3 $_4 $to) (and (fam:map $from) (fam:map $to)))
      ((then-map $first $second) (and (fam:map $first) (fam:map $second)))
      ($_5 False))))

(= (fam:plain $a)
   (case $a (((presented $edges $laws) $edges) ($_ $a))))

(= (fam:listing $spec)
   (case $spec
     (((fixed $m) (fam:map $m))
      ((generated $arrows) (fam:arrows $arrows))
      ((refinements $d) (fam:map $d))
      ((postcompose $p $m) (and (fam:listing $p) (fam:map $m)))
      ((some-stage $p) (fam:listing $p))
      ((representatives $s $sup $d) (and (fam:indexed $sup) (and (fam:map $s) (fam:map $d))))
      ($_ (fam:indexed $spec)))))

(= (fam:select $file $tree $name $query)
   (case (gslt:module-entries $tree)
     (((Ok $_ $families)
       (case (gslt:lookup-type $families $name)
         (((some $rows)
           (case (fam:rows $file $rows LNil LNil)
             (((Ok $all)
               (case (gslt:lookup-type $all $query)
                 (((some (Inquiry $listing $q))
                   (case (ind:questions $q)
                     (((Ok $_2)
                       (if (fam:listing $listing) (Ok $listing $q)
                           (gslt:bad "expected a family listing" $query)))
                      ($bad $bad))))
                  (none (gslt:bad "unknown family question" $query)))))
              ($bad $bad))))
          (none (gslt:bad "unknown family" $name)))))
      ($bad $bad))))

(= (fam:read $file $name $query)
   (case (gslt:module-parser)
     (((gslt:parser $parser)
       (let* (($parsed (langdef:parse-authored-file $parser $file))
              ($_ (langdef:close-authored-parser $parser)))
         (case $parsed
           (((LangDef:AuthoredParseAccepted $_2 $_3 $_4 ($tree)) (fam:select $file $tree $name $query))
            ($bad (gslt:bad "expected one module reading" $bad))))))
      ($bad $bad))))

(= (gslt:read-family $file $name $query)
   (case (fam:read $file $name $query)
     (((gslt:bad $why $where) (gslt:refused $why $where)) ($other $other))))

(= (gslt:search-family $file $name $query $library $rounds)
   (case (gslt:read-family $file $name $query)
     (((Ok $listing $q) (gslt:search-transform-family $listing $q $library $rounds))
      ($bad $bad))))

(: gslt:check-family (-> %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-family $file $name $query $receipt $library $work)
   (case (gslt:read-family $file $name $query)
     (((Ok $listing $q) (gslt:check-transform-family $listing $q $receipt $library $work))
      ($bad $bad))))

(= (gslt:run-family $file $name $query $library (rounds $first $last $unit))
   (case (gslt:read-family $file $name $query)
     (((Ok $listing $q)
       (case (gslt:search-transform-family $listing $q $library (rounds $first $last $unit))
         (((found $rank $depth $map $answer)
           (let (Ok $n $reading) (gslt:stage-plan $unit)
             (gslt:check-transform-family $listing $q (found $rank $depth $map $answer)
               $library (gslt:stage-allowance (* $n (+ 1 $last)) $reading))))
          ($other $other))))
      ($bad $bad))))

; Inspect a finite sample of every indexed field. The offered marker
; distinguishes a sample from the full table of a closed presentation.
(= (fam:sample-items LNil $i) LNil)
(= (fam:sample-items (LCons $h $t) $i)
   (let* (($x (fam:sample $h $i))
          ($rest (fam:sample-items $t $i)))
     (LCons $x $rest)))
(= (fam:sample $x $i)
   (case $x
     (((with-argument fam:offer $data)
       (case (fam:offer $data $i)
         (((some $body) (offered $i (fam:sample $body $i))) ($bad $bad))))
      ($_ (if (== (get-metatype $x) Expression)
              (gslt:list-to-tuple (fam:sample-items (gslt:tuple-list $x) $i))
              $x)))))

(= (gslt:family-sample $file $name $query $i)
   (if (gslt:stage-search-natural $i)
       (fam:sample (gslt:read-family $file $name $query) $i)
       (gslt:refused "expected a natural family index" $i)))
