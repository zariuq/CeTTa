; Family NAME { label = value; ask question = listing, goal; }
; Names refer to earlier values. The grammar supplies the binders. No
; family expression is parsed as a host program. Constructors elaborate
; to the same data used by the diagram and proof checkers.
!(import! &self "tcalc_gslt_ind.metta")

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
(= (fam:node $file $name $args)
   (case ($name $args)
     ((("stage" ($theory)) (stage $file $theory))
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
               (cons-atom (str:string->symbol $head) $tail)
               (gslt:bad "expected a tuple of judgment arguments" $tail))
           (gslt:bad "expected a judgment name" $head)))
      (("next" ($n)) (if (gslt:stage-search-natural $n) (+ 1 $n)
                         (gslt:bad "expected a natural index" $n)))
      (("select" ($n $first $later))
       (if (gslt:stage-search-natural $n) (if (== $n 0) $first $later)
           (gslt:bad "expected a natural index" $n)))
      ($other (fam:record (str:string->symbol $name) $args)))))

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
      ("FTerm" (cons-atom (gslt:token (gslt:child $v 0))
                  (fam:values $file $env (gslt:items (gslt:child $v 1)))))
      ("FNode"
       (let* (($name (gslt:token (gslt:child (gslt:child $v 0) 0)))
              ($args (fam:values $file $env (gslt:items (gslt:child $v 1)))))
         (fam:node $file $name $args)))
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
                (none (with-argument fam:offer (Indexed $file $env $n $body))))))
           (gslt:bad "expected each" (gslt:token (gslt:child $v 0)))))
      ($other (gslt:bad "expected a family expression" $other)))))

; An indexed expression is a finite syntax tree with one natural input.
; Both the enumerator and the verifier instantiate it at the cited rank.
(= (fam:offer (Indexed $file $env $n $body) $i)
   (let $x (fam:value $file (LCons ($n $i) $env) $body)
     (case (gslt:bad-in $x)
       (((some $bad) $bad) (none (some $x))))))
(= (fam:offer $data $stage $i)
   (case (fam:offer $data $i)
     (((some $branches)
       (case (ind:fields branches $branches)
         (((Ok $entries) (gslt:lookup-type $entries $stage))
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
   (case $s (((with-argument fam:offer (Indexed $_ $_ $_ $_)) True) ($_ False))))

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
      ((supported $from $_ $to) (and (fam:map $from) (fam:map $to)))
      ((agree-at $from $_ $_ $to) (and (fam:map $from) (fam:map $to)))
      ((then-map $first $second) (and (fam:map $first) (fam:map $second)))
      ($_ False))))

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
                     (((Ok $_)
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
           (((LangDef:AuthoredParseAccepted $_ $_ $_ ($tree)) (fam:select $file $tree $name $query))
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
(= (fam:sample-items $xs $i)
   (if (== $xs ()) ()
       (let* ((($h $t) (decons-atom $xs))
              ($x (fam:sample $h $i))
              ($rest (fam:sample-items $t $i)))
         (cons-atom $x $rest))))
(= (fam:sample $x $i)
   (case $x
     (((with-argument fam:offer $data)
       (case (fam:offer $data $i)
         (((some $body) (offered $i (fam:sample $body $i))) ($bad $bad))))
      ($_ (if (== (get-metatype $x) Expression) (fam:sample-items $x $i) $x)))))

(= (gslt:family-sample $file $name $query $i)
   (if (gslt:stage-search-natural $i)
       (fam:sample (gslt:read-family $file $name $query) $i)
       (gslt:refused "expected a natural family index" $i)))
