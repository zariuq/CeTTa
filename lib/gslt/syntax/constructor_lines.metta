; ---- a constructor as a line of grammar ----
;   Send . Proc ::= Name "!" "(" Proc ")";      Lam . Term ::= "\\" x:Term "." ^x.Term;
; What is not between quotes is an argument, in the order of the text. It is called argument:0, argument:1 and so on, if it
; has no name. The name of a binder is no argument: x:Term is the place where it is written, and ^x.Term is an argument
; below it. ^x:Term.Term is one whose name is not written, and ^[].Term a term below no name, which waits. A constructor can
; list its arguments behind its name, Repl(X, F). Then this is their order, and one with a sort there, F(a:A), is not written
; at all.
;
;   part  (line:part NAME TYPE BINDERS), NAME also (line:unnamed I) for the I-th; BINDERS names or none, the outermost first,
;         line:waiting alone for a term that waits
;   text  the items of a notation (gslt:notation-items), but (line:says NAME) for a part and (line:binds X) for a binder
;   words (line:words ALGEBRA REPRESENTATION BARE CONTEXTS), CONTEXTS the numbers of parts, or all for each of them

; (Declared RULE BARE NOTATION CONTEXTS)
(= (line:declared $label $vars $listed $body)
   (let* (($type (gslt:type (gslt:child $body 0))) ($items (gslt:items (gslt:child $body 1)))
          ($words (if (== (gslt:label $body) "RBodyWords") (line:words-of (gslt:items (gslt:child $body 2)) LNil none bare LNil) (line:words none bare False LNil)))
          ((line:read $parts $text) (line:items $items (line:sorts $items (line:referred $items)) 0))
          ($all (line:in-order $listed $parts)) ($rule (line:rule $label $vars $type (line:fields $all) $words)))
     (case (gslt:bad-in ($all $words))
       (((some $bad) (Declared $bad False none LNil))
        (none
          (let (line:words $algebra $representation $bare $contexts) $words
            (Declared $rule $bare (some (line:places $all $text)) $contexts)))))))
(= (line:rule $label $vars $type $fields $words)
   (case $words
     (((line:words $algebra $representation $bare $contexts)
       (case ($vars $type)
         (((LNil (tbase $sort)) (grule $label $sort $fields $algebra $representation))
          ($family
           (if (== $algebra none)
               (let (Declared (grule $l $c $p $scheme $r) $b) (gslt:parameterized-constructor $label $vars (line:nothing) $type)
                 (grule $label $c $fields $scheme $representation))
               (gslt:bad "a collection with sort parameters has no laws of its own" $label))))))
      ($bad $bad))))
(= (line:nothing) (LbnfAstListV1 "[TermParam]" () LNil))

; The binders that a body names without a sort: they are written somewhere in the text.
(= (line:referred LNil) LNil)
(= (line:referred (LCons $item $items))
   (let $rest (line:referred $items)
     (case (gslt:label $item)
       (("RIBody" (line:referred-in (gslt:child $item 0) $rest))
        ("RINamed" (line:referred-in (gslt:child $item 1) $rest))
        ($other $rest)))))
(= (line:referred-in $scoped $names)
   (case (gslt:label $scoped)
     (("SWritten" (line:referred-below (gslt:child $scoped 1) (LCons (gslt:token (gslt:child $scoped 0)) $names)))
      ("SNameless" (line:referred-below (gslt:child $scoped 1) $names))
      ("SWaiting" $names)
      ($bound (line:referred-below (gslt:child $scoped 2) $names)))))
(= (line:referred-below $sort $names)
   (if (== (gslt:label $sort) "SDeeper") (line:referred-in (gslt:child $sort 0) $names) $names))
; Those of them that are written, with their sorts
(= (line:sorts LNil $names) LNil)
(= (line:sorts (LCons $item $items) $names)
   (let $rest (line:sorts $items $names)
     (if (== (gslt:label $item) "RIName")
         (let $x (gslt:token (gslt:child $item 0)) (if (gslt:member $x $names) (LCons ($x (gslt:type (gslt:child $item 1))) $rest) $rest))
         $rest)))

(= (line:items LNil $sorts $i) (line:read LNil LNil))
(= (line:items (LCons $item $items) $sorts $i)
   (let $label (gslt:label $item)
     (case $label
       (("RITerminal" (line:text (note:word (gslt:token (gslt:child $item 0))) (line:items $items $sorts $i)))
        ("RISep" (line:text (note:members (gslt:token (gslt:child $item 0))) (line:items $items $sorts $i)))
        ("RIDelim"
         (if (== (gslt:token (gslt:child $item 0)) "delim")
             (line:text (note:delimited (gslt:token (gslt:child $item 1)) (gslt:token (gslt:child $item 2))) (line:items $items $sorts $i))
             (line:with (gslt:bad "a line of a constructor has only sep and delim with words in brackets" (gslt:token (gslt:child $item 0)))
               (line:unnamed $i) (line:items $items $sorts (+ $i 1)))))
        ("RIName"
         (let $x (gslt:token (gslt:child $item 0))
           (if (== (gslt:lookup-type $sorts $x) none)
               (line:with (line:part $x (gslt:type (gslt:child $item 1)) LNil) $x (line:items $items $sorts (+ $i 1)))
               (line:text (line:binds $x) (line:items $items $sorts $i)))))
        ("RIFunction"
         (let $f (gslt:token (gslt:child $item 0)) (line:with (line:part $f (gslt:type (gslt:child $item 1)) LNil) $f (line:items $items $sorts (+ $i 1)))))
        ("RINamed"
         (let $y (gslt:token (gslt:child $item 0))
           (line:with (line:body $y (gslt:child $item 1) $sorts) $y (line:items $items $sorts (+ $i 1)))))
        ("RIBody"
         (line:with (line:body (line:unnamed $i) (gslt:child $item 0) $sorts) (line:unnamed $i) (line:items $items $sorts (+ $i 1))))
        ("RIList"
         (line:with (line:part (line:unnamed $i) (tcoll vec (tbase (gslt:token (gslt:child $item 0)))) LNil) (line:unnamed $i)
           (line:items $items $sorts (+ $i 1))))
        ($sort
         (line:with (line:part (line:unnamed $i) (gslt:type (gslt:child $item 0)) LNil) (line:unnamed $i) (line:items $items $sorts (+ $i 1))))))))
(= (line:text $item (line:read $parts $text)) (line:read $parts (LCons $item $text)))
(= (line:with $part $name (line:read $parts $text)) (line:read (LCons $part $parts) (LCons (line:says $name) $text)))

; A body below binders: its type is a function of them.
(= (line:body $name $scoped $sorts)
   (case (line:scoped $scoped $sorts)
     (((line:below $type $binders) (line:part $name $type $binders)) ($bad $bad))))
(= (line:scoped $scoped $sorts)
   (case (gslt:label $scoped)
     (("SWritten"
       (let $x (gslt:token (gslt:child $scoped 0))
         (case (gslt:lookup-type $sorts $x)
           (((some $type) (line:function (some $x) $type (line:scoped-sort (gslt:child $scoped 1) $sorts)))
            (none (gslt:bad "a body is below a name that the line does not write: write x:SORT where it stands, or ^x:SORT. here" $x))))))
      ("SNameless" (line:function none (gslt:type (gslt:child $scoped 0)) (line:scoped-sort (gslt:child $scoped 1) $sorts)))
      ("SWaiting" (line:below (gslt:type (gslt:child $scoped 0)) (LCons line:waiting LNil)))
      ("SBound" (line:function (some (gslt:token (gslt:child $scoped 0))) (gslt:type (gslt:child $scoped 1)) (line:scoped-sort (gslt:child $scoped 2) $sorts)))
      ("SMany" (line:function (some (gslt:token (gslt:child $scoped 0))) (tmulti (tbase (gslt:token (gslt:child $scoped 1)))) (line:scoped-sort (gslt:child $scoped 2) $sorts)))
      ($other (gslt:bad "a body form" $other)))))
(= (line:scoped-sort $sort $sorts)
   (if (== (gslt:label $sort) "SDeeper") (line:scoped (gslt:child $sort 0) $sorts) (line:below (gslt:type (gslt:child $sort 0)) LNil)))
(= (line:function $x $domain $below)
   (case $below
     (((line:below $waiting (LCons line:waiting $none)) (gslt:bad "a term that waits stands below no name" "^[]."))
      ((line:below $type $binders) (line:below (tarrow $domain $type) (LCons $x $binders))) ($bad $bad))))

; The arguments in their order: that of the text, or the one behind the name of the constructor
(= (line:in-order $listed $parts)
   (if (== $listed LNil) $parts
       (let* (($named (line:listed $listed $parts)) ($left (line:left $listed $parts)))
         (if (== $left LNil) $named (LCons (gslt:bad "a constructor lists its arguments, but not this one of the line" (gslt:at $left 0)) LNil)))))
(= (line:listed LNil $parts) LNil)
(= (line:listed (LCons $item $items) $parts)
   (let* (($name (gslt:token (gslt:child $item 0))) ($found (line:part-named $name $parts)) ($rest (line:listed $items $parts)))
     (LCons
       (case (gslt:label $item)
         (("RPName" (if (== $found none) (gslt:bad "a constructor lists an argument without a sort that its line does not write" $name) (gslt:get-or $found $name)))
          ("RPBody" (if (== $found none) (line:body $name (gslt:child $item 1) LNil) (gslt:bad "an argument has two sorts" $name)))
          ($sort (if (== $found none) (line:part $name (gslt:type (gslt:child $item 1)) LNil) (gslt:bad "an argument has two sorts" $name)))))
       $rest)))
(= (line:part-named $name LNil) none)
(= (line:part-named $name (LCons $part $parts))
   (case $part (((line:part $name $type $binders) (some $part)) ($other (line:part-named $name $parts)))))
(= (line:left $listed LNil) LNil)
(= (line:left $listed (LCons $part $parts))
   (let $rest (line:left $listed $parts)
     (case $part
       (((line:part $name $type $binders) (if (line:is-listed $name $listed) $rest (LCons (line:shown $name) $rest)))
        ($bad $rest)))))
(= (line:is-listed $name LNil) False)
(= (line:is-listed $name (LCons $item $items)) (if (== (Key $name) (Key (gslt:token (gslt:child $item 0)))) True (line:is-listed $name $items)))
(= (line:shown $name) (case $name (((line:unnamed $i) (format-args "argument:{}" ($i))) ($own $own))))

(= (line:fields $parts) (line:fields-from $parts))
(= (line:fields-from LNil) LNil)
(= (line:fields-from (LCons $part $parts))
   (LCons (case $part
            (((line:part $name $type LNil) (psimple (line:shown $name) $type))
             ((line:part $name3 $type3 (LCons line:waiting $none)) (pmulti LNil (line:shown $name3) $type3))
             ((line:part $name2 $type2 $binders) (line:binder-field $binders (line:shown $name2) $type2))
             ($bad $bad)))
          (line:fields-from $parts)))
; The first of several binders in turn gives its name, as in the longer form (gslt:binder-field).
(= (line:binder-field $binders $name $type)
   (if (> (gslt:telescope-depth $type) 0) (pabs (gslt:at $binders 0) $name $type) (pmulti (line:known $binders) $name $type)))
(= (line:known LNil) LNil)
(= (line:known (LCons $x $xs)) (let $rest (line:known $xs) (case $x (((some $name) (LCons $name $rest)) (none $rest)))))

; The text with the numbers of the arguments
(= (line:places $parts LNil) LNil)
(= (line:places $parts (LCons $item $items))
   (let $rest (line:places $parts $items)
     (case $item
       (((line:says $name)
         (let $place (note:field (line:number $name $parts 0))
           (case $rest
             (((LCons (note:members $separator) $more) (LCons (gslt:notation-members $place (note:fields $separator)) $more))
              ((LCons (note:delimited $open $close) $more2) (LCons (gslt:notation-members $place (note:delimited $open $close)) $more2))
              ($_ (LCons $place $rest))))))
        ((line:binds $x) (LCons (line:binder-place $x $parts 0) $rest))
        ($word (LCons $word $rest))))))
(= (line:number $name LNil $i) $i)
(= (line:number $name (LCons $part $parts) $i)
   (case $part (((line:part $name $type $binders) $i) ($other (line:number $name $parts (+ $i 1))))))
(= (line:binder-place $x LNil $i) (note:unknown $x))
(= (line:binder-place $x (LCons (line:part $name $type $binders) $parts) $i)
   (case (gslt:index-of (some $x) $binders 0) (((some $j) (note:binder $i $j)) (none (line:binder-place $x $parts (+ $i 1))))))

; ---- the words behind a line ----
;   ![flatten, unit "Nil", context]
(= (line:words-of LNil $laws $unit $representation $contexts)
   (let $marked (gslt:member "bare" $laws)
     (line:words (if (and (== $unit none) (or (== $laws LNil) (== $laws (LCons "bare" LNil)))) none (gslt:algebra (if (== $unit none) $laws (LCons "unit" $laws)) $unit))
                 $representation $marked (gslt:reverse $contexts))))
(= (line:words-of (LCons $word $words) $laws $unit $representation $contexts)
   (let $name (gslt:token (gslt:child $word 0))
     (case (gslt:label $word)
       (("RWrapped" (line:words-of $words $laws $unit wrapped $contexts))
        ("RPolicy" (line:words-of $words $laws $unit $representation $contexts))
        ("RUnit" (if (== $name "unit") (line:words-of $words $laws (some (gslt:token (gslt:child $word 1))) $representation $contexts) (line:no-word $name)))
        ("RPlaces" (if (== $name "context") (line:words-of $words $laws $unit $representation (LCons (parse (gslt:token (gslt:child $word 1))) $contexts))
                       (line:no-word $name)))
        ($plain
         (if (== $name "context") (line:words-of $words $laws $unit $representation (LCons all $contexts))
             (if (or (== $name "flatten") (== $name "bare")) (line:words-of $words (LCons $name $laws) $unit $representation $contexts)
                 (line:no-word $name))))))))
(= (line:no-word $name) (gslt:bad "a constructor has none of the words flatten, unit, bare, wrapped, rewrite, fold, oracle and context here" $name))

; ---- context: a step of a part is a step of the whole ----
; The rewrites that  App . Term ::= Term Term ![context];  stands for, as a theory would write them:
;   if s ~> t then (App s x) ~> (App t x);    if s ~> t then (App x s) ~> (App x t);
; Of a collection one member goes on, {s, ...rest}. A body goes on below its binder, where the bound name is a name like any
; other, so a language that does not compute below a binder numbers the other parts, context 1.
(= (line:arguments-of $rule) (case $rule (((grule $label $sort $fields $algebra $representation) $fields) ($bad LNil))))
(= (line:congruences $label LNil $fields) LNil)
(= (line:congruences $label (LCons $which $contexts) $fields)
   (let $rest (line:congruences $label $contexts $fields)
     (if (== (Key $which) (Key all)) (gslt:append (line:each-congruence $label $fields (gslt:length $fields) 1) $rest)
         (if (and (> $which 0) (<= $which (gslt:length $fields))) (LCons (line:congruence $label $fields $which) $rest)
             (LCons (gslt:bad "a context is a part that the constructor does not have" ($label $which)) $rest)))))
(= (line:each-congruence $label $fields $count $i)
   (if (> $i $count) LNil (let $more (line:each-congruence $label $fields $count (+ $i 1)) (LCons (line:congruence $label $fields $i) $more))))
(= (line:congruence $label $fields $i)
   (rewrite (format-args "{}:{}" ($label $i)) LNil (LCons (step (fvar "s") (fvar "t")) LNil)
     (line:around $label $fields $i "s") (line:around $label $fields $i "t") none))
(= (line:around $label $fields $i $x)
   (case $fields
     (((LCons (psimple $name (tcoll $kind $element)) LNil) (coll $kind (LCons (fvar $x) LNil) (some "rest")))
      ($several (apply $label (line:filled $fields 1 $i $x))))))
(= (line:filled LNil $k $i $x) LNil)
(= (line:filled (LCons $field $fields) $k $i $x)
   (let $rest (line:filled $fields (+ $k 1) $i $x)
     (LCons (if (== $k $i) (line:stands-for $field $x) (fvar (format-args "x{}" ($k)))) $rest)))
(= (line:stands-for $field $x)
   (case $field
     (((pabs $binder $name $type) (line:under (gslt:telescope-depth $type) (fvar $x)))
      ((psimple $name2 (tcoll $kind $element)) (coll $kind (LCons (fvar $x) LNil) (some "rest")))
      ($plain (fvar $x)))))
(= (line:under $depth $body) (if (== $depth 0) $body (let $inner (line:under (- $depth 1) $body) (lambda none $inner))))
