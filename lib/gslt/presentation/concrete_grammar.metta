; ---- the notation of a page as a grammar ----
; The notation lines of a theory are its grammar. An operator is one way to
; write a constructor: words, and between them operands of known sorts. A text
; is read in two steps, as Haskell reads its operators: the grammar of this file
; reads words, brackets and separators and leaves the operators of one level of
; brackets in a row, and concrete_terms.metta then gives each operator its
; operands by the sorts and by the priorities line.
;
;   operator  (note:operator LABEL ORIGIN RESULT PARAMS SLOTS), PARAMS the sorts of the arguments, LABEL
;             the constructor's, or group for brackets, (note:literal KIND) for a collection written out
;             and (note:instance LABEL) for a constructor with its sorts, LABEL[SORTS](a, b)
;   slot      (note:word W) (note:operand SORT TARGET), (note:argument SORT TARGET) one that ends at a comma,
;             (note:members SORT SEPARATOR TARGET), at least one of them (note:several SORT SEPARATOR TARGET), at the
;             end of the operator (note:listed SORT SEPARATOR TARGET), (note:wrapped SORT OPEN CLOSE TARGET) each
;             between two words, absent for a list without members at the end, (note:other CATEGORY) for what is no
;             term, the sorts of an instance or the label of a tree
;   target    (note:arg I) the I-th argument, (note:body I) its body where the notation writes its binders,
;             (note:bind I J) its J-th binder, (note:items I) members of a collection written in a row, and
;             (note:member I SEPARATOR) the one that begins it, SEPARATOR if this is a list at the beginning, else ""
;   sort      a name, any for a sort variable, (note:name D) for a binder over D, (note:fun D C), (note:many D C)
;             with a list of binders, (coll KIND S)
;   injection (note:injection LABEL FROM TO PARAMS TARGET), a constructor whose notation has no word

(= (concrete:sort $vars $t)
   (case $t
     (((tbase $n) (concrete:sort-name $vars $n))
      ((tfamily $f $args) $f)
      ((tcoll $k $e) (coll $k (concrete:sort $vars $e)))
      ((tarrow (tmulti $m) $r) (note:many (concrete:sort $vars $m) (concrete:sort $vars $r)))
      ((tarrow $d $c) (note:fun (concrete:sort $vars $d) (concrete:sort $vars $c)))
      ((tpi $x $dom $cod) (note:fun (concrete:sort $vars $dom) (concrete:sort $vars $cod)))
      ($other any))))
(= (concrete:sort-name $vars $n)
   (case $n
     (((apply $f $args) $f) ((fvar $x) any) ((bvar $i) any)
      ($name (if (gslt:member $name $vars) any $name)))))
(= (concrete:codomain $s) (case $s (((note:fun $d $c) $c) ((note:many $m $r) $r) ($plain $plain))))
(= (concrete:domain $s) (case $s (((note:fun $d $c) $d) ((note:many $m $r) $m) ($plain any))))
(= (concrete:element $s) (case $s (((coll $k $e) $e) ($plain any))))

; ---- the operators of a constructor ----
(= (concrete:split-word $w $rest)
   (gslt:append (concrete:word-slots (gslt:tuple-list (str:split-whitespace $w))) $rest))
(= (concrete:word-slots LNil) LNil)
(= (concrete:word-slots (LCons $w $ws))
   (let $rest (concrete:word-slots $ws)
     (if (> (str:byte-length $w) 1)
         (let $points (str:codepoint-values $w)
           (if (concrete:only-brackets $points) (gslt:append (concrete:bracket-words $points) $rest) (LCons (note:word $w) $rest)))
         (LCons (note:word $w) $rest))))
; A word of brackets alone, "))", is as many words: a longer word would take the brackets of "A"("B"()).
(= (concrete:only-brackets $points)
   (if (== (size-atom $points) 0) True
       (let* (($p (car-atom $points)) ($ps (cdr-atom $points)))
         (if (gslt:member $p (LCons 40 (LCons 41 (LCons 91 (LCons 93 (LCons 123 (LCons 125 LNil)))))))
             (concrete:only-brackets $ps) False))))
(= (concrete:bracket-words $points)
   (if (== (size-atom $points) 0) LNil
       (let* (($p (car-atom $points)) ($ps (cdr-atom $points)) ($word (str:from-codepoints ($p))))
         (LCons (note:word $word) (concrete:bracket-words $ps)))))
(= (concrete:binds $i LNil) False)
(= (concrete:binds $i (LCons $item $items))
   (case $item (((note:binder $n $j) (if (== $n $i) True (concrete:binds $i $items))) ($other (concrete:binds $i $items)))))
(= (concrete:slots $sorts $all LNil) LNil)
(= (concrete:slots $sorts $all (LCons $item $items))
   (let $rest (concrete:slots $sorts $all $items)
     (case $item
       (((note:word $w) (concrete:split-word $w $rest))
        ((note:field $i) (if (concrete:binds $i $all)
                        (LCons (note:operand (concrete:codomain (gslt:at $sorts $i)) (note:body $i)) $rest)
                        (LCons (note:operand (gslt:at $sorts $i) (note:arg $i)) $rest)))
        ((note:binder $n $j) (LCons (note:operand (note:name (concrete:domain (gslt:at $sorts $n))) (note:bind $n $j)) $rest))
        ((note:fields $m $separator) (LCons (note:members (concrete:element (gslt:at $sorts $m)) $separator (note:arg $m)) $rest))
        ((note:delimited $k $open $close) (LCons (note:wrapped (concrete:element (gslt:at $sorts $k)) $open $close (note:arg $k)) $rest))
        ($unknown (LCons $unknown $rest))))))

; A row of members at an end of a notation is written out: no member, or a
; first one and the others. Members of the operator's own sort that stand
; alone are an operator between two of them, p | q | r.
(= (concrete:item-target $target $separator) (case $target (((note:arg $i) (note:member $i $separator)) ($t $t))))
(= (concrete:items-target $target) (case $target (((note:arg $i) (note:items $i)) ($t $t))))
(= (concrete:separated $separator $rest) (if (== $separator "") $rest (LCons (note:word $separator) $rest)))
(= (concrete:forms $result $slots) (concrete:written-forms $result (concrete:wrapped-forms $slots)))
(= (concrete:written-forms $result LNil) LNil)
(= (concrete:written-forms $result (LCons $slots $more))
   (gslt:append (concrete:written-form $result $slots) (concrete:written-forms $result $more)))
; Members that each stand between two words can be written as nothing at all, so
; they are written out everywhere.
(= (concrete:wrapped-forms LNil) (LCons LNil LNil))
(= (concrete:wrapped-forms (LCons $slot $slots))
   (let $rests (concrete:wrapped-forms $slots)
     (case $slot
       (((note:wrapped $s $open $close $target)
         (gslt:append $rests
           (concrete:each-after
             (LCons (note:word $open) (LCons (note:operand $s (concrete:item-target $target ""))
               (LCons (note:word $close) (LCons (note:wrapped $s $open $close (concrete:items-target $target)) LNil)))) $rests)))
        ($other (concrete:each-after (LCons $slot LNil) $rests))))))
(= (concrete:written-form $result $slots)
   (case $slots
     (((LCons (note:members $s $separator $target) LNil)
       (if (== (Key $s) (Key $result))
           (LCons (LCons (note:operand $s (concrete:item-target $target ""))
                    (concrete:separated $separator (LCons (note:operand $s (concrete:items-target $target)) LNil))) LNil)
           (concrete:first-forms (concrete:last-forms $slots))))
      ($plain (concrete:first-forms (concrete:last-forms $plain))))))
(= (concrete:first-forms LNil) LNil)
(= (concrete:first-forms (LCons $form $forms)) (gslt:append (concrete:first-forms-of $form) (concrete:first-forms $forms)))
(= (concrete:first-forms-of $form)
   (case $form
     (((LCons (note:members $s $separator $target) $rest)
       (gslt:append (concrete:first-forms-of $rest) (concrete:begun-with-members $s $separator $target $rest)))
      ((LCons (note:several $s2 $separator2 $target2) $rest2) (concrete:begun-with-members $s2 $separator2 $target2 $rest2))
      ((LCons (note:listed $s3 $separator3 $target3) $rest3) (concrete:begun-with-members $s3 $separator3 $target3 $rest3))
      ($other (LCons $other LNil)))))
(= (concrete:begun-with-members $s $separator $target $rest)
   (let $first (note:operand $s (concrete:item-target $target $separator))
     (LCons (LCons $first $rest)
       (LCons (LCons $first (concrete:separated $separator (LCons (concrete:some-members $s $separator (concrete:items-target $target) $rest) $rest))) LNil))))
; At least one member, with REST behind the list: at the end of the operator no word closes it.
(= (concrete:some-members $s $separator $target $rest)
   (if (if (== $separator "") False (concrete:is-end $rest)) (note:listed $s $separator $target) (note:several $s $separator $target)))
(= (concrete:each-after $start LNil) LNil)
(= (concrete:each-after $start (LCons $rest $rests))
   (LCons (gslt:append $start $rest) (concrete:each-after $start $rests)))
; Without members the slot is absent: what stands before it is read as with members.
(= (concrete:last-forms LNil) (LCons LNil LNil))
(= (concrete:last-forms (LCons $slot $slots)) (concrete:last-forms-of $slot (concrete:last-forms $slots)))
(= (concrete:last-forms-of $slot LNil) LNil)
(= (concrete:last-forms-of $slot (LCons $form $forms))
   (let $rest (concrete:last-forms-of $slot $forms)
     (if (concrete:is-end $form)
         (case $slot
           (((note:members $s $separator $target)
             (LCons (LCons (concrete:some-members $s $separator $target $form) $form) (LCons (LCons absent LNil) $rest)))
            ((note:word $w) (LCons (LCons $slot LNil) $rest))
            ((note:wrapped $s2 $open $close $target2) (LCons (LCons $slot LNil) $rest))
            ($operand (LCons (LCons $slot $form) $rest))))
         (LCons (LCons $slot $form) $rest))))

; What a constructor writes, by the page or as LABEL(a, b) where the page says
; nothing. Its tree "LABEL"(a, b) is always available. A label between guillemets is one
; word with its bracket, because a variable can have the same name.
(= (concrete:call $label $sorts)
   (let* (($text (concrete:name-text $label)) ($operands (concrete:call-operands 0 $sorts)))
     (if (== $text $label) (LCons (note:word $text) (LCons (note:word "(") $operands))
         (LCons (note:word (str:concat $text "(")) $operands))))
(= (concrete:call-operands $i LNil) (LCons (note:word ")") LNil))
(= (concrete:call-operands $i (LCons $s $ss))
   (let $rest (concrete:call-operands (+ $i 1) $ss)
     (LCons (note:argument $s (note:arg $i)) (if (== $ss LNil) $rest (LCons (note:word ",") $rest)))))

; (note:operators OPERATORS INJECTIONS MISSING) of a list of constructors
(= (concrete:scheme-variables $algebra)
   (case $algebra (((scheme $vars $result) $vars) ($other LNil))))
(= (concrete:param-sorts $vars LNil) LNil)
(= (concrete:param-sorts $vars (LCons $p $ps))
   (LCons (case (gslt:parameter-type $p) (((some $type) (concrete:sort $vars $type)) (none any))) (concrete:param-sorts $vars $ps)))
(= (concrete:result-sort $category $algebra)
   (case $algebra
     (((scheme $vars $type) (concrete:sort $vars $type))
      ($other $category))))
(= (concrete:covers $slots LNil $i) True)
(= (concrete:covers $slots (LCons $s $ss) $i)
   (if (concrete:has-target $slots $i) (concrete:covers $slots $ss (+ $i 1)) False))
(= (concrete:has-target LNil $i) False)
(= (concrete:has-target (LCons $slot $slots) $i)
   (if (== (concrete:target-of $slot) $i) True (concrete:has-target $slots $i)))
(= (concrete:target-of $slot)
   (case $slot
     (((note:operand $s $t) (concrete:target-index $t))
      ((note:argument $s1 $t1) (concrete:target-index $t1))
      ((note:members $s2 $sep $t2) (concrete:target-index $t2))
      ((note:several $s3 $sep3 $t3) (concrete:target-index $t3))
      ((note:listed $s5 $sep5 $t5) (concrete:target-index $t5))
      ((note:wrapped $s4 $open $close $t4) (concrete:target-index $t4))
      ($other -1))))
(= (concrete:target-index $target)
   (case $target (((note:arg $i) $i) ((note:body $b) $b) ((note:member $m $separator) $m) ((note:items $n) $n) ($bind -1))))
(= (concrete:known LNil) True)
(= (concrete:known (LCons $slot $slots)) (case $slot (((note:unknown $name) False) ($ok (concrete:known $slots)))))

(= (concrete:write-all LNil $notations $ops $injections $missing) (note:operators $ops $injections $missing))
(= (concrete:write-all (LCons $entry $entries) $notations $ops $injections $missing)
   (case $entry
     (((note:constructor $origin (grule $label $category $params $algebra $repr))
       (let* (($vars (concrete:scheme-variables $algebra))
              ($sorts (concrete:param-sorts $vars $params))
              ($result (concrete:result-sort $category $algebra))
              ($found (gslt:str-map-get $notations (gslt:written $origin)))
              ($slots (case $found (((LCons $items $_) (concrete:slots $sorts $items $items)) ($none LNil)))))
         (if (or (== $slots LNil) (not (and (concrete:known $slots) (concrete:covers $slots $sorts 0))))
             (concrete:write-all $entries $notations
               (if (== $sorts LNil) $ops
                   (LCons (note:operator $label $origin $result $sorts (concrete:call $label $sorts)) $ops))
               $injections (if (== $sorts LNil) $missing (LCons $label $missing)))
             (case (concrete:divide $label $origin $result $sorts (concrete:forms $result $slots) LNil LNil)
               (((note:divided $new $silent)
                 (concrete:write-all $entries $notations (gslt:append $new $ops)
                   (gslt:append $silent $injections) $missing)))))))
      ($bad (concrete:write-all $entries $notations $ops $injections $missing)))))
(= (concrete:divide $label $origin $result $sorts LNil $ops $silent) (note:divided (gslt:reverse $ops) $silent))
(= (concrete:divide $label $origin $result $sorts (LCons $slots $more) $ops $silent)
   (case $slots
     ((LNil (concrete:divide $label $origin $result $sorts $more $ops $silent))
      ((LCons absent LNil) (concrete:divide $label $origin $result $sorts $more $ops $silent))
      ((LCons (note:operand $s $target) LNil)
       (concrete:divide $label $origin $result $sorts $more $ops (LCons (note:injection $label $s $result $sorts $target) $silent)))
      ((LCons (note:operand $s2 $target2) (LCons absent LNil))
       (concrete:divide $label $origin $result $sorts $more $ops (LCons (note:injection $label $s2 $result $sorts $target2) $silent)))
      ($_ (concrete:divide $label $origin $result $sorts $more
            (LCons (note:operator $label $origin $result $sorts $slots) $ops) $silent)))))

; ---- lists of two constructors ----
;   lists "(" Cons Nil ")";
; (a b c) is Cons a (Cons b (Cons c Nil)), and (a b ...cs) ends with cs. This is an operator with a list of its own between
; its brackets, (coll list E), E the sort of the members. Its label (note:list-of CONS EMPTY) says how the members are put
; together (concrete:chained), EMPTY the term for Nil at the sort of a list. Around this term stands note:some if Nil is
; written with the same brackets, so that a list has a member, and note:rows if a member can begin with a sign.
(= (concrete:side-by-side LNil $sort) False)
(= (concrete:side-by-side (LCons (note:operator $label $origin $result $params $slots) $ops) $sort)
   (if (and (concrete:same-sort $result $sort) (concrete:has-direct $slots)) True (concrete:side-by-side $ops $sort)))
(= (concrete:listings $all $ops LNil $injections) LNil)
(= (concrete:listings $all $ops (LCons ($origin $notation) $written) $injections)
   (let $rest (concrete:listings $all $ops $written $injections)
     (case $notation
       (((note:lists $open $cons $nil $separator $close)
         (case (note:pair (concrete:of-origin $all $cons) (concrete:of-origin $all $nil))
           (((note:pair (grule $label $category (LCons $head (LCons $tail LNil)) $algebra $r) (grule $end $category2 LNil $algebra2 $r2))
             (let* (($vars (concrete:scheme-variables $algebra)) ((LCons $member (LCons $others LNil)) (concrete:param-sorts $vars (LCons $head (LCons $tail LNil))))
                    ($list (concrete:result-sort $category $algebra)))
               (case (if (concrete:same-sort $others $list) (concrete:ways $injections $injections $list (concrete:result-sort $category2 $algebra2) LNil) LNil)
                 (((LCons $way $_)
                   (let* (($slots (concrete:split-word $open (LCons (note:members $member (gslt:get-or $separator "") (note:arg 0)) (concrete:split-word $close LNil))))
                          ($term (concrete:inject $way (apply $end LNil)))
                          ($nothing (if (concrete:writes $ops $end (str:concat $open $close)) (note:some $term) $term))
                          ($empty (if (concrete:side-by-side $ops $list) $nothing (note:rows $nothing)))
                          ((note:divided $new $silent)
                           (concrete:divide (note:list-of $label $empty) $cons $list (LCons (coll list $member) LNil) (concrete:forms $list $slots) LNil LNil)))
                     (gslt:append $new $rest)))
                  ($none $rest)))))
            ($others2 $rest))))
        ($items $rest)))))
; Whether the constructor LABEL is written with these words and nothing else
(= (concrete:writes LNil $label $text) False)
(= (concrete:writes (LCons (note:operator $own $origin $result $params $slots) $ops) $label $text)
   (if (if (== $own $label) (== (concrete:in-words $slots) $text) False) True (concrete:writes $ops $label $text)))
(= (concrete:in-words LNil) "")
(= (concrete:in-words (LCons $slot $slots))
   (case $slot (((note:word $w) (case (concrete:in-words $slots) ((none none) ($text (str:concat $w $text))))) ($place none))))
(= (concrete:of-origin LNil $origin) none)
(= (concrete:of-origin (LCons $entry $entries) $origin)
   (case $entry (((note:constructor $o $rule) (if (== $o $origin) $rule (concrete:of-origin $entries $origin))) ($bad (concrete:of-origin $entries $origin)))))

; A name is written as it is if the reader takes it for a name, and between
; guillemets otherwise.
(= (concrete:name-text $name)
   (if (gslt:identifier $name) $name (str:concat "«" (str:concat $name "»"))))

; ---- which sorts meet in a row of operators ----
; A row that has to become a term of one sort begins with an operator of this
; sort, or of the sort of a first operand, and so on. A last operand belongs to
; the row only if something of its own sort can take what stands on its left:
; in  not p /\ q  the end of p is found by the order of not and /\, in  s n  the
; operand is read by itself.
(= (concrete:open-sort $s)
   (case $s (((note:fun $d $c) (concrete:open-sort $c)) ((note:many $m $r) (concrete:open-sort $r)) ($plain $plain))))
; Where a binder can stand: at a function, and at a sort variable, which can be one.
(= (concrete:form-of $s)
   (case $s (((note:fun $d $c) body) ((note:many $m $r) body) (any body) ($plain expr))))
(= (concrete:first-sort $slots)
   (case $slots (((LCons (note:operand $s $t) $_) (some (concrete:open-sort $s))) ($other none))))
(= (concrete:last-written $slots)
   (case $slots
     (((LCons $slot LNil) $slot)
      ((LCons $slot2 (LCons absent LNil)) $slot2)
      ((LCons $slot3 $more) (concrete:last-written $more))
      ($empty none))))
(= (concrete:last-sort $slots)
   (case (concrete:last-written $slots)
     (((note:operand $s $t) (some (concrete:open-sort $s)))
      ((note:several $s2 $separator $t2) (some (concrete:open-sort $s2)))
      ((note:listed $s3 $separator3 $t3) (some (concrete:open-sort $s3))) ($other none))))
; The body of an operand x. body shares the row too (inner), but no operator outside meets it: x. stands
; before it, and it takes all that follows. A constructor without a word can stand for x. body, too (under).
(= (concrete:first-side $slots)
   (case $slots (((LCons $slot $_) (concrete:side first (concrete:slot-sort $slot))) ($empty first))))
(= (concrete:last-side $slots) (concrete:side last (concrete:slot-sort (concrete:last-written $slots))))
(= (concrete:side $side $s)
   (if (concrete:is-function $s) (if (== $side silent) under inner) $side))
(= (concrete:is-function $s) (case $s (((note:fun $d $c) True) ((note:many $m $r) True) ($plain False))))
(= (concrete:edge $side $from $to $rest)
   (case $to (((some $s) (LCons (note:edge $side $from $s) $rest)) (none $rest))))
(= (concrete:edges LNil $edges) $edges)
(= (concrete:edges (LCons $op $ops) $edges)
   (case $op
     (((note:operator $label $origin $result $params $slots)
       (let $from (concrete:open-sort $result)
         (concrete:edges $ops
           (concrete:edge (concrete:first-side $slots) $from (concrete:first-sort $slots)
             (concrete:edge last $from (concrete:last-sort $slots) (concrete:list-edge $from (concrete:last-written $slots) $edges))))))
      ((note:injection $label2 $s $to $params2 $target)
       (concrete:edges $ops (LCons (note:edge (concrete:side silent $s) (concrete:open-sort $to) (concrete:open-sort $s)) $edges))))))
; Behind a list that no word closes a row can go on with its separator (list).
(= (concrete:list-edge $from $slot $edges)
   (case $slot (((note:listed $s $separator $t) (LCons (note:edge list $from (concrete:open-sort $s)) $edges)) ($other $edges))))
(= (concrete:all-distinct $list) (gslt:tuple-list (gslt:distinct (gslt:list-to-tuple $list))))
; The edges of some sides as a map from a sort to the sorts it leads to
(= (concrete:keyed-edges $sides LNil) LNil)
(= (concrete:keyed-edges $sides (LCons (note:edge $side $from $to) $edges))
   (let $rest (concrete:keyed-edges $sides $edges)
     (if (gslt:member $side $sides) (LCons ((gslt:written $from) $to) $rest) $rest)))
(= (concrete:edge-map $sides $edges) (gslt:str-map-build (concrete:keyed-edges $sides $edges)))
; An operator whose result is a sort variable belongs to every sort.
(= (concrete:of-sort $map $s)
   (gslt:append (gslt:str-map-get $map (gslt:written $s)) (gslt:str-map-get $map "any")))
(= (concrete:reach $map LNil $seen) $seen)
(= (concrete:reach $map (LCons $s $todo) $seen)
   (if (gslt:member $s $seen) (concrete:reach $map $todo $seen)
       (concrete:reach $map (gslt:append (concrete:of-sort $map $s) $todo) (LCons $s $seen))))
(= (concrete:taking-left LNil) LNil)
(= (concrete:taking-left (LCons (note:edge $side $from $to) $edges))
   (let $rest (concrete:taking-left $edges) (if (gslt:member $side (LCons first (LCons inner (LCons list LNil)))) (LCons $from $rest) $rest)))
; The sorts whose rows hold an operator that takes what stands on its left, or a list that goes on there
(= (concrete:going-on $map $takers LNil) LNil)
(= (concrete:going-on $map $takers (LCons $s $sorts))
   (let $rest (concrete:going-on $map $takers $sorts)
     (if (concrete:goes-on (concrete:reach $map (LCons $s LNil) LNil) $takers) (LCons $s $rest) $rest)))
(= (concrete:goes-on $reached $takers)
   (if (== $takers LNil) False
       (or (gslt:member any $takers) (or (gslt:member any $reached) (gslt:any-member $reached $takers)))))
(= (concrete:not-last LNil) LNil)
(= (concrete:not-last (LCons (note:edge $side $from $to) $edges))
   (let $rest (concrete:not-last $edges) (if (== $side last) $rest (LCons (note:edge $side $from $to) $rest))))

; A set of sorts is (note:set KEY MEMBERS), its key the codes of its members in order.
; A code is a number in letters, its first digit a capital.
(= (concrete:code $n)
   (let* (($digits (str:codepoint-values (gslt:written $n)))
          ($first (car-atom $digits)) ($capital (+ $first 17))
          ($others (cdr-atom $digits)) ($small (concrete:small-letters $others)) ($letters (cons-atom $capital $small)))
     (str:from-codepoints $letters)))
(= (concrete:small-letters $digits)
   (if (== (size-atom $digits) 0) ()
       (let* (($d (car-atom $digits)) ($letter (+ $d 49)) ($ds (cdr-atom $digits)) ($rest (concrete:small-letters $ds)))
         (cons-atom $letter $rest))))
(= (concrete:codes $points)
   (if (== (size-atom $points) 0) ""
       (let* (($p (car-atom $points)) ($ps (cdr-atom $points)))
         (str:concat (concrete:code $p) (concrete:codes $ps)))))
(= (concrete:word-code $word) (concrete:codes (str:codepoint-values $word)))
(= (concrete:words-code $prefix LNil) "")
(= (concrete:words-code $prefix (LCons $word $words))
   (gslt:formatted "{}{}{}" ($prefix (concrete:word-code $word) (concrete:words-code $prefix $words))))
(= (concrete:numbered LNil $i) LNil)
(= (concrete:numbered (LCons $s $sorts) $i) (LCons (note:code $s (concrete:code $i)) (concrete:numbered $sorts (+ $i 1))))
(= (concrete:select $sorts $wanted)
   (let $all (gslt:member any $wanted) (concrete:selected $sorts $wanted $all "" LNil)))
(= (concrete:selected LNil $wanted $all $key $members) (note:set $key (gslt:reverse $members)))
(= (concrete:selected (LCons (note:code $s $code) $sorts) $wanted $all $key $members)
   (if (if (and $all (not (concrete:is-judged $s))) True (gslt:member $s $wanted))
       (concrete:selected $sorts $wanted $all (str:concat $key $code) (LCons $s $members))
       (concrete:selected $sorts $wanted $all $key $members)))
; What no term is: a judgment, and what is asked after not, a judgment without its outputs
(= (concrete:is-judged $s) (or (== (Key $s) (Key judgment)) (== (Key $s) (Key asked))))
(= (concrete:set-key (note:set $key $members)) $key)
(= (concrete:set-members (note:set $key $members)) $members)
(= (concrete:sets $sorts $map LNil) LNil)
(= (concrete:sets $sorts $map (LCons (note:code $s $code) $more))
   (LCons (note:leads $s (concrete:select $sorts (concrete:reach $map (LCons $s LNil) LNil)))
     (concrete:sets $sorts $map $more)))
; For every sort, and for a sort variable, the set of sorts it leads to: (note:leads SORT SET) for each, and as a map
(= (concrete:set-list $sorts $map) (LCons (note:leads any (concrete:select $sorts (LCons any LNil))) (concrete:sets $sorts $map $sorts)))
(= (concrete:set-map $sets) (gslt:str-map-build (concrete:keyed-sets $sets)))
(= (concrete:keyed-sets LNil) LNil)
(= (concrete:keyed-sets (LCons (note:leads $s $set) $sets)) (LCons ((gslt:written $s) $set) (concrete:keyed-sets $sets)))
(= (concrete:set-for $map $s)
   (let (LCons $set $_) (gslt:str-map-get $map (gslt:written $s)) $set))

; ---- the operators of a page, ready for the grammar ----
; An operator ends shut (with a word), ended (with an operand that is read by
; itself), open (with one that shares its row), or (note:lists SEPARATOR) (with a list whose
; members are closed pieces). It is entered by the sort of its result as (note:entry SLOTS
; OPERATOR ENDING), behind its first operand if it begins with one.
; Operators that begin alike are read together, so an operand is read in the same way for all:
; by itself only if none of their sorts goes on, and as one closed piece only if
; every one of them has another operand right after it. (note:going SORTS SHARED FREE BINDING) tells this:
; the sorts that go on after an operand; how operators begin up to an operand of such a sort,
; and up to one that has a word or nothing after it; and the sorts of terms that can begin with a binder.
; No word tells where a list at the end of an open operator is over: its members stand in the
; row around, and there its separator is an operator, too, with the label (note:separator WORD).
; ENV is (note:env SORTS ROWS ATOMS ENDS BEFORE AFTER STOPS GOING): for every sort the sorts
; that meet in its row, those of one closed operand, and those that can stand at the
; right end of a term; the entries of both kinds; what a row can say of separators
; (concrete:stopping). The reader gets (note:meet GOING BEGINS ENDS LEADING), with the sorts
; a term of every sort can begin and end with, (note:leads SORT SET) for each, and the
; separators of the lists at the beginning of an operator.
(= (concrete:kinds LNil $kinds) $kinds)
(= (concrete:kinds (LCons $slot $slots) $kinds)
   (if (== $slot absent) $kinds (concrete:kinds $slots (LCons (concrete:slot-kind $slot) $kinds))))
(= (concrete:kinds-key $slots) (gslt:written (concrete:kinds $slots LNil)))
(= (concrete:begun $sorts LNil $shared $free) (note:begun $shared $free))
(= (concrete:begun $sorts (LCons (note:operator $label $origin $result $params $slots) $ops) $shared $free)
   (let (note:begun $now-shared $now-free) (concrete:begun-by $sorts $slots LNil $shared $free)
     (concrete:begun $sorts $ops $now-shared $now-free)))
(= (concrete:begun-by $sorts LNil $kinds $shared $free) (note:begun $shared $free))
(= (concrete:begun-by $sorts (LCons $slot $slots) $kinds $shared $free)
   (let $now (LCons (concrete:slot-kind $slot) $kinds)
     (case (concrete:last-sort (LCons $slot LNil))
       (((some $s)
         (let* (($key (gslt:written $now)) ($behind (concrete:separator-kinds $slot)))
           (concrete:begun-by $sorts $slots $now
             (concrete:keyed-by $behind shared (if (or (not (== $behind LNil)) (gslt:member $s $sorts)) (LCons ($key shared) $shared) $shared))
             (concrete:keyed-by $behind free (if (concrete:followed-directly (LCons $slot $slots)) $free (LCons ($key free) $free))))))
        ($none (concrete:begun-by $sorts $slots $now $shared $free))))))
; How the separator of a list that no word closes goes on, as an operator between two members
(= (concrete:separator-kinds $slot)
   (case $slot
     (((note:listed $s $separator $t) (LCons (gslt:written (LCons operand (LCons (note:word $separator) (LCons operand LNil)))) LNil))
      ($other LNil))))
(= (concrete:keyed-by LNil $value $rest) $rest)
(= (concrete:keyed-by (LCons $x $xs) $value $rest) (LCons ($x $value) (concrete:keyed-by $xs $value $rest)))
(= (concrete:holds $map $key) (not (== (gslt:str-map-get $map $key) LNil)))
(= (concrete:binding-sorts LNil) LNil)
(= (concrete:binding-sorts (LCons $op $ops))
   (let $rest (concrete:binding-sorts $ops)
     (case $op
       (((note:operator $label $origin $result $params (LCons (note:operand $s $t) $_))
         (if (== (concrete:form-of $s) body) (LCons (concrete:open-sort $result) $rest) $rest))
        ((note:injection $label2 $from $to $params2 $target)
         (if (== (concrete:form-of $from) body) (LCons (concrete:open-sort $to) $rest) $rest))
        ($other $rest)))))
(= (concrete:going $sorts $ops $injections)
   (let* (($brackets (concrete:kinds-key (LCons (note:word "(") (LCons (note:operand any (note:arg 0)) LNil))))
          ((note:begun $shared $free) (concrete:begun $sorts $ops (LCons ($brackets shared) LNil) (LCons ($brackets free) LNil))))
     (note:going $sorts (gslt:str-map-build $shared) (gslt:str-map-build $free)
       (concrete:all-distinct (concrete:binding-sorts (gslt:append $injections $ops))))))
(= (concrete:ending (note:going $sorts $shared $free $binding) $slots)
   (let $last (concrete:last-written $slots)
     (case (concrete:last-sort (LCons $last LNil))
       ((none shut)
        ((some $s)
         (let $key (concrete:kinds-key $slots)
           (if (if (concrete:holds $shared $key) (concrete:holds $free $key) False) open
               (case $last (((note:listed $s2 $separator $t) (note:lists $separator)) ((note:several $s3 $separator3 $t3) (note:lists $separator3))
                            ($operand ended))))))))))
; (note:entered BEFORE AFTER LAST), LAST the edges to the last operands that share the row.
(= (concrete:enter LNil $going $before $after $last) (note:entered $before $after $last))
(= (concrete:enter (LCons (note:operator $label $origin $result $params $slots) $ops) $going $before $after $last)
   (let* (($op (note:operator $label $origin $result $params $slots)) ($ending (concrete:ending $going $slots))
          ($sort (concrete:open-sort $result)) ($key (gslt:written $sort))
          ($lasts (if (== $ending open) (concrete:edge (concrete:last-side $slots) $sort (concrete:last-sort $slots) $last) $last))
          ($behind (if (== $ending open) (concrete:with-separator $key $sort (concrete:last-written $slots) $after) $after)))
     (case $slots
       (((LCons (note:operand $s $t) $rest)
         (concrete:enter $ops $going $before (LCons ($key (note:entry $rest $op $ending)) $behind) $lasts))
        ($_ (concrete:enter $ops $going (LCons ($key (note:entry $slots $op $ending)) $before) $behind $lasts))))))
(= (concrete:with-separator $key $result $slot $after)
   (case $slot
     (((note:listed $s $separator $t)
       (let $rest (LCons (note:word $separator) (LCons (note:operand $s (note:arg 1)) LNil))
         (LCons ($key (note:entry $rest (note:operator (note:separator $separator) none $result LNil (LCons (note:operand $s (note:arg 0)) $rest)) open)) $after)))
      ($other $after))))
(= (concrete:is-separator (note:operator $label $origin $result $params $slots)) (case $label (((note:separator $w) True) ($other False))))
(= (concrete:separators LNil $words) $words)
(= (concrete:separators (LCons (note:operator $label $origin $result $params $slots) $ops) $words)
   (concrete:separators $ops (concrete:slot-separators $slots $words)))
(= (concrete:slot-separators LNil $words) $words)
(= (concrete:slot-separators (LCons $slot $slots) $words)
   (concrete:slot-separators $slots
     (case $slot (((note:members $s $separator $t) (LCons $separator $words)) ((note:several $s2 $separator2 $t2) (LCons $separator2 $words))
                  ((note:listed $s4 $separator4 $t4) (LCons $separator4 $words)) ((note:argument $s3 $t3) (LCons "," $words)) ($other $words)))))
; In a list the separator separates. A list between two words ends with its member, so in the row of a member nothing goes
; on with the separator W behind an operand: no operator, no other list, and no operand that stands right behind another
; one. Such an operator stands in brackets. A list that no word closes goes on wherever its separator follows, until an
; operator takes it; what this means for the row is left to the reader (concrete:open-to), since the sorts and the order tell where
; it ends.
;   W               nothing goes on with W behind an operand
;   (note:first W)  the row stands right behind an operand and does not begin with W
; WORDS are the separators; of them only those matter that can stand in one of these places or in a list at the end of
; an operator, and the point, which can stand after a binder.
(= (concrete:stopping LNil $before $after $direct) LNil)
(= (concrete:stopping (LCons $word $words) $before $after $direct)
   (let $rest (concrete:stopping $words $before $after $direct)
     (if (if $direct (concrete:some-next $word $before) False) (LCons $word (LCons (note:first $word) $rest))
         (if (if (or (== $word ".") (concrete:some-next $word $after)) True (concrete:some-list $word (gslt:append $before $after)))
             (LCons $word $rest) $rest))))
(= (concrete:some-list $word LNil) False)
(= (concrete:some-list $word (LCons ($key (note:entry $slots $op $ending)) $keyed))
   (if (case $ending (((note:lists $separator) (== $separator $word)) ($other False))) True (concrete:some-list $word $keyed)))
(= (concrete:some-next $word LNil) False)
(= (concrete:some-next $word (LCons ($key (note:entry $slots $op $ending)) $keyed))
   (if (concrete:goes-on-with (LCons $word LNil) $slots) True (concrete:some-next $word $keyed)))
(= (concrete:goes-on-with $words $slots) (case $slots (((LCons (note:word $w) $_) (gslt:member $w $words)) ($other False))))
(= (concrete:some-direct LNil) False)
(= (concrete:some-direct (LCons (note:operator $label $origin $result $params $slots) $ops))
   (if (concrete:has-direct $slots) True (concrete:some-direct $ops)))
(= (concrete:has-direct LNil) False)
(= (concrete:has-direct (LCons $slot $slots)) (if (concrete:followed-directly (LCons $slot $slots)) True (concrete:has-direct $slots)))
; The words that a row does not begin with, and what it says behind its first token
(= (concrete:firsts LNil) LNil)
(= (concrete:firsts (LCons $item $stop)) (let $rest (concrete:firsts $stop) (case $item (((note:first $w) (LCons $w $rest)) ($word $rest)))))
(= (concrete:later LNil) LNil)
(= (concrete:later (LCons $item $stop)) (let $rest (concrete:later $stop) (case $item (((note:first $w) $rest) ($word (LCons $word $rest))))))
(= (concrete:not-first LNil) LNil)
(= (concrete:not-first (LCons $word $words)) (LCons (note:first $word) (concrete:not-first $words)))
; The separators of the lists that begin an operator, or that are all a constructor writes
(= (concrete:leading LNil $words) $words)
(= (concrete:leading (LCons $op $ops) $words)
   (concrete:leading $ops
     (case (concrete:list-begun-by $op)
       (((some $w) (if (gslt:member $w $words) $words (LCons $w $words))) ($none $words)))))
(= (concrete:list-begun-by $op)
   (case (case $op (((note:operator $label $origin $result $params (LCons (note:operand $s $t) $_)) $t) ((note:injection $label2 $from $to $params2 $t2) $t2) ($other none)))
     (((note:member $i $separator) (if (== $separator "") none (some $separator)))
      ($plain none))))
(= (concrete:env $sorts $ops $injections)
   (let* (($edges (concrete:all-distinct (concrete:edges (gslt:append $injections $ops) LNil)))
          ($sides (LCons first (LCons last (LCons inner (LCons silent (LCons under LNil))))))
          ($shared (concrete:going-on (concrete:edge-map $sides $edges) (concrete:taking-left $edges) (LCons any $sorts)))
          ($going (concrete:going $shared $ops $injections))
          ($numbered (concrete:numbered $sorts 0))
          ((note:entered $before $after $lasts) (concrete:enter $ops $going LNil LNil LNil))
          ($joined (concrete:all-distinct (gslt:append (concrete:not-last $edges) $lasts)))
          ($separators (concrete:without "" (concrete:all-distinct (concrete:separators $ops LNil))))
          ($ends (concrete:set-list $numbered (concrete:edge-map (LCons last (LCons silent LNil)) $joined))))
     (note:met (note:env $numbered
            (concrete:set-map (concrete:set-list $numbered (concrete:edge-map $sides $joined)))
            (concrete:set-map (concrete:set-list $numbered (concrete:edge-map (LCons silent LNil) $joined)))
            (concrete:set-map $ends)
            (gslt:str-map-build $before) (gslt:str-map-build $after)
            (concrete:stopping $separators $before $after (concrete:some-direct $ops)) $going)
          (note:meet $going (concrete:set-list $numbered (concrete:edge-map (LCons first (LCons silent LNil)) $edges)) $ends
            (concrete:leading (gslt:append $injections $ops) LNil)))))
(= (concrete:without $x $xs) (gslt:remove-name $x $xs))
(= (concrete:union (note:env $sorts $rows $atoms $ends $before $after $stops $going) (note:set $k1 $m1) (note:set $k2 $m2))
   (if (== $k1 $k2) (note:set $k1 $m1) (concrete:select $sorts (gslt:append $m1 $m2))))
(= (concrete:entries-of $map (note:set $key $members))
   (if (== $key "") LNil (concrete:entries-of-all $map (LCons any $members))))
(= (concrete:entries-of-all $map LNil) LNil)
(= (concrete:entries-of-all $map (LCons $s $sorts))
   (gslt:append (gslt:str-map-get $map (gslt:written $s)) (concrete:entries-of-all $map $sorts)))

; The entries that do not go on with one of these words
(= (concrete:not-with $words $entries) (if (== $words LNil) $entries (concrete:each-not-with $words $entries)))
(= (concrete:each-not-with $words LNil) LNil)
(= (concrete:each-not-with $words (LCons (note:entry $slots $op $ending) $entries))
   (let $rest (concrete:each-not-with $words $entries)
     (if (concrete:goes-on-with $words $slots) $rest (LCons (note:entry $slots $op $ending) $rest))))
(= (concrete:beginning (note:env $sorts $rows $atoms $ends $before $after $stops $going) $set $stop)
   (concrete:not-with (concrete:firsts $stop) (concrete:entries-of $before $set)))
; What can go on after an operand whose sort is one of RESULTS, or after a name (LNil)
(= (concrete:following $env $set $stop $results)
   (case $env
     (((note:env $sorts $rows $atoms $ends $before $after $stops $going)
       (concrete:taking $ends $results (concrete:not-with $stop (concrete:entries-of $after $set)))))))
(= (concrete:taking $ends $results LNil) LNil)
(= (concrete:taking $ends $results (LCons (note:entry $slots $op $ending) $entries))
   (let* (($rest (concrete:taking $ends $results $entries)) ((note:operator $label $origin $result $params (LCons (note:operand $s $t) $_)) $op))
     (if (or (== $results LNil) (concrete:takes $ends $s $results)) (LCons (note:entry $slots $op $ending) $rest) $rest)))
(= (concrete:takes $ends $s $results)
   (case $s (((note:name $d) False)
             ($sort (or (gslt:member any $results)
                        (gslt:any-member $results (concrete:set-members (concrete:set-for $ends (concrete:open-sort $sort)))))))))

; ---- the categories of the grammar ----
; A category is described by what it reads, and its name is made from this:
;   (note:row FORM SET STOP)      the operators of one level, FORM expr, or body with binders
;   (note:opening FORM SET STOP)  its beginning, if this is no name
;   (note:next SET STOP RESULTS)  what goes on after an operand
;   (note:scope SET STOP)         what goes on after a name that can be a binder
;   (note:atom FORM SET ROW STOP) one name, one shut operator, or a row in brackets
;   (note:part ENDING S CODE EXCEPT STOP)   the operators of one sort with this ending, whatever row they stand in
;   (note:list SEPARATOR ROW) (note:more SEPARATOR ROW) (note:maybe LIST) (note:wrap OPEN CLOSE ROW)   rows of members
;   (note:then NAME AROUND ENTRIES)   the operators that have begun alike and differ now
; STOP tells of separators (concrete:stopping). A rule is (note:rule NAME SYMBOLS MEANING), a
; symbol (note:t WORD), (note:n CATEGORY), (note:other CATEGORY) or name, binder. Its meaning tells how to read its tree.
(= (concrete:name-of $what)
   (case $what
     (((note:row $form $set $stop) (concrete:row-name (if (== $form body) "Body" "Row") $set $stop))
      ((note:opening $form1 $set1 $stop1) (concrete:row-name (if (== $form1 body) "OpeningBody" "Opening") $set1 $stop1))
      ((note:next $set2 $stop2 $results) (str:concat (concrete:row-name "Next" $set2 $stop2) (concrete:results-name $results)))
      ((note:scope $set3 $stop3) (concrete:row-name "Scope" $set3 $stop3))
      ((note:atom $form4 $set4 $row4 $stop4)
       (gslt:formatted "{}{}In{}{}" ((if (== $form4 body) "BodyAtom" "Atom") (concrete:set-key $set4) (concrete:set-key $row4) (concrete:stop-name $stop4))))
      ((note:part $ending $s $code $except $stop5)
       (gslt:formatted "{}{}{}{}" ((concrete:ending-name $ending) $code (concrete:words-code "Except" $except) (concrete:stop-name $stop5))))
      ((note:list $separator $row6) (gslt:formatted "List{}Of{}" ((concrete:word-code $separator) (concrete:name-of $row6))))
      ((note:more $separator7 $row7) (gslt:formatted "More{}Of{}" ((concrete:word-code $separator7) (concrete:name-of $row7))))
      ((note:maybe $list) (str:concat "Maybe" (concrete:name-of $list)))
      ((note:wrap $open $close $row8)
       (gslt:formatted "Wrap{}To{}Of{}" ((concrete:word-code $open) (concrete:word-code $close) (concrete:name-of $row8))))
      ((note:then $name $around $entries) $name)
      ($symbol (if (== $symbol name) "Name" "Binder")))))
(= (concrete:row-name $form (note:set $key $members) $stop)
   (gslt:formatted "{}{}{}" ($form $key (concrete:stop-name $stop))))
(= (concrete:stop-name $stop)
   (str:concat (concrete:words-code "Before" (concrete:later $stop)) (concrete:words-code "Not" (concrete:firsts $stop))))
(= (concrete:results-name LNil) "")
(= (concrete:results-name (LCons (note:code $s $code) $results))
   (gslt:formatted "After{}{}" ($code (concrete:results-name $results))))
(= (concrete:ending-name $ending)
   (case $ending ((shut "Shut") (ended "Ended") ((note:lists $separator) (str:concat "Lists" (concrete:word-code $separator))) ($open "Open"))))

; A row has binders if its sort has, or if one of its operators can begin with one.
(= (concrete:form-in (note:going $sorts $shared $free $binding) $s (note:set $key $members))
   (if (or (== (concrete:form-of $s) body) (or (gslt:member any $binding) (gslt:any-member $members $binding))) body expr))
; The row for an operand of a sort. An operand with another one right after it is
; one name, one shut operator or something in brackets.
(= (concrete:row-for $env $s $adjacent $stop)
   (case $s
     (((note:name $d) (note:row expr (note:set "" LNil) LNil))
      ((note:within $form $set) (note:row $form $set LNil))
      ($sort
       (case $env
         (((note:env $sorts $rows $atoms $ends $before $after $stops $going)
           (let* (($open (concrete:open-sort $sort)) ($set (concrete:set-for $rows $open)) ($form (concrete:form-in $going $sort $set)))
             (if $adjacent (note:atom $form (concrete:set-for $atoms $open) $set (concrete:those-in $stops (concrete:not-first (concrete:firsts $stop))))
                 (note:row $form $set (concrete:those-in $stops $stop)))))))))))
(= (concrete:those-in LNil $wanted) LNil)
(= (concrete:those-in (LCons $x $xs) $wanted)
   (let $rest (concrete:those-in $xs $wanted) (if (gslt:member $x $wanted) (LCons $x $rest) $rest)))
(= (concrete:either-form $a $b) (if (or (== $a body) (== $b body)) body expr))
; One row for operands that are read together: they say the same of separators (concrete:apart).
(= (concrete:merge-rows $env $a $b)
   (case (note:pair $a $b)
     (((note:pair (note:row $f0 (note:set "" $none0) $stop0) $_) $b)
      ((note:pair $_2 (note:row $f9 (note:set "" $none9) $stop9)) $a)
      ((note:pair (note:row $f1 $s1 $stop1) (note:row $f2 $s2 $stop2)) (note:row (concrete:either-form $f1 $f2) (concrete:union $env $s1 $s2) $stop1))
      ((note:pair (note:row $f3 $s3 $stop3) (note:atom $g3 $t3 $in3 $same3)) (note:row (concrete:either-form $f3 $g3) (concrete:union $env $s3 $in3) $stop3))
      ((note:pair (note:atom $g4 $t4 $in4 $same4) (note:row $f4 $s4 $stop4)) (note:row (concrete:either-form $f4 $g4) (concrete:union $env $s4 $in4) $stop4))
      ((note:pair (note:atom $f5 $s5 $in5 $stop5) (note:atom $f6 $s6 $in6 $stop6))
       (note:atom (concrete:either-form $f5 $f6) (concrete:union $env $s5 $s6) (concrete:union $env $in5 $in6) $stop5)))))
; The symbols for what goes on after an operand: none if nothing can
(= (concrete:next-after $env $set $stop $results)
   (let* (($every (concrete:following $env $set $stop LNil)) ($some (concrete:following $env $set $stop $results)))
     (if (== $some LNil) LNil
         (LCons (note:n (note:next $set $stop (if (== (gslt:length $some) (gslt:length $every)) LNil (concrete:coded $env $results)))) LNil))))
(= (concrete:coded (note:env $sorts $rows $atoms $ends $before $after $stops $going) $results)
   (if (gslt:member any $results) (LCons (note:code any "Any") LNil) (concrete:coded-in $sorts $results)))
(= (concrete:coded-in LNil $results) LNil)
(= (concrete:coded-in (LCons (note:code $s $code) $sorts) $results)
   (let $rest (concrete:coded-in $sorts $results) (if (gslt:member $s $results) (LCons (note:code $s $code) $rest) $rest)))
(= (concrete:uncoded LNil) LNil)
(= (concrete:uncoded (LCons (note:code $s $code) $results)) (LCons $s (concrete:uncoded $results)))

; ---- operators that begin alike ----
; Entries are grouped by what comes next, (note:group KIND ENTRIES), so that a rule reads on as far as they agree. The first
; member of a list that no word closes is read like any operand, but a list of closed pieces as a whole.
(= (concrete:slot-kind $slot)
   (case $slot
     (((note:operand $s $t) operand)
      ((note:argument $s1 $t1) argument)
      ((note:members $s2 $separator2 $t2) (note:members $separator2))
      ((note:several $s3 $separator3 $t3) (note:several $separator3))
      ((note:listed $s5 $separator5 $t5) operand)
      ((note:wrapped $s4 $open $close $t4) (note:wrapped $open $close))
      ($word $word))))
(= (concrete:slot-sort $slot)
   (case $slot (((note:operand $s $t) $s) ((note:argument $s1 $t1) $s1) ((note:members $s2 $sep2 $t2) $s2) ((note:several $s3 $sep3 $t3) $s3)
                ((note:listed $s5 $sep5 $t5) $s5) ((note:wrapped $s4 $o $c $t4) $s4) ($word any))))
(= (concrete:add-entry $kind $entry LNil) (LCons (note:group $kind (LCons $entry LNil)) LNil))
(= (concrete:add-entry $kind $entry (LCons (note:group $k $entries) $groups))
   (if (== (Key $k) (Key $kind)) (LCons (note:group $k (LCons $entry $entries)) $groups)
       (LCons (note:group $k $entries) (concrete:add-entry $kind $entry $groups))))
(= (concrete:groups LNil $groups) $groups)
(= (concrete:groups (LCons (note:entry $slots $op $ending) $entries) $groups)
   (case $slots
     ((LNil (concrete:groups $entries $groups))
      ((LCons $slot $_)
       (concrete:groups $entries (concrete:add-entry (concrete:entry-kind $slot $ending) (note:entry $slots $op $ending) $groups))))))
(= (concrete:entry-kind $slot $ending)
   (case (note:pair $slot $ending) (((note:pair (note:listed $s $separator $t) (note:lists $_)) (note:several $separator)) ($open (concrete:slot-kind $slot)))))
; The same for many entries that begin with a word
(= (concrete:by-word LNil $keyed $words $others) (note:by-word $keyed (concrete:all-distinct $words) $others))
(= (concrete:by-word (LCons (note:entry $slots $op $ending) $entries) $keyed $words $others)
   (case $slots
     (((LCons (note:word $w) $_)
       (concrete:by-word $entries (LCons ($w (note:entry $slots $op $ending)) $keyed) (LCons $w $words) $others))
      ($_2 (concrete:by-word $entries $keyed $words (LCons (note:entry $slots $op $ending) $others))))))
(= (concrete:word-groups $map LNil $groups) $groups)
(= (concrete:word-groups $map (LCons $w $words) $groups)
   (concrete:word-groups $map $words (LCons (note:group (note:word $w) (gslt:str-map-get $map $w)) $groups)))
(= (concrete:grouped $entries)
   (let (note:by-word $keyed $words $others) (concrete:by-word $entries LNil LNil LNil)
     (concrete:word-groups (gslt:str-map-build $keyed) $words (concrete:groups $others LNil))))
(= (concrete:ended LNil) LNil)
(= (concrete:ended (LCons (note:entry $slots $op $ending) $entries))
   (let $rest (concrete:ended $entries) (if (== $slots LNil) (LCons (note:entry $slots $op $ending) $rest) $rest)))
(= (concrete:tails LNil) LNil)
(= (concrete:tails (LCons (note:entry (LCons $slot $slots) $op $ending) $entries))
   (LCons (note:entry (if (concrete:is-end $slots) LNil $slots) $op $ending) (concrete:tails $entries)))
; Whether another operand comes right after the first slot
(= (concrete:is-closed-slot $slot) (case $slot (((note:word $w) True) ((note:wrapped $s $open $close $t) True) ((note:other $c) True) ($other False))))
(= (concrete:followed-directly $slots)
   (case $slots
     (((LCons $a (LCons $b $_)) (not (or (concrete:is-closed-slot $a) (concrete:is-closed-slot $b))))
      ($other False))))
; The separator of a list between two words, whose members have rows of their own
(= (concrete:separator-of $slot)
   (case $slot
     (((note:members $s $separator $t) (LCons $separator LNil)) ((note:several $s2 $separator2 $t2) (LCons $separator2 LNil))
      ((note:argument $s3 $t3) (LCons "," LNil)) ($other LNil))))
; The row of a slot: the one around it for the open end of an operator. AROUND is the
; row, or (note:alone STOP) for one operator by itself.
(= (concrete:entry-row $env $around (note:entry (LCons $slot $slots) $op $ending))
   (let* (($s (concrete:slot-sort $slot)) ($separator (concrete:separator-of $slot)) ($last (concrete:is-end $slots)) ($stop (concrete:stop-of $around))
          ($outer (gslt:append (if (if (== $stop LNil) False (concrete:stands-behind $op $slot $slots)) (concrete:not-first $stop) LNil) (if $last $stop LNil))))
     (case (note:pair $last (note:pair $ending $around))
       (((note:pair True (note:pair open (note:row $form3 $set3 $stop3)))
         (note:row (concrete:form-in (concrete:going-of $env) $s $set3) $set3 (concrete:those-in (concrete:stops-of $env) $outer)))
        ($_ (concrete:row-for $env $s (if (== $separator (LCons "" LNil)) (not (concrete:has-rows $op)) (concrete:is-direct $env $op (LCons $slot $slots)))
              (gslt:append $separator $outer)))))))
; The members of a list side by side are closed terms. Those of (a 'b ...cs), a list of two constructors, can begin with a
; sign, too, unless the language itself writes one term beside another (concrete:listings).
(= (concrete:has-rows $op) (case $op (((note:operator (note:list-of $cons (note:rows $empty)) $origin $result $params $slots) True) ($other False))))
(= (concrete:stop-of $around) (case $around (((note:row $form $set $stop) $stop) ((note:alone $stop2) $stop2))))
(= (concrete:stops-of (note:env $sorts $rows $atoms $ends $before $after $stops $going)) $stops)
; Whether SLOT is an operand right behind another one, and no word of the operator comes later: SLOTS are those behind it.
(= (concrete:stands-behind (note:operator $label $origin $result $params $all) $slot $slots)
   (if (if (== (concrete:slot-kind $slot) operand) (concrete:no-word $slots) False)
       (let $n (- (gslt:length $all) (+ (gslt:length $slots) 1))
         (if (== $n 0) False (not (concrete:is-closed-slot (gslt:last-or (gslt:take $n $all) none)))))
       False))
(= (concrete:no-word LNil) True)
(= (concrete:no-word (LCons $slot $slots)) (if (concrete:is-closed-slot $slot) False (concrete:no-word $slots)))
(= (concrete:is-end $slots) (or (== $slots LNil) (== $slots (LCons absent LNil))))
(= (concrete:going-of (note:env $sorts $rows $atoms $ends $before $after $stops $going)) $going)
; Whether the operand SLOTS begins with has to be one closed piece
(= (concrete:is-direct $env (note:operator $label $origin $result $params $all) $slots)
   (if (concrete:followed-directly $slots)
       (let* (((note:going $sorts $shared $free $binding) (concrete:going-of $env))
              ($n (- (+ (gslt:length $all) 1) (gslt:length $slots))))
         (not (concrete:holds $free (gslt:written (concrete:kinds (gslt:take $n $all) LNil)))))
       False))
(= (concrete:group-row $env $around (LCons $entry $entries))
   (let $row (concrete:entry-row $env $around $entry)
     (if (== $entries LNil) $row (concrete:merge-rows $env $row (concrete:group-row $env $around $entries)))))
; In a list, the last operand of  if a then b  and the one between two words of  if a then b else c  say different things of
; its separator. Such operands are read apart: a group has entries whose next rows say the same.
(= (concrete:apart $env $around $groups) (if (== (concrete:stop-of $around) LNil) $groups (concrete:each-apart $env $around $groups)))
(= (concrete:each-apart $env $around LNil) LNil)
(= (concrete:each-apart $env $around (LCons (note:group $kind $entries) $groups))
   (let $rest (concrete:each-apart $env $around $groups)
     (if (concrete:is-closed-slot $kind) (LCons (note:group $kind $entries) $rest)
         (gslt:append (concrete:with-kind $kind (concrete:by-stop $env $around $entries LNil)) $rest))))
(= (concrete:by-stop $env $around LNil $found) $found)
(= (concrete:by-stop $env $around (LCons $entry $entries) $found)
   (concrete:by-stop $env $around $entries
     (concrete:add-entry (case (concrete:entry-row $env $around $entry) (((note:row $form $set $stop) $stop) ((note:atom $form2 $set2 $row $stop2) $stop2))) $entry $found)))
(= (concrete:with-kind $kind LNil) LNil)
(= (concrete:with-kind $kind (LCons (note:group $stop $entries) $groups)) (LCons (note:group $kind $entries) (concrete:with-kind $kind $groups)))

; What a group reads: (note:reads SYMBOLS ROLES END). A list at the end of an operator has one member where its separator
; separates the members of a list around. ROLES says for each part of the tree
; whether it is one operand, many, or the only one of a list; END is branch where a further category
; decides, else (note:closed OPERATORS) or (note:open OPERATORS), whose last operand is the rest of the row.
(= (concrete:first-symbols $env $around $kind $entries)
   (case $kind
     (((note:word $w) (note:reads (LCons (note:t $w) LNil) LNil none))
      ((note:other $c) (note:reads (LCons (note:other $c) LNil) (LCons (note:other $c) LNil) none))
      ($operand
       (let $row (concrete:group-row $env $around $entries)
         (case $operand
           (((note:members $separator)
             (let $list (note:list $separator $row) (concrete:one-part many (if (concrete:all-have-members $entries) $list (note:maybe $list)))))
            ((note:several $separator2)
             (if (gslt:member $separator2 (concrete:stop-of $around)) (concrete:one-part only $row) (concrete:one-part many (note:list $separator2 $row))))
            ((note:wrapped $open $close) (concrete:one-part many (note:wrap $open $close $row)))
            ($single (concrete:one-part one $row)))))))))
(= (concrete:one-part $role $category) (note:reads (LCons (note:n $category) LNil) (LCons $role LNil) none))
(= (concrete:all-have-members LNil) True)
(= (concrete:all-have-members (LCons (note:entry $slots (note:operator $label $origin $result $params $all) $ending) $entries))
   (case $label
     (((note:list-of $cons (note:some $empty)) (concrete:all-have-members $entries))
      ((note:list-of $cons2 (note:rows (note:some $empty2))) (concrete:all-have-members $entries))
      ($other False))))
; The separators of several lists are one operator.
(= (concrete:operators-of LNil) LNil)
(= (concrete:operators-of (LCons (note:entry $slots $op $ending) $entries))
   (let $ops (concrete:operators-of $entries) (if (if (concrete:is-separator $op) (concrete:some-separator $ops) False) $ops (LCons $op $ops))))
(= (concrete:some-separator LNil) False)
(= (concrete:some-separator (LCons $op $ops)) (if (concrete:is-separator $op) True (concrete:some-separator $ops)))
(= (concrete:results-of LNil) LNil)
(= (concrete:results-of (LCons (note:operator $label $origin $result $params $slots) $ops))
   (LCons (concrete:open-sort $result) (concrete:results-of $ops)))
(= (concrete:any-open LNil) False)
(= (concrete:any-open (LCons (note:entry $slots $op $ending) $entries))
   (if (== $ending open) True (concrete:any-open $entries)))
(= (concrete:finish $env $around $entries)
   (let $ops (concrete:operators-of $entries)
     (if (concrete:any-open $entries) (note:reads LNil LNil (note:open $ops))
         (case $around
           (((note:row $form $set $stop) (note:reads (concrete:next-after $env $set $stop (concrete:results-of $ops)) LNil (note:closed $ops)))
            ($alone (note:reads LNil LNil (note:closed $ops))))))))
(= (concrete:follow $env $around $then $entries)
   (let* (($groups (concrete:apart $env $around (concrete:groups $entries LNil))) ($ended (concrete:ended $entries)))
     (case (note:pair $groups $ended)
       (((note:pair LNil $these) (concrete:finish $env $around $these))
        ((note:pair (LCons (note:group $kind $some) LNil) LNil) (concrete:path $env $around $then $kind $some))
        ($_ (note:reads (LCons (note:n (note:then $then $around $entries)) LNil) LNil branch))))))
(= (concrete:path $env $around $then $kind $entries)
   (let* (((note:reads $symbols $roles $_) (concrete:first-symbols $env $around $kind $entries))
          ((note:reads $more $later $end) (concrete:follow $env $around $then (concrete:tails $entries))))
     (note:reads (gslt:append $symbols $more) (gslt:append $roles $later) $end)))
(= (concrete:paths $env $around $name $groups) (concrete:each-path $env $around $name 0 (concrete:apart $env $around $groups)))
(= (concrete:each-path $env $around $name $i LNil) LNil)
(= (concrete:each-path $env $around $name $i (LCons (note:group $kind $entries) $groups))
   (let (note:reads $symbols $roles $end)
        (concrete:path $env $around (gslt:formatted "Then{}{}" ((concrete:code $i) $name)) $kind $entries)
     (LCons (note:alt $symbols (note:path $roles $end)) (concrete:each-path $env $around $name (+ $i 1) $groups))))

; ---- the rules of each category ----
; Operators of one sort with the same ending are shared by all rows, except for
; the words that begin something else in this row, and for brackets.
(= (concrete:part-of (note:entry $slots (note:operator $label $origin $result $params $all) $ending))
   (if (== $ending open) open (note:part $ending (concrete:open-sort $result))))
(= (concrete:parts LNil) LNil)
(= (concrete:parts (LCons $entry $entries))
   (let* (($rest (concrete:parts $entries)) ($part (concrete:part-of $entry)))
     (if (gslt:member $part $rest) $rest (LCons $part $rest))))
(= (concrete:classify LNil $shared $own $except) (note:classes $shared $own $except))
(= (concrete:classify (LCons (note:group $kind $entries) $groups) $shared $own $except)
   (let $parts (concrete:parts $entries)
     (case (note:pair $kind $parts)
       (((note:pair (note:word $w) (LCons (note:part $ending $s) LNil))
         (if (== $w "(")
             (concrete:classify $groups $shared (LCons (note:group $kind $entries) $own) (LCons (note:except (note:part $ending $s) $w) $except))
             (concrete:classify $groups (if (gslt:member (note:part $ending $s) $shared) $shared (LCons (note:part $ending $s) $shared)) $own $except)))
        ((note:pair (note:other $c) (LCons $part LNil)) (concrete:classify $groups (if (gslt:member $part $shared) $shared (LCons $part $shared)) $own $except))
        ((note:pair (note:word $w2) $several) (concrete:classify $groups $shared (LCons (note:group $kind $entries) $own) (concrete:excepted $w2 $parts $except)))
        ($_ (concrete:classify $groups $shared (LCons (note:group $kind $entries) $own) $except))))))
(= (concrete:excepted $w LNil $except) $except)
(= (concrete:excepted $w (LCons $part $parts) $except) (concrete:excepted $w $parts (LCons (note:except $part $w) $except)))
(= (concrete:words-except $part LNil) LNil)
(= (concrete:words-except $part (LCons (note:except $p $w) $except))
   (let $rest (concrete:words-except $part $except) (if (or (== $p any) (== (Key $p) (Key $part))) (LCons $w $rest) $rest)))
(= (concrete:sort-code (note:env $sorts $rows $atoms $ends $before $after $stops $going) $s) (concrete:code-in $sorts $s))
(= (concrete:code-in LNil $s) "")
(= (concrete:code-in (LCons (note:code $x $code) $sorts) $s) (if (== (Key $x) (Key $s)) $code (concrete:code-in $sorts $s)))
(= (concrete:shared-parts $env $around LNil $except) LNil)
(= (concrete:shared-parts $env $around (LCons (note:part $ending $s) $shared) $except)
   (let* (($stop (case $around (((note:row $form $set $stops) (if (== $ending shut) LNil $stops)) ($alone LNil))))
          ($part (note:n (note:part $ending $s (concrete:sort-code $env $s) (concrete:words-except (note:part $ending $s) $except) $stop)))
          ($after (case $around (((note:row $form2 $set2 $stop2) (concrete:next-after $env $set2 $stop2 (LCons $s LNil))) ($alone2 LNil)))))
     (LCons (note:alt (LCons $part $after) part) (concrete:shared-parts $env $around $shared $except))))
(= (concrete:only-ending $ending LNil) LNil)
(= (concrete:only-ending $ending (LCons (note:entry $slots $op $e) $entries))
   (let $rest (concrete:only-ending $ending $entries)
     (if (== (Key $e) (Key $ending)) (LCons (note:entry $slots $op $e) $rest) $rest)))
(= (concrete:without-words $words LNil) LNil)
(= (concrete:without-words $words (LCons (note:group $kind $entries) $groups))
   (let $rest (concrete:without-words $words $groups)
     (case $kind (((note:word $w) (if (gslt:member $w $words) $rest (LCons (note:group $kind $entries) $rest))) ($other (LCons (note:group $kind $entries) $rest))))))
; Brackets stand for what is in them. Where a term can be one that the page itself writes as "(" a ")", as a list
; in brackets, or as "(" alone, they mean this term. PARAMS of the operator group are the sorts of such terms among the
; operators that begin the row; the reader asks them at each place (concrete:stands). They are read like the list of the
; page if its separator is no other word, so that one word after the other tells how to go on.
(= (concrete:is-own-bracket $slots)
   (case $slots
     (((LCons (note:word "(") LNil) True)
      ((LCons (note:word "(") (LCons $slot (LCons (note:word ")") LNil))) (not (concrete:is-closed-slot $slot)))
      ($_ False))))
(= (concrete:own-brackets LNil) LNil)
(= (concrete:own-brackets (LCons (note:entry $slots $op $ending) $entries))
   (let $rest (concrete:own-brackets $entries) (if (concrete:is-own-bracket $slots) (LCons (note:entry $slots $op $ending) $rest) $rest)))
(= (concrete:own-sorts LNil) LNil)
(= (concrete:own-sorts (LCons (note:entry $slots (note:operator $label $origin $result $params $all) $ending) $entries))
   (let $rest (concrete:own-sorts $entries) (if (gslt:member $result $rest) $rest (LCons $result $rest))))
; Whether every place of the row is one for the brackets of the page
(= (concrete:all-own (note:env $sorts $rows $atoms $ends $before $after $stops $going) $form (note:set $key $members) $own)
   (if (== $own LNil) False
       (if (gslt:member any $own) True (if (== $form body) False (concrete:each-own $atoms $own $members)))))
(= (concrete:each-own $atoms $own LNil) True)
(= (concrete:each-own $atoms $own (LCons $s $sorts))
   (if (gslt:any-member $own (concrete:set-members (concrete:set-for $atoms $s))) (concrete:each-own $atoms $own $sorts) False))
(= (concrete:bracket-slot $env $within LNil) (note:operand $within (note:arg 0)))
(= (concrete:bracket-slot (note:env $sorts $rows $atoms $ends $before $after $stops $going) $within (LCons (note:entry $slots $op $ending) $entries))
   (case (concrete:separator-of (concrete:second $slots))
     (((LCons $separator LNil)
       (if (or (== $separator "") (gslt:member $separator $stops))
           (concrete:bracket-slot (note:env $sorts $rows $atoms $ends $before $after $stops $going) $within $entries)
           (note:members $within $separator (note:arg 0))))
      ($none (concrete:bracket-slot (note:env $sorts $rows $atoms $ends $before $after $stops $going) $within $entries)))))
(= (concrete:second $slots) (case $slots (((LCons $first (LCons $slot $more)) $slot) ($short none))))
(= (concrete:with-brackets $env $form $set $entries $groups)
   (let* (($written (concrete:own-brackets $entries)) ($own (concrete:own-sorts $written)))
     (if (concrete:all-own $env $form $set $own) $groups
         (concrete:add-last (note:word "(")
           (note:entry (LCons (note:word "(") (LCons (concrete:bracket-slot $env (note:within $form $set) $written) (LCons (note:word ")") LNil)))
                       (note:operator group none any $own LNil) shut) $groups))))
(= (concrete:add-last $kind $entry LNil) (LCons (note:group $kind (LCons $entry LNil)) LNil))
(= (concrete:add-last $kind $entry (LCons (note:group $k $entries) $groups))
   (if (== (Key $k) (Key $kind)) (LCons (note:group $k (gslt:append $entries (LCons $entry LNil))) $groups)
       (LCons (note:group $k $entries) (concrete:add-last $kind $entry $groups))))
; STOP is that of the category: the words it does not begin with are also excepted from the parts that all rows share.
(= (concrete:openings $env $name $entries $form $set $stop $around)
   (let (note:classes $shared $own $except) (concrete:classify (concrete:grouped $entries) LNil LNil (concrete:excepted-everywhere (concrete:firsts $stop)))
     (gslt:append
       (concrete:paths $env $around $name (concrete:with-brackets $env $form $set $entries $own))
       (concrete:shared-parts $env $around $shared $except))))
(= (concrete:excepted-everywhere LNil) LNil)
(= (concrete:excepted-everywhere (LCons $w $words)) (LCons (note:except any $w) (concrete:excepted-everywhere $words)))
(= (concrete:goes-with $word LNil) False)
(= (concrete:goes-with $word (LCons (note:entry $slots $op $ending) $entries))
   (if (concrete:goes-on-with (LCons $word LNil) $slots) True (concrete:goes-with $word $entries)))
(= (concrete:alternatives $env $what)
   (case $what
     (((note:row $form $set $stop)
       (if (== (concrete:set-key $set) "") (LCons (note:alt (LCons name LNil) name) LNil)
           (LCons (note:alt (LCons (note:n (note:opening $form $set $stop)) LNil) row)
             (let $later (concrete:later $stop)
               (if (== $form body)
                   (LCons (note:alt (LCons name (LCons (note:n (note:scope $set $later)) LNil)) named)
                     (LCons (note:alt (LCons (note:t "^") (LCons binder (LCons (note:t ".") (LCons (note:n (note:row body $set $later)) LNil)))) binder) LNil))
                   (LCons (note:alt (LCons name (concrete:next-after $env $set $later LNil)) named) LNil))))))
      ((note:opening $form1 $set1 $stop1)
       (concrete:openings $env (concrete:name-of $what) (concrete:beginning $env $set1 $stop1) $form1 $set1 $stop1 (note:row $form1 $set1 (concrete:later $stop1))))
      ((note:atom $form2 $set2 $row2 $stop2)
       (LCons (note:alt (LCons name LNil) name)
         (concrete:openings $env (concrete:name-of $what) (concrete:only-ending shut (concrete:beginning $env $set2 $stop2)) $form2 $row2 $stop2 (note:alone LNil))))
      ((note:part $ending $s $code $except $stop3)
       (case $env
         (((note:env $sorts $rows $atoms $ends $before $after $stops $going)
           (concrete:paths $env (note:alone $stop3) (concrete:name-of $what)
             (concrete:without-words $except
               (concrete:grouped (concrete:only-ending $ending (gslt:str-map-get $before (gslt:written $s))))))))))
      ((note:next $set4 $stop4 $results)
       (LCons (note:alt LNil end)
         (concrete:paths $env (note:row expr $set4 $stop4) (concrete:name-of $what)
           (concrete:grouped (concrete:following $env $set4 $stop4 (concrete:uncoded $results))))))
      ((note:scope $set5 $stop5)
       (LCons (let $next (concrete:next-after $env $set5 $stop5 LNil) (note:alt $next (if (== $next LNil) end row)))
         (if (if (gslt:member "." $stop5) True (concrete:goes-with "." (concrete:following $env $set5 $stop5 LNil))) LNil
             (LCons (note:alt (LCons (note:t ".") (LCons (note:n (note:row body $set5 $stop5)) LNil)) scope) LNil))))
      ((note:list $separator6 $row6)
       (LCons (note:alt (LCons (note:n $row6) (LCons (note:n (note:more $separator6 (if (== $separator6 "") $row6 (concrete:later-row $row6)))) LNil)) list) LNil))
      ((note:more $separator7 $row7)
       (let $list7 (note:n (note:list $separator7 $row7))
         (LCons (note:alt LNil none)
           (LCons (note:alt (if (== $separator7 "") (LCons $list7 LNil) (LCons (note:t $separator7) (LCons $list7 LNil))) row) LNil))))
      ((note:maybe $list8) (LCons (note:alt LNil none) (LCons (note:alt (LCons (note:n $list8) LNil) row) LNil)))
      ((note:wrap $open9 $close9 $row9)
       (LCons (note:alt LNil none)
         (LCons (note:alt (LCons (note:t $open9) (LCons (note:n $row9) (LCons (note:t $close9) (LCons (note:n (note:wrap $open9 $close9 $row9)) LNil)))) list) LNil)))
      ((note:then $name10 $around10 $entries10)
       (let $ways (concrete:paths $env $around10 $name10 (concrete:groups $entries10 LNil))
         (case (concrete:ended $entries10)
           ((LNil $ways)
            ($these (let (note:reads $symbols10 $roles10 $end10) (concrete:finish $env $around10 $these)
                      (LCons (note:alt $symbols10 (note:path $roles10 $end10)) $ways))))))))))

; The row of a member that stands behind a separator, and so right behind no operand
(= (concrete:later-row $row)
   (case $row
     (((note:row $form $set $stop) (note:row $form $set (concrete:later $stop)))
      ((note:atom $form2 $set2 $row2 $stop2) (note:atom $form2 $set2 $row2 (concrete:later $stop2)))
      ($name $name))))

; All categories that are needed, each once
(= (concrete:asked LNil $todo) $todo)
(= (concrete:asked (LCons (note:alt $symbols $meaning) $alternatives) $todo)
   (concrete:asked $alternatives (concrete:asked-by $symbols $todo)))
(= (concrete:asked-by LNil $todo) $todo)
(= (concrete:asked-by (LCons $symbol $symbols) $todo)
   (case $symbol (((note:n $what) (LCons $what (concrete:asked-by $symbols $todo))) ($other (concrete:asked-by $symbols $todo)))))
(= (concrete:rules $env $seen LNil $rules) $rules)
(= (concrete:rules $env $seen (LCons $what $todo) $rules)
   (let $name (concrete:name-of $what)
     (case (collapse (match $seen (note:category $name) $name))
       ((() (let* (($_ (add-atom $seen (note:category $name))) ($alternatives (concrete:alternatives $env $what)))
              (concrete:rules $env $seen (concrete:asked $alternatives $todo) (concrete:named-rules $name $alternatives $rules))))
        ($known (concrete:rules $env $seen $todo $rules))))))
(= (concrete:named-rules $name LNil $rules) $rules)
(= (concrete:named-rules $name (LCons (note:alt $symbols $meaning) $alternatives) $rules)
   (concrete:named-rules $name $alternatives (LCons (note:rule $name $symbols $meaning) $rules)))

; ---- the grammar of a theory ----
; (note:grammar DOCUMENT MEANINGS SORTS OPERATORS TREES INJECTIONS MISSING ORDER MEET), MISSING
; the constructors with arguments and no usable notation, TREES the trees "LABEL"(a, b) as operators, to write them. A text
; is read at a sort: the mark of the sort before the text selects the row to begin with.
(= (concrete:constructors LNil) LNil)
(= (concrete:constructors (LCons $item $items))
   (let $rest (concrete:constructors $items)
     (case $item
       (((item $origin (lbl term $label) (dterm $rule)) (LCons (note:constructor $origin $rule) $rest))
        ($other $rest)))))
; A theory without sorts still has variables.
(= (concrete:or-any $sorts) (if (== $sorts LNil) (LCons any LNil) $sorts))
(= (concrete:declared-sorts LNil) LNil)
(= (concrete:declared-sorts (LCons $item $items))
   (let $rest (concrete:declared-sorts $items)
     (case $item (((item $origin (lbl sort $name) $body) (LCons $name $rest)) ($other $rest)))))
(= (concrete:written-keys LNil) LNil)
(= (concrete:written-keys (LCons ($origin $items) $more))
   (LCons ((gslt:written $origin) $items) (concrete:written-keys $more)))

; Every constructor has the tree "LABEL"(a, b), as in the format, and "LABEL" if it has
; no arguments. The bracket belongs to the label: "LABEL" (x) is something else.
(= (concrete:trees LNil) LNil)
(= (concrete:trees (LCons $entry $entries))
   (let $rest (concrete:trees $entries)
     (case $entry
       (((note:constructor $origin (grule $label $category $params $algebra $repr))
         (let* (($sorts (concrete:param-sorts (concrete:scheme-variables $algebra) $params))
                ($result (concrete:result-sort $category $algebra)) ($text (gslt:written $label))
                ($call (note:operator $label $origin $result $sorts
                         (LCons (note:word (str:concat $text "(")) (concrete:call-operands 0 $sorts)))))
           (if (== $sorts LNil) (LCons (note:operator $label $origin $result LNil (LCons (note:word $text) LNil)) (LCons $call $rest))
               (LCons $call $rest))))
        ($bad $rest)))))

; In the grammar trees with the same sorts of arguments are one operator, (operator tree ..), whose first token is any label
; with its bracket. The reader puts marks in the place of the quotes around a label (concrete:marked), because
; a page can have quotes in its own notation: the first tells which sorts the arguments have.
(= (concrete:argument-kinds LNil $kinds) $kinds)
(= (concrete:argument-kinds (LCons (note:operator $label $origin $result $params (LCons (note:word $w) $slots)) $trees) $kinds)
   (concrete:argument-kinds $trees
     (if (== $slots LNil) $kinds
         (let $kind (note:kind $params $slots) (if (gslt:member $kind $kinds) $kinds (LCons $kind $kinds))))))
(= (concrete:tree-readers LNil $i) (LCons (concrete:tree-reader (LCons (note:other "TreeName") LNil)) LNil))
(= (concrete:tree-readers (LCons (note:kind $params $slots) $kinds) $i)
   (LCons (concrete:tree-reader (LCons (note:other (concrete:head-name $i)) $slots)) (concrete:tree-readers $kinds (+ $i 1))))
(= (concrete:tree-reader $slots) (note:operator tree none any LNil $slots))
(= (concrete:head-name $i) (str:concat "TreeHead" (concrete:code $i)))
; The marks are characters for private use.
(= (concrete:label-opening) 57346)
(= (concrete:label-closing) 57347)
(= (concrete:kind-opening $i) (+ 983040 $i))
(= (concrete:label-tokens $kinds $rest)
   (LCons (concrete:token "TreeName" (concrete:between (concrete:label-opening) (concrete:label-closing))) (concrete:head-tokens $kinds 0 $rest)))
(= (concrete:head-tokens LNil $i $rest) $rest)
(= (concrete:head-tokens (LCons (note:kind $params $slots) $kinds) $i $rest)
   (LCons (concrete:token (concrete:head-name $i)
            (LbnfRegSeqV1 (concrete:between (concrete:kind-opening $i) (concrete:label-closing))
              (concrete:one-character (case $slots (((LCons (note:other $sorts) $more) 91) ($plain 40))))))
     (concrete:head-tokens $kinds (+ $i 1) $rest)))
(= (concrete:token $name $regular) (concrete:definition 0 (LbnfTokenV1 $name $regular False)))
; Any text from one character to the next one of another kind
(= (concrete:between $open $close)
   (let $end (concrete:one-character $close)
     (LbnfRegSeqV1 (LbnfRegSeqV1 (concrete:one-character $open) (LbnfRegStarV1 (LbnfRegMinusV1 (LbnfRegAnyV1) $end))) $end)))
; The opening mark for each kind of arguments
(= (concrete:keyed-kinds LNil $i) LNil)
(= (concrete:keyed-kinds (LCons (note:kind $params $slots) $kinds) $i)
   (LCons ((gslt:written (note:kind $params $slots)) (concrete:kind-opening $i)) (concrete:keyed-kinds $kinds (+ $i 1))))

; A constructor with sort variables can be given its sorts, LABEL[SORTS](a, b), and so can its tree.
(= (concrete:instances $of-trees LNil) LNil)
(= (concrete:instances $of-trees (LCons $entry $entries))
   (let $rest (concrete:instances $of-trees $entries)
     (case $entry
       (((note:constructor $origin (grule $label $category $params (scheme (LCons $var $vars) $type) $repr))
         (let* (($all (LCons $var $vars)) ($sorts (concrete:param-sorts $all $params))
                ($name (if $of-trees (gslt:written $label) (concrete:name-text $label))))
           (LCons (note:operator (note:instance $label) $origin (concrete:sort $all $type) $sorts
                    (LCons (note:word (str:concat $name "[")) (LCons (note:other "Sorts") (LCons (note:word "]") (LCons (note:word "(") (concrete:call-operands 0 $sorts))))))
                  $rest)))
        ($other $rest)))))

; The sorts of the page and of its operands, and the collections among them written out
(= (concrete:sort-parts $s $rest)
   (let $open (concrete:open-sort $s)
     (case $open
       ((any $rest) ((note:name $d) $rest)
        ((coll $kind $e) (LCons $open (concrete:sort-parts $e $rest)))
        ($plain (LCons $plain $rest))))))
(= (concrete:slots-sorts LNil $rest) $rest)
(= (concrete:slots-sorts (LCons $slot $slots) $rest)
   (case $slot (((note:word $w) (concrete:slots-sorts $slots $rest))
                ($operand (concrete:sort-parts (concrete:slot-sort $operand) (concrete:slots-sorts $slots $rest))))))
(= (concrete:all-sorts LNil $rest) $rest)
(= (concrete:all-sorts (LCons $op $ops) $rest)
   (case $op
     (((note:operator $l $o $result $params $slots)
       (concrete:all-sorts $ops (concrete:sort-parts $result (concrete:slots-sorts $slots $rest))))
      ((note:injection $l2 $from $to $params2 $t) (concrete:all-sorts $ops (concrete:sort-parts $from (concrete:sort-parts $to $rest)))))))
(= (concrete:literals LNil) LNil)
(= (concrete:literals (LCons $s $ss))
   (let $rest (concrete:literals $ss)
     (case $s
       (((coll $kind $e)
         (LCons (concrete:literal $kind $e (case $kind ((bag "{") (set "#{") ($vec "["))) (case $kind ((bag "}") (set "}") ($vec2 "]")))) $rest))
        ($other $rest)))))
(= (concrete:literal $kind $e $open $close)
   (note:operator (note:literal $kind) none (coll $kind $e) (LCons (coll $kind $e) LNil)
     (LCons (note:word $open) (LCons (note:members $e "," (note:arg 0)) (LCons (note:word $close) LNil)))))

(= (concrete:mark $code) (str:concat (str:from-codepoints (57344)) (str:concat $code (str:from-codepoints (57345)))))
(= (concrete:starts $env LNil) LNil)
(= (concrete:starts $env (LCons (note:code $s $code) $sorts))
   (LCons (note:alt (LCons (note:t (concrete:mark $code)) (LCons (note:n (concrete:row-for $env $s False LNil)) LNil)) row) (concrete:starts $env $sorts)))

; In a program a text need not say its sort: the mark without a code is for any sort.
(= (concrete:text-starts $env $numbered)
   (let $starts (concrete:starts $env $numbered)
     (if (== (concrete:sort-code $env any) "")
         (LCons (note:alt (LCons (note:t (concrete:mark "")) (LCons (note:n (concrete:row-for $env any False LNil)) LNil)) row) $starts) $starts)))

; In a page the rows of a term and of a judgment stand at two places of its grammar.
(= (concrete:page-starts $env)
   (LCons (note:alt (LCons (note:n (concrete:row-for $env any False LNil)) LNil) row)
     (concrete:starts-at $env judgment (concrete:starts-at $env asked LNil))))
(= (concrete:starts-at $env $s $rest)
   (if (== (concrete:sort-code $env $s) "") $rest
       (LCons (note:alt (LCons (note:n (concrete:row-for $env $s False LNil)) LNil) row) $rest)))
(= (concrete:page-entries (LCons (note:alt $term $_1) $judgments) $page)
   (concrete:fixed "PNotation" "Pattern" (concrete:symbols $term)
     (concrete:judged-entries "JudgmentCall" (LCons "JNotation" (LCons "JAsked" LNil)) $judgments
       (concrete:judged-entries "SignedCall" (LCons "SNotation" (LCons "SAsked" LNil)) $judgments $page))))
(= (concrete:judged-entries $category $labels LNil $page) $page)
(= (concrete:judged-entries $category (LCons $label $labels) (LCons (note:alt $symbols $_1) $more) $page)
   (concrete:fixed $label $category (concrete:symbols $symbols) (concrete:judged-entries $category $labels $more $page)))

(= (concrete:symbols LNil) LNil)
(= (concrete:symbols (LCons $symbol $symbols))
   (let $rest (concrete:symbols $symbols)
     (case $symbol
       (((note:t $word) (LCons (LbnfWordV1 $word) $rest))
        ((note:n $what) (LCons (LbnfNonTerminalV1 (concrete:name-of $what)) $rest))
        ((note:other $category) (LCons (LbnfNonTerminalV1 $category) $rest))
        ($named (LCons (LbnfNonTerminalV1 (concrete:name-of $named)) $rest))))))
(= (concrete:definition $i $body) (LbnfDefinitionV1 (LbnfSourceSpanV1 $i $i $i $i) $body))
(= (concrete:definitions LNil $i $defs $meanings) (note:defined $defs $meanings))
(= (concrete:definitions (LCons (note:rule $category $symbols $meaning) $rules) $i $defs $meanings)
   (let $label (gslt:formatted "R{}" ($i))
     (concrete:definitions $rules (+ $i 1)
       (LCons (concrete:definition $i (LbnfRuleV1 $label $category (concrete:symbols $symbols) False)) $defs)
       (LCons ($label $meaning) $meanings))))
; A name, a name between guillemets, several names, and what stands between ^ and the point
(= (concrete:fixed $label $category $symbols $rest)
   (LCons (concrete:definition 0 (LbnfRuleV1 $label $category $symbols False)) $rest))
(= (concrete:nonterminal $name $rest) (LCons (LbnfNonTerminalV1 $name) $rest))
(= (concrete:terminal $word $rest) (LCons (LbnfTerminalV1 $word) $rest))
(= (concrete:one-character $codepoint) (LbnfRegCharV1 (bnf-v1:text-cons $codepoint (bnf-v1:text-nil))))
(= (concrete:quoted-name) (concrete:token "QuotedName" (concrete:between 171 187)))
(= (concrete:names $use $ops)
   (concrete:fixed "Plain" "Name" (concrete:nonterminal "Ident" LNil)
     (concrete:fixed "Quoted" "Name" (concrete:nonterminal "QuotedName" LNil)
       (concrete:binders (LCons (concrete:quoted-name) (if (== $use texts) (concrete:holes (concrete:writes "$" $ops)) LNil))))))
; A hole for a variable of the program is $p, and #$p with as many # as the fence of the text if the language
; itself writes $. A Hole is this and a name, a HoleCall has "[" after it (gslt:module-token-classes).
(= (concrete:holes $own-dollar)
   (let* (($dollar (concrete:one-character 36)) ($hash (concrete:one-character 35))
          ($begin (if $own-dollar (LbnfRegSeqV1 $hash (LbnfRegSeqV1 (LbnfRegStarV1 $hash) $dollar)) $dollar)))
     (concrete:fixed "Hole" "Name" (concrete:nonterminal "Hole" LNil)
       (LCons (concrete:token "Hole" $begin) (LCons (concrete:token "HoleCall" $begin) LNil)))))
; Whether a word of the operators has a character
(= (concrete:writes $character LNil) False)
(= (concrete:writes $character (LCons (note:operator $label $origin $result $params $slots) $ops))
   (if (concrete:slots-write $character $slots) True (concrete:writes $character $ops)))
(= (concrete:slots-write $character LNil) False)
(= (concrete:slots-write $character (LCons $slot $slots))
   (if (case $slot
         (((note:word $w) (concrete:text-has $w $character))
          ((note:members $s $separator $t) (concrete:text-has $separator $character))
          ((note:several $s2 $separator2 $t2) (concrete:text-has $separator2 $character))
          ((note:listed $s4 $separator4 $t4) (concrete:text-has $separator4 $character))
          ((note:wrapped $s3 $open $close $t3) (concrete:text-has (str:concat $open $close) $character))
          ($other False)))
       True (concrete:slots-write $character $slots)))
(= (concrete:text-has $text $part) (case (str:find $text $part) (((TextNotFound $where) False) ($found True))))
; What programs can write besides the operators of the page: $P[a, b], a hole applied to terms, ?f[a, b] for a name,
; and ...$rest, the other members of a collection. A page that writes ? itself keeps it.
(= (concrete:text-forms $ops)
   (LCons (concrete:applied-form (LCons (note:other "HoleCall") LNil))
     (LCons (concrete:rest-form)
       (if (concrete:writes "?" $ops) LNil
           (LCons (concrete:applied-form (LCons (note:word "?") (LCons (note:operand (note:name any) (note:arg 0)) (LCons (note:word "[") LNil)))) LNil)))))
(= (concrete:applied-form $head)
   (note:operator invoke none any (LCons any (LCons (coll vec any) LNil))
     (gslt:append $head (LCons (note:members any "," (note:arg 1)) (LCons (note:word "]") LNil)))))
(= (concrete:rest-form)
   (note:operator rest none any (LCons any LNil) (LCons (note:word "...") (LCons (note:operand (note:name any) (note:arg 0)) LNil))))
(= (concrete:binders $rest)
   (concrete:fixed "OneBinder" "Binder" (concrete:nonterminal "Name" LNil)
     (concrete:fixed "Binders" "Binder" (concrete:terminal "[" (concrete:nonterminal "BinderNames" (concrete:terminal "]" LNil)))
       (concrete:fixed "NoBinder" "BinderNames" LNil
         (concrete:fixed "SomeBinders" "BinderNames" (concrete:nonterminal "Name" (concrete:nonterminal "MoreNames" LNil))
           (concrete:fixed "NoName" "MoreNames" LNil
             (concrete:fixed "NextName" "MoreNames" (concrete:terminal "," (concrete:nonterminal "Name" (concrete:nonterminal "MoreNames" LNil))) $rest)))))))
; Sorts as the format writes them,  A, HashBag(A), A -> B  and  A* -> B  with a list of binders. One word
; tells how each goes on.
(= (concrete:sort-rows $rest)
   (concrete:fixed "Sorts" "Sorts" (concrete:nonterminal "Sort" (concrete:nonterminal "MoreSorts" LNil))
     (concrete:fixed "NoSort" "MoreSorts" LNil
       (concrete:fixed "NextSort" "MoreSorts" (concrete:terminal "," (concrete:nonterminal "Sort" (concrete:nonterminal "MoreSorts" LNil)))
         (concrete:fixed "Sort" "Sort" (concrete:nonterminal "Name" (concrete:nonterminal "SortArguments" (concrete:nonterminal "Codomain" LNil)))
           (concrete:fixed "NoArguments" "SortArguments" LNil
             (concrete:fixed "Arguments" "SortArguments" (concrete:terminal "(" (concrete:nonterminal "Sorts" (concrete:terminal ")" LNil)))
               (concrete:fixed "NoArrow" "Codomain" LNil
                 (concrete:fixed "Arrow" "Codomain" (concrete:terminal "->" (concrete:nonterminal "Sort" LNil))
                   (concrete:fixed "ManyArrow" "Codomain" (concrete:terminal "*" (concrete:terminal "->" (concrete:nonterminal "Sort" LNil))) $rest))))))))))
(= (concrete:sorts-in $node)
   (case (gslt:children $node)
     (((LCons $sort (LCons $more LNil)) (LCons (concrete:sort-in $sort) (concrete:sorts-in $more))) ($none LNil))))
(= (concrete:sort-in $node)
   (let* (((LCons $name (LCons $arguments (LCons $codomain LNil))) (gslt:children $node)) ($head (gslt:token (gslt:child $name 0)))
          ($sort (if (== (gslt:children $arguments) LNil) (tbase $head)
                     (gslt:sort-application $head (concrete:sorts-in (gslt:child $arguments 0))))))
     (case (gslt:children $codomain)
       ((LNil $sort)
        ((LCons $result $_) (tarrow (if (== (gslt:label $codomain) "ManyArrow") (tmulti $sort) $sort) (concrete:sort-in $result)))))))

(= (concrete:grammar $value $with-trees) (concrete:grammar-with $value $with-trees LNil LNil terms))
; MORE and SILENT are further operators and injections. USE is terms, texts for texts in programs, or (page
; DEFINITIONS) for the rules of a page: there a term is a Pattern of any sort, and a judgment a JudgmentCall.
(= (concrete:grammar-with $value $with-trees $more $silent $use)
   (case $value
     (((gvalue $items $exports $instances $binary (Notation $marked $sites $written $order))
       (let* (($all (concrete:constructors $items))
              ((note:operators $new $invisible $missing)
               (concrete:write-all $all (gslt:str-map-build (concrete:written-keys $written)) LNil LNil LNil))
              ($instances-of (concrete:instances False $all))
              ($forms (if (== $use texts) (concrete:text-forms $new) $more))
              ($injections (gslt:append $silent $invisible))
              ($own (gslt:append (concrete:listings $all $new $written $injections) (gslt:append $new (gslt:append $instances-of $forms))))
              ($trees (if $with-trees (gslt:append (concrete:trees $all) (concrete:instances True $all)) LNil))
              ($sorts (concrete:or-any (concrete:all-distinct (gslt:append (concrete:declared-sorts $items)
                        (concrete:all-sorts (gslt:append $own $trees) (concrete:all-sorts $injections LNil))))))
              ($literals (concrete:literals $sorts))
              ($kinds (concrete:argument-kinds $trees LNil))
              ($ops (gslt:append $literals (gslt:append $own (if $with-trees (concrete:tree-readers $kinds 0) LNil))))
              ((note:met $env $meet) (concrete:env $sorts $ops $injections))
              ((note:env $numbered $rows $atoms $ends $before $after $stops $going) $env)
              ((note:in-page $in-page $page) (case $use (((note:page $definitions) (note:in-page True $definitions)) ($alone (note:in-page False LNil)))))
              ($starts (if $in-page (concrete:page-starts $env)
                           (if (== $use texts) (concrete:text-starts $env $numbered) (concrete:starts $env $numbered))))
              ($entries (if (if (== $use texts) (== (concrete:sort-code $env any) "") False) (LCons (note:code any "") $numbered) $numbered))
              ($seen (new-space))
              ($rules (concrete:rules $env $seen (concrete:asked $starts LNil)
                        (if $in-page LNil (concrete:named-rules "Start" $starts LNil))))
              ($page-rows (if $in-page (concrete:page-entries $starts $page) LNil))
              ($sort-rows (if (== $instances-of LNil) $page-rows (concrete:sort-rows $page-rows)))
              ($others (if $with-trees (concrete:label-tokens $kinds $sort-rows) $sort-rows))
              ((note:defined $defs $meanings) (concrete:definitions $rules 1 $others LNil)))
         (note:grammar (LbnfDocumentV1 "notation" (gslt:append (concrete:names $use $new) $defs))
                  $meanings $entries (gslt:append $literals $own) $trees $injections $missing $order $meet)))
      ($bad (gslt:refused "no theory" $bad)))))
