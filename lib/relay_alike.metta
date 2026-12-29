!(import! &self reach)
!(import! &self pattern)

; Searching what a program can do to a term with many places that are
; alike.
;
; A program is a tuple of forms of the transform calculus, as the compiler
; writes them for a presentation. A place is a subterm (P $x ...) whose
; head some rule turns into another one, (P $x ...) ~> (Q $x ...), and
; keeps the rest. If the rules treat two places in the same way, it does
; not matter which of them has got how far, only how many have.
;
; So the term is taken apart. What the rules can see of a place goes into
; a bag, and a hole stays where it was:
;   (alike:Crowd (alike:Heads ("is Job") ("is Job") ("is Done")) TERM)
; and each rule for places becomes a rule for the bag. This is again a
; program of the calculus, and running it is the search in which places
; that are alike count as one. The members of a bag have no order, which
; is all that is needed: no state is sorted here.
;
; What must hold, and is read off the forms:
;   no rule starts at anything that holds a place, from the root of the
;     term down, and steps are allowed all the way;
;   the rules for the place change its head only;
;   a premise that mentions the arguments makes them visible, and they go
;     into the bag with the head;
;   a rule for members of a collection, such as a worker who takes a tool,
;     makes places alike within one such collection only: their heads stay
;     in it, beside the holes, as in (Hall ("here Idle") HOLE ("Tool")).
; Members of a set are left as they are, since equal ones are one. Where a
; condition fails, a place keeps its identity and the search is longer. A
; form that is not known here refuses the whole program.

(= (alike:member $x $xs) (foldl-atom $xs False $yes $y (if $yes True (== $x $y))))
(= (alike:add $x $xs) (if (alike:member $x $xs) $xs (let $one (cons-atom $x ()) (union-atom $xs $one))))
(= (alike:join $xs $ys) (foldl-atom $ys $xs $all $y (alike:add $y $all)))
(= (alike:term $x) (if (== (get-metatype $x) Expression) (not (== $x ())) False))
(= (alike:variable $x) (== (get-metatype $x) Variable))
(= (alike:symbol $x) (== (get-metatype $x) Symbol))
; A head as a text: numbers can be heads as well.
(= (alike:text $x) (let $text (repr $x) (if (str:starts-with $text "\"") $x $text)))
(= (alike:open $x)
   (if (alike:variable $x) True
     (if (alike:term $x) (foldl-atom $x False $yes $y (if $yes True (alike:open $y))) False)))
; Arguments that are variables, each of them once.
(= (alike:plain $xs)
   (let (Fine $ok $seen)
        (foldl-atom $xs (Fine True ()) (Fine $ok $seen) $x
          (if (if $ok (if (alike:variable $x) (not (alike:member $x $seen)) False) False)
            (let $more (alike:add $x $seen) (Fine True $more)) (Fine False $seen)))
     $ok))

; The rules of a rewrite, (Rules (Rule NAME SORT LEFT RIGHT CONDITIONS) ...).
; It is written with one instance, (rewrite NAME L ~> R), or with any
; number of them, (L ~> R) or (at SORT L ~> R (when PREMISE ...)). None if
; it is anything else.
(= (alike:rules $form)
   (case $form
     (((rewrite $name $l ~> $r) (Rules (Rule $name None $l $r ())))
      ($other
        (if (< (size-atom $form) 3) None
          (let $name (index-atom $form 1)
            (foldl-atom (cdr-atom (cdr-atom $form)) (Rules) $all $instance
              (if (== $all None) None
                (case (alike:instance $name $instance)
                  ((None None) ($rule (union-atom $all (cons-atom $rule ())))))))))))))
(= (alike:instance $name $instance)
   (case $instance
     (((at $sort $l ~> $r) (Rule $name $sort $l $r ()))
      ((at $sort $l ~> $r (when $premise)) (Rule $name $sort $l $r ($premise)))
      ((at $sort $l ~> $r $when)
        (if (if (alike:term $when) (== (car-atom $when) when) False) (let $c (cdr-atom $when) (Rule $name $sort $l $r $c)) None))
      (($l ~> $r) (Rule $name None $l $r ()))
      ($other None))))

; What a rule does:
;   (Turns NAME SORT LEFT RIGHT CONDITIONS)     changes a head
;   (Through C)                                 lets a member of C take a step
;   (Through C 0)                               the same for the first of a vector
;   (Shares C NAME SORT LEFT RIGHT CONDITIONS)  changes heads of members of C
;   (Starts C SORT RIGHT)                       anything else that starts at a head
;   Anywhere                                    a rule for every term there is,
;                                               or for every abstraction
(= (alike:does $kinds (Rule $name $sort $l $r $when))
   (if (if (not (if (alike:term $l) (if (alike:binder $l) False (alike:fixed (car-atom $l))) False)) True (alike:lone $kinds $l $r $when)) Anywhere
     (let* (($c (car-atom $l)) ($closed (not (alike:open $when))) ($pure (alike:pure $when))
            ($same (if (alike:term $r) (if (alike:fixed (car-atom $r)) (== (cdr-atom $l) (cdr-atom $r)) False) False)))
       (if (if $same (if $pure (if (alike:plain (cdr-atom $l)) (if (alike:open $sort) False (not (alike:between $sort))) False) False) False)
         (Turns $name $sort $l $r $when)
         (if (alike:lets-through $l $r $when) (if (== (alike:kind-of $kinds $c) vec) (Through $c 0) (Through $c))
           (if (if $closed (if $pure (alike:shares $kinds $l $r) False) False) (Shares $c $name $sort $l $r $when)
             (Starts $c $sort $r)))))))
; (at (sorts S T) L ~> R) leads from one sort to another one.
(= (alike:between $sort) (if (alike:term $sort) (== (car-atom $sort) sorts) False))
; A head that is a variable, or @apply, stands for any term. The bags of
; the compiler have heads such as (HashBag "Term").
(= (alike:fixed $c)
   (if (alike:variable $c) False (if (alike:symbol $c) (not (str:starts-with (repr $c) "@")) (not (alike:open $c)))))
; Where a bag of one is its member, a rule for such a bag may start at any
; term, unless it asks for two members with heads of their own.
(= (alike:lone $kinds $l $r $when)
   (case (alike:kind-of $kinds (car-atom $l))
     (((Flat $unit)
        (if (alike:lets-through $l $r $when) False
          (let $heads (foldl-atom (cdr-atom $l) 0 $n $m
                        (if (== $n No) No
                          (if (alike:variable $m) No
                            (if (not (alike:term $m)) (if (== $m $unit) No (+ $n 1))
                              (if (== (car-atom $m) @rest) $n (if (if (alike:fixed (car-atom $m)) (not (== $m $unit)) False) (+ $n 1) No))))))
            (if (== $heads No) True (< $heads 2)))))
      ($other False))))
; A premise that asks a judgment depends on nothing but what it mentions.
(= (alike:pure $when)
   (foldl-atom $when True $ok $p (if $ok (if (alike:term $p) (== (car-atom $p) relation) False) False)))
; (C $p (@rest $r)) ~> (C $q (@rest $r)), when $p takes a step to $q. The
; parts are looked at one by one: a rule has variables, and one that met a
; word of a pattern would become that word, here and in the program.
(= (alike:lets-through $l $r $when)
   (if (if (alike:sized $l 3) (if (alike:sized $r 3) (alike:sized $when 1) False) False)
     (let* (($p (index-atom $l 1)) ($q (index-atom $r 1)) ($s (car-atom $when)))
       (if (if (== (car-atom $l) (car-atom $r)) (if (alike:variable $p) (alike:variable $q) False) False)
         (if (if (alike:rest (index-atom $l 2)) (== (index-atom $l 2) (index-atom $r 2)) False)
           (if (if (alike:sized $s 4) (== (car-atom $s) step) False) (if (== $p (index-atom $s 2)) (== $q (index-atom $s 3)) False) False) False) False))
     False))
(= (alike:sized $x $n) (if (alike:term $x) (== (size-atom $x) $n) False))
(= (alike:rest $x) (if (alike:sized $x 2) (== (car-atom $x) @rest) False))
; {MEMBERS, ...rest} ~> {MEMBERS, ...rest}, where a member is (P $x ...) or
; a word such as (Tool), every $x ... on one side is on the other as well,
; and no variable is in two of them, since that would compare arguments.
; Without the rest the rule would count the members, and a place counts as
; two of them here.
(= (alike:shares $kinds $l $r)
   (if (== (alike:kind-of $kinds (car-atom $l)) bag)
     (if (if (alike:term $r) (== (car-atom $l) (car-atom $r)) False)
       (case (Both (alike:carried (cdr-atom $l)) (alike:carried (cdr-atom $r)))
         (((Both (Carried $xs $free $rest) (Carried $ys $bound $more))
            (if (if (== $rest None) False (== $rest $more)) (if (== (size-atom $xs) (size-atom $ys)) (alike:within $xs $ys) False) False))
          ($other False)))
       False) False))
(= (alike:within $xs $ys) (foldl-atom $xs True $ok $x (if $ok (alike:member $x $ys) False)))
(= (alike:carried $members)
   (foldl-atom $members (Carried () () None) $found $m
     (case $found
       (((Carried $xs $vars $rest)
          (if (not (alike:open $m)) (if (alike:word $m) $found No)
            (if (alike:rest $m) (if (== $rest None) (let $r (index-atom $m 1) (Carried $xs $vars $r)) No)
              (if (if (alike:term $m) (alike:fixed (car-atom $m)) False)
                (let* (($all (union-atom $vars (cdr-atom $m))) ($more (alike:add (cdr-atom $m) $xs)))
                  (if (alike:plain $all) (Carried $more $all $rest) No))
                No))))
        ($no No)))))
(= (alike:word $m) (if (alike:term $m) (if (== (size-atom $m) 1) (alike:fixed (car-atom $m)) False) (alike:symbol $m)))

; What a head is declared to be. The carriers bag, set and vec, and those of
; the compiler, are collections without a declaration.
(= (alike:kind-of $kinds $c)
   (foldl-atom $kinds
     (case $c ((bag bag) (set set) (vec vec) ((HashBag $s) bag) ((HashSet $s) set) ((Vec $s) vec) ($other None)))
     $found (Kind $d $k) (if (== $c $d) $k $found)))

; What the forms say: (Reading RULES FRAMES KINDS), or why they are refused.
; Whatever is not understood completely is refused, since a form that is
; passed over could be the one that matters. A frame is
;   (Through C)          a step in any member of C is a step of the whole
;   (Through C PORT)     the same for one port
;   (Into C PORT ARROW)  the same below the binders at this port, all of
;                        them if there are several in a row; ARROW has the
;                        sorts of their names, as far as the forms say
; One bag may have laws of its own: (Kind C (Flat UNIT)) if a bag in a bag is
; spliced, a bag of one is its member, and UNIT is the empty one.
(= (alike:read $forms)
   (let* (($kinds (foldl-atom $forms () $all $form (if (== (car-atom $form) collection) (alike:add (alike:kind $form) $all) $all)))
          ($lam (foldl-atom $forms None $word $form (case $form (((native-binder $w) $w) ($other $word))))))
     (foldl-atom $forms (if (alike:lawful $kinds) (Reading () () $kinds) (Refused Laws)) $state $form
       (case $state
         (((Reading $rules $frames $kinds)
            (case (car-atom $form)
              ((rewrite
                 (case (alike:rules $form)
                   ((None (Refused (Unknown $form)))
                    ($all
                      (foldl-atom (cdr-atom $all) $state $now $rule
                        (case $now
                          (((Reading $rs $fs $ks)
                             (case (alike:does $ks $rule)
                               ((Anywhere (Refused (Everywhere $form)))
                                ((Through $c) (let $more (alike:add (Through $c) $fs) (Reading $rs $more $ks)))
                                ((Through $c $i) (let $more (alike:add (Through $c $i) $fs) (Reading $rs $more $ks)))
                                ($does (let $more (alike:add $does $rs) (Reading $more $fs $ks))))))
                           ($refused $refused))))))))
               (context
                 (case (alike:frame $forms $lam $kinds $form)
                   ((None (Refused (Unknown $form)))
                    ($frame (let $more (alike:add $frame $frames) (Reading $rules $more $kinds))))))
               ($head (if (alike:member $head (alike:harmless)) $state (Refused (Unknown $form)))))))
          ($refused $refused))))))
; (context HEAD PORT), where PORT is a number or each, and (context HEAD PORT
; body) or (body SORT) for the way into a binder. Members without order have
; no numbers.
(= (alike:frame $forms $lam $kinds $form)
   (case $form
     (((context $c each) (if (alike:fixed $c) (Through $c) None))
      ((context $c $port)
        (if (if (alike:fixed $c) (if (== $c $lam) False (alike:member (alike:kind-of $kinds $c) (None vec))) False)
          (if (== (get-metatype $port) Grounded) (Through $c $port) None) None))
      ((context $c $port $body)
        (if (if (alike:fixed $c) (if (== $c $lam) False (== (alike:kind-of $kinds $c) None)) False)
          (if (== (get-metatype $port) Grounded)
            (case $body ((body (let $arrow (alike:arrow $forms $c $port Any) (Into $c $port $arrow)))
                         ((body $sort) (let $arrow (alike:arrow $forms $c $port (Arrow $sort Any)) (Into $c $port $arrow)))
                         ($other None))) None) None))
      ($other None))))
(= (alike:arrow $forms $c $port $otherwise)
   (foldl-atom $forms $otherwise $found $form
     (case $form
       (((congruence $d $p $arrow $body) (if (if (== $c $d) (== $p $port) False) $arrow $found))
        ((congruence $d $p $arrow) (if (if (if (== $c $d) (== $p $port) False) (alike:arrow-sort $arrow) False) $arrow $found))
        ($other $found)))))
; Whether steps go through to what stands at this port.
(= (alike:lets $frames $c $i $part)
   (if (alike:binder $part) (not (== (alike:into $frames $c $i) None))
     (if (alike:member (Through $c) $frames) True (alike:member (Through $c $i) $frames))))
(= (alike:into $frames $c $i)
   (foldl-atom $frames None $found $f (case $f (((Into $d $j $arrow) (if (if (== $c $d) (== $i $j) False) $arrow $found)) ($other $found)))))
; Forms that make no step of a term by themselves. A judgment is asked by
; a premise, and premises are looked at with their rule. The calculus takes
; no inference that concludes a step, and one firing at a time is the only
; way of stepping that it takes from a program with rewrites.
(= (alike:harmless) (native-binder step result-sort congruence telescope object-signature mode infer relation-step budget collection tcalc))
; (collection HEAD KIND OPTION ...), where KIND may be left out for bag, set
; and vec themselves, and an option is flatten, (unit T), (rest C), (sort S).
(= (alike:kind $form)
   (let* (($c (index-atom $form 1)) ($own (alike:kind-of () $c)) ($options (cdr-atom (cdr-atom $form)))
          ($named (if (== $options ()) False (alike:member (car-atom $options) (bag set vec))))
          ($kind (if $named (car-atom $options) $own)) ($flat (alike:member flatten $options))
          ($unit (foldl-atom $options None $u $o (case $o (((unit $w) $w) ($other $u)))))
          ($fine (foldl-atom (if $named (cdr-atom $options) $options) True $ok $o
                   (if $ok (case $o ((flatten True) ((unit $u) True) ((rest $s) True) ((sort $s) True) ($other False))) False))))
     (Kind $c
       (if (not $fine) Odd
         (if $flat (if (== $kind bag) (Flat $unit) Odd) (if (== $unit None) (if (== $kind None) Odd $kind) Odd))))))
(= (alike:lawful $kinds)
   (< (foldl-atom $kinds 0 $n (Kind $c $k) (if (alike:member $k (bag set vec)) $n (case $k (((Flat $u) (+ $n 1)) ($other 2))))) 2))

; Heads that turn into each other belong together: (Group WHERE SIZE SEEN
; HEADS) with WHERE either Anywhere or (In C), if rules for the members of
; C are among them, SIZE that of the places, head included, and SEEN True if
; some premise asks about the arguments. A head at which another rule
; starts is in no group, and neither is one that turns with two numbers of
; arguments.
(= (alike:links $rules)
   (foldl-atom $rules () $links $rule
     (case $rule
       (((Turns $n $s $l $r $when)
          (let* (($p (car-atom $l)) ($q (car-atom $r)) ($seen (alike:open $when)) ($k (size-atom $l))) (alike:add (Link $p $q $k $seen None) $links)))
        ((Shares $c $n $s $l $r $when)
          (foldl-atom (cdr-atom $l) $links $all $m
            (if (if (alike:open $m) (not (alike:rest $m)) False)
              (foldl-atom (cdr-atom $r) $all $more $m2
                (if (if (alike:open $m2) (if (alike:rest $m2) False (== (cdr-atom $m) (cdr-atom $m2))) False)
                  (let* (($p (car-atom $m)) ($q (car-atom $m2)) ($k (size-atom $m))) (alike:add (Link $p $q $k False $c) $more)) $more))
              $all)))
        ($other $links)))))
(= (alike:groups $rules $frames $kinds)
   (alike:linked-groups (alike:links $rules) (alike:looked $rules) $frames $kinds))
(= (alike:linked-groups $links $looked $frames $kinds)
   (let* (($joined
             (foldl-atom $links () $groups (Link $p $q $k $seen $c)
               (let* (($with (filter-atom $groups $g (alike:touches $g $p $q $k))) ($apart (filter-atom $groups $g (not (alike:touches $g $p $q $k))))
                      ($own (cons-atom $p (if (== $p $q) () (cons-atom $q ()))))
                      ((Merged $heads $any $in)
                         (let $where (if (== $c None) () (cons-atom $c ()))
                           (foldl-atom $with (Merged $own $seen $where) (Merged $hs $s $in) (Joined $hs2 $size $s2 $in2)
                             (let* (($a (alike:join $hs $hs2)) ($d (if $s True $s2)) ($e (alike:join $in $in2))) (Merged $a $d $e))))))
                 (alike:add (Joined $heads $k $any $in) $apart))))
          ($fine (filter-atom $joined $g (if (alike:sound $g $looked $frames $kinds) (alike:once $g $joined) False))))
     (map-atom $fine (Joined $heads $size $seen $in)
       (let $where (if (== $in ()) Anywhere (let $c (car-atom $in) (In $c))) (Group $where $size $seen $heads)))))
(= (alike:touches (Joined $heads $size $seen $in) $p $q $k) (if (== $size $k) (if (alike:member $p $heads) True (alike:member $q $heads)) False))
(= (alike:once (Joined $heads $size $seen $in) $joined)
   (foldl-atom $joined True $ok (Joined $others $size2 $seen2 $in2)
     (if $ok
       (if (if (== $size $size2) (== $heads $others) False) (alike:spelled-apart $heads)
         (foldl-atom $heads True $free $h (if $free (foldl-atom $others True $other $o (if $other (not (== (alike:text $h) (alike:text $o))) False)) False))) False)))
; A word and a text of the same spelling are two heads and would be one name.
(= (alike:spelled-apart $heads)
   (foldl-atom $heads True $ok $h
     (if $ok (== 1 (foldl-atom $heads 0 $n $o (if (== (alike:text $h) (alike:text $o)) (+ $n 1) $n))) False)))
; One collection at most, no other rule for its heads, no steps inside the
; arguments, no collection as a head, and none that a collection drops.
(= (alike:sound (Joined $heads $size $seen $in) $looked $frames $kinds)
   (if (if (< (size-atom $in) 2) (not (if $seen (not (== $in ())) False)) False)
     (foldl-atom $heads True $ok $h
       (if $ok (if (alike:member $h $looked) False (if (alike:framed $frames $h) False (if (alike:empty $kinds $h) False (== (alike:kind-of $kinds $h) None)))) False))
     False))
; Whether it is the empty bag of a collection with laws of its own.
(= (alike:empty $kinds $h)
   (foldl-atom $kinds False $yes (Kind $c $k) (if $yes True (case $k (((Flat $unit) (if (alike:term $unit) (== (car-atom $unit) $h) (== $unit $h))) ($other False))))))
(= (alike:framed $frames $h)
   (foldl-atom $frames False $yes $f (if $yes True (== (index-atom $f 1) $h))))
; The heads that have a rule of another kind: it starts there, or it takes
; such a member out of a collection, as a worker takes a tool.
(= (alike:looked $rules)
   (foldl-atom $rules () $all $rule
     (case $rule
       (((Starts $c $s $r) (alike:add $c $all))
        ((Shares $c $n $s $l $r $when)
          (foldl-atom (cdr-atom $l) $all $more $m (if (alike:open $m) $more (alike:add (if (alike:term $m) (car-atom $m) $m) $more))))
        ($other $all)))))
; Where rules start, other than those for members: nothing below is free.
(= (alike:starts $rules)
   (foldl-atom $rules () $all $rule
     (case $rule
       (((Starts $c $s $r) (alike:add $c $all))
        ((Turns $n $s $l $r $when) (alike:add (car-atom $l) $all))
        ($other $all)))))
(= (alike:sharing $rules)
   (foldl-atom $rules () $all $rule (case $rule (((Shares $c $n $s $l $r $when) (alike:add $c $all)) ($other $all)))))

; One thing is written in one way here, in the program and in every term.
; What there is to know about its words:
;   (Means P XS T)    an equation (P $x ...) = T defines P. T is a term with
;                     a head and the same variables XS, and P is not in it.
;                     So it is written out wherever P stands. In a program
;                     with sorts P always has the same number of parts
;   (Boxed C CARRIER) a constructor whose only part is a collection, such
;                     as (C ((HashBag "Term") x y)), is written (C x y)
;   (Between C)       a rule leads from here to another sort. The calculus
;                     allows that at the root of a term and in premises, but
;                     not below a frame, so no term may contain it here
;   (Binder W)        the word that abstractions can be written with
; The answer is (Words SAME FORMS), with the program in this way of writing.
; Equations that define nothing stay, so that they are refused.
(= (alike:words $given)
   (let* (((Found $means $rest) (alike:means $given)) ($plain (if (== $means ()) $rest (alike:spelled-out $means $rest)))
          ($same (alike:facts $means $plain)) ($forms (alike:in-boxes $same $plain)))
     (Words $same $forms)))
(= (alike:forms $given) (let (Words $same $forms) (alike:words $given) $forms))
(= (alike:facts $means $forms)
   (let $boxed (foldl-atom $forms $means $all $form
                 (if (== (car-atom $form) congruence)
                   (let $sort (index-atom $form 3)
                     (if (if (== (index-atom $form 2) 0) (if (alike:sized $sort 2) (alike:member (car-atom $sort) (HashBag HashSet Vec)) False) False)
                       (let $c (index-atom $form 1) (if (alike:always-boxed $forms $c $sort) (alike:add (Boxed $c $sort) $all) $all))
                       $all))
                   $all))
     (foldl-atom $forms $boxed $all $form
       (case (car-atom $form)
         ((native-binder (let $w (index-atom $form 1) (alike:add (Binder $w) $all)))
          (rewrite (foldl-atom (cdr-atom (cdr-atom $form)) $all $more $instance
                     (if (alike:sorted-between $instance) (let $c (alike:top (index-atom $instance 2)) (alike:add (Between $c) $more)) $more)))
          ($other $all))))))
(= (alike:sorted-between $instance)
   (if (alike:term $instance) (if (== (car-atom $instance) at) (alike:between (index-atom $instance 1)) False) False))
(= (alike:top $x) (if (alike:term $x) (car-atom $x) $x))

; The definitions among the equations, each without the words that others
; define: (Found MEANS FORMS), with the forms that are none. An equation
; without a sort, or in a program without sorts, is none: the calculus does
; not come to an end with it.
(= (alike:means $forms)
   (if (foldl-atom $forms False $yes $form (if $yes True (alike:member (car-atom $form) (result-sort telescope))))
     (let $sure (alike:abstractions $forms) (alike:means-by $sure $forms)) (Found () $forms)))
(= (alike:means-by $sure $forms)
   (foldl-atom $forms (Found () ()) (Found $means $rest) $form
     (let* ((($l $r) (case $form
                       (((equation $name (at $sort $a = $b)) (if (alike:open $sort) (None None) ($a $b)))
                        ($other (None None)))))
            ($x (alike:unfold $means (if $sure (alike:contracted $l) $l))) ($y (alike:unfold $means (if $sure (alike:contracted $r) $r))))
       (if (alike:defines $forms $x $y) (let $now (alike:define $means $x $y) (Found $now $rest))
         (if (alike:defines $forms $y $x) (let $now (alike:define $means $y $x) (Found $now $rest))
           (let $all (union-atom $rest (cons-atom $form ())) (Found $means $all)))))))
; Whether every part that is a function is an abstraction. Then the program
; has sorts, no constructor makes a function, and no name stands for one.
(= (alike:abstractions $forms)
   (let (Seen $sorted $fine)
        (foldl-atom $forms (Seen False True) (Seen $sorted $fine) $form
          (case (car-atom $form)
            ((result-sort (let $s (index-atom $form 2) (Seen True (if $fine (if (alike:open $s) False (not (alike:arrow-sort $s))) False))))
             (congruence (let $s (index-atom $form 3) (Seen $sorted (if $fine (alike:names-plain $s) False))))
             (telescope (Seen True False))
             ($other (Seen $sorted $fine)))))
     (if $sorted $fine False)))
(= (alike:arrow-sort $s) (if (alike:sized $s 3) (== (car-atom $s) Arrow) False))
(= (alike:names-plain $s)
   (if (alike:arrow-sort $s)
     (let $name (index-atom $s 1) (if (if (alike:open $name) True (alike:arrow-sort $name)) False (alike:names-plain (index-atom $s 2)))) True))
; (z. (@apply $f z)) is $f if $f is an abstraction, and so for several names
; in a row. For a function that is none, the calculus keeps the two apart.
(= (alike:contracted $x)
   (if (not (alike:term $x)) $x
     (let $y (map-atom $x $part (alike:contracted $part))
       (if (if (alike:binder $y) (alike:term (index-atom $y 1)) False)
         (let* ((($dotted $body) $y) ($k (- (size-atom $body) 1)) ($z (index-atom $body $k)) ($rest (map-atom (range-atom 0 $k) $i (index-atom $body $i))))
           (if (if (== (car-atom $body) @apply) (if (> $k 1) (if (alike:symbol $z) (== (str:concat (repr $z) ".") (repr $dotted)) False) False) False)
             (if (if (alike:variable (index-atom $body 1)) (not (alike:member $z $rest)) False) (if (== $k 2) (index-atom $body 1) $rest) $y)
             $y))
         $y))))
(= (alike:headed $x) (if (alike:term $x) (if (alike:binder $x) False (alike:fixed (car-atom $x))) False))
; Whether (P $x ...) = T is a definition. Nothing else is said about P: it is
; no judgment, no collection, no sort contains it, since the calculus takes
; sorts as they are written, and no frame speaks of it, or else T is (Q
; $x ...) and both have their sorts, and so always the same number of parts.
(= (alike:defines $forms $l $r)
   (if (if (alike:headed $l) (alike:headed $r) False)
     (let* (($p (car-atom $l)) ($xs (cdr-atom $l)))
       (if (if (alike:plain $xs) (if (alike:covers $xs $r) (not (alike:uses $p $r)) False) False)
         (if (if (alike:judged $forms $p) True (alike:sorted-by $forms $p)) False
           (if (alike:simple $forms $p False) True
             (if (== $xs (cdr-atom $r)) (if (alike:simple $forms $p True) (alike:simple $forms (car-atom $r) True) False) False)))
         False))
     False))
; Each of the variables, no other one, and none of the operations of the
; calculus.
(= (alike:covers $xs $t)
   (let $all (alike:letters $t)
     (if (== $all None) False (if (alike:within $xs $all) (alike:within $all $xs) False))))
(= (alike:letters $t)
   (if (alike:variable $t) (cons-atom $t ())
     (if (alike:term $t)
       (foldl-atom $t () $all $x (if (== $all None) None (let $more (alike:letters $x) (if (== $more None) None (alike:join $all $more)))))
       (if (str:starts-with (repr $t) "@") None ()))))
(= (alike:uses $p $t)
   (if (alike:term $t)
     (if (== (car-atom $t) $p) True (foldl-atom $t False $yes $x (if $yes True (alike:uses $p $x))))
     False))
(= (alike:judged $forms $p)
   (foldl-atom $forms False $yes $form
     (if $yes True (case (car-atom $form) ((infer (alike:says $form $p)) (mode (== (index-atom $form 1) $p)) ($other False))))))
; Sorts stand in the declarations, after at and sorts, and beside the
; variables of an inference.
(= (alike:sorted-by $forms $p)
   (foldl-atom $forms False $yes $form
     (if $yes True
       (if (alike:member (car-atom $form) (result-sort congruence context collection telescope object-signature mode))
         (alike:uses $p (cdr-atom (cdr-atom $form))) (alike:in-sorts $p $form)))))
(= (alike:in-sorts $p $x)
   (if (not (alike:term $x)) False
     (let $c (car-atom $x)
       (if (if (== $c at) (> (size-atom $x) 1) False) (if (alike:uses $p (index-atom $x 1)) True (alike:in-parts $p (cdr-atom (cdr-atom $x))))
         (if (== $c sorts) (alike:uses $p $x)
           (if (if (alike:variable $c) (== (size-atom $x) 2) False) (alike:uses $p (index-atom $x 1)) (alike:in-parts $p $x)))))))
(= (alike:in-parts $p $xs) (foldl-atom $xs False $yes $x (if $yes True (alike:in-sorts $p $x))))
(= (alike:says $form $p)
   (foldl-atom $form False $yes $x
     (if (if $yes True (not (alike:term $x))) $yes
       (if (== (car-atom $x) $p) True (if (alike:member (car-atom $x) (absent with)) (alike:says $x $p) False)))))
(= (alike:simple $forms $c $framed)
   (let (Seen $sorted $frames $listed)
        (foldl-atom $forms (Seen False False False) (Seen $s $f $l) $form
          (if (< (size-atom $form) 2) (Seen $s $f $l)
            (if (not (== (index-atom $form 1) $c)) (Seen $s $f $l)
              (case (car-atom $form) ((result-sort (Seen True $f $l)) (context (Seen $s True $l)) (collection (Seen $s $f True)) (native-binder (Seen $s $f True)) ($other (Seen $s $f $l)))))))
     (if (if $listed True (not (== (alike:kind-of () $c) None))) False (if $framed $sorted (not $frames)))))
; One more definition. Its bound variables get names that nothing else has,
; so that whatever is filled in keeps its own.
(= (alike:define $means $l $r)
   (let* ((($p $xs) (decons-atom $l)) ($mark (str:concat (str:concat "alike_" (repr (size-atom $means))) "_")) ($t (alike:marked $mark () $r))
          ($one (cons-atom (Means $p $xs $t) ()))
          ($old (map-atom $means $m (let* (((Means $q $ys $u) $m) ($v (alike:unfold $one $u))) (Means $q $ys $v)))))
     (union-atom $old $one)))
(= (alike:marked $mark $names $x)
   (if (alike:binder $x)
     (let* ((($dotted $body) $x) ($text (repr $dotted)) ($more (cons-atom $text $names)) ($new (parse (str:concat $mark $text))) ($below (alike:marked $mark $more $body)))
       (cons-atom $new (cons-atom $below ())))
     (if (alike:term $x) (map-atom $x $y (alike:marked $mark $names $y))
       (if (if (alike:symbol $x) (alike:member (str:concat (repr $x) ".") $names) False) (parse (str:concat $mark (repr $x))) $x))))
(= (alike:unfold $means $x)
   (if (if (== $means ()) True (not (alike:term $x))) $x
     (let* (($parts (map-atom $x $y (alike:unfold $means $y))) ($p (car-atom $parts))
            ($found (foldl-atom $means None $f $m (let (Means $q $xs $t) $m (if (== $p $q) $m $f)))))
       (if (== $found None) $parts (let (Means $q $xs $t) $found (alike:filled $xs (cdr-atom $parts) $t))))))
(= (alike:filled $xs $args $t)
   (if (alike:term $t) (map-atom $t $y (alike:filled $xs $args $y))
     (if (alike:variable $t)
       (foldl-atom (range-atom 0 (size-atom $xs)) $t $found $i (if (== $t (index-atom $xs $i)) (index-atom $args $i) $found)) $t)))
; The program without the words that are defined. What is declared about P
; is said of Q if P is only another name for it, and of nothing otherwise.
(= (alike:spelled-out $means $forms)
   (foldl-atom $forms () $all $form
     (if (alike:member (car-atom $form) (result-sort congruence context collection telescope))
       (let* (($c (index-atom $form 1))
              ($name (foldl-atom $means $c $found $m
                       (let (Means $p $xs $t) $m (if (not (== $p $c)) $found (if (== $xs (cdr-atom $t)) (car-atom $t) None))))))
         (if (== $name None) $all
           (let $new (map-atom (range-atom 0 (size-atom $form)) $i
                       (if (== $i 1) $name (let $part (index-atom $form $i) (if (== $i 0) $part (alike:unfold $means $part)))))
             (alike:add $new $all))))
       (let $new (alike:unfold $means $form)
         (case $new
           (((equation $name (at $sort $l = $r)) (if (== $l $r) $all (alike:add $new $all)))
            ($other (alike:add $new $all))))))))

; The constructor has one part, which is written out as this collection
; wherever it occurs in the rules, or stands as a variable. Nothing else has
; this sort and nothing happens to such a collection by itself: then a part
; of this sort always is one.
(= (alike:always-boxed $forms $c $carrier)
   (foldl-atom $forms True $ok $form
     (if (not $ok) False
       (case (car-atom $form)
         ((result-sort (not (== (index-atom $form 2) $carrier)))
          (telescope (not (alike:inside $carrier $form)))
          (context (if (== (index-atom $form 1) $c) False (if (== (index-atom $form 1) $carrier) False (not (alike:inside $carrier (cdr-atom (cdr-atom (cdr-atom $form))))))))
          (collection (not (== (index-atom $form 1) $carrier)))
          (congruence
            (if (== (index-atom $form 1) $carrier) False
              (if (== (index-atom $form 1) $c) (if (== (index-atom $form 2) 0) (== (index-atom $form 3) $carrier) False)
                (if (== (index-atom $form 3) $carrier) True (not (alike:inside $carrier (index-atom $form 3)))))))
          (rewrite
            (foldl-atom (cdr-atom (cdr-atom $form)) (alike:boxes $form $c $carrier) $fine $instance
              (if $fine (if (alike:term $instance) (not (alike:begins-at $instance $carrier)) True) False)))
          ($other (alike:boxes $form $c $carrier)))))))
(= (alike:inside $x $y)
   (if (== $x $y) True (if (alike:term $y) (foldl-atom $y False $yes $z (if $yes True (alike:inside $x $z))) False)))
; Whether the left or the right side of an instance is such a collection.
(= (alike:begins-at $instance $carrier)
   (let $sides (if (== (car-atom $instance) at) (cdr-atom (cdr-atom $instance)) $instance)
     (foldl-atom $sides False $yes $side (if $yes True (if (alike:term $side) (== (car-atom $side) $carrier) False)))))
(= (alike:boxes $x $c $carrier)
   (if (alike:term $x)
     (let* ((($head $parts) (decons-atom $x))
            ($here (if (== $head $c)
                     (if (== (size-atom $parts) 1)
                       (let $part (car-atom $parts) (if (alike:variable $part) True (if (alike:term $part) (== (car-atom $part) $carrier) False))) False) True)))
       (if $here (foldl-atom $x True $ok $y (if $ok (alike:boxes $y $c $carrier) False)) False))
     True))
(= (alike:carrier $same $c) (foldl-atom $same None $found $s (case $s (((Boxed $d $carrier) (if (== $c $d) $carrier $found)) ($other $found)))))
; A term in this way of writing.
(= (alike:renamed $same $x) (alike:boxed $same (alike:meant $same $x)))
(= (alike:meant $same $x) (let $means (filter-atom $same $m (== (car-atom $m) Means)) (alike:unfold $means $x)))
(= (alike:boxed $same $x)
   (if (alike:term $x)
     (let* ((($c $rest) (decons-atom $x)) ($d (if (alike:term $c) (alike:boxed $same $c) $c))
            ($carrier (alike:carrier $same $d))
            ($parts (if (== $carrier None) $rest
                      (if (not (== (size-atom $rest) 1)) $rest
                        (let $part (car-atom $rest)
                          (if (alike:variable $part) (cons-atom (cons-atom @rest (cons-atom $part ())) ())
                            (if (alike:term $part) (if (== (car-atom $part) $carrier) (cdr-atom $part) $rest) $rest)))))))
       (cons-atom $d (map-atom $parts $y (alike:boxed $same $y))))
     $x))
; Back again, as the program writes it. Definitions stay written out.
(= (alike:written $same $x)
   (if (alike:term $x)
     (let* ((($c $rest) (decons-atom $x)) ($parts (map-atom $rest $y (alike:written $same $y))) ($carrier (alike:carrier $same $c)))
       (if (== $carrier None) (cons-atom $c $parts) (cons-atom $c (cons-atom (cons-atom $carrier $parts) ()))))
     $x))
(= (alike:in-boxes $same $forms)
   (foldl-atom $forms () $all $form
     (if (alike:member (car-atom $form) (result-sort congruence context collection telescope))
       (let* (($c (index-atom $form 1)) ($carrier (alike:carrier $same $c)))
         (alike:add
           (if (if (== $carrier None) False (== (car-atom $form) congruence))
             (let* (($kind (alike:kind-of () $carrier)) ($sort (alike:sort-of $forms $c)))
               (quote (collection $c $kind (rest $carrier) (sort $sort))))
             $form) $all))
       (let $new (alike:boxed $same $form) (alike:add $new $all)))))

; The plan for a program: (Plan SAME GROUPS STARTS SHARING FRAMES KINDS
; PROGRAM), where PROGRAM has the rules for the bags as well. The term is
; asked for its sort only. The calculus has to accept the program as it
; stands, since what is wrong with an equation is not seen any more when it
; is written out, and the term has to be one by the sorts alone. With the
; equations this question could take very long: the calculus looks at every
; way to write the term, and n words can be written in 2^n ways.
(= (alike:plan $given $term)
   (if (alike:page? $given) (alike:typed-plan $given $term)
     (if (if (alike:unreadable $given) True (alike:odd $term)) (Refused Names)
       (if (not (alike:accepted $given $term)) (Refused Program)
         (let* (((Words $same $forms) (alike:words $given)) ($head (alike:top (alike:renamed $same $term)))) (alike:plan-of $same $forms $head))))))
(= (alike:accepted $program $term)
   (if (alike:has-telescope $program)
     ; A fresh dummy rule alone does not force the calculus to check the
     ; result of a dependent application. Also ask for a complete step of
     ; the original rules, with a separate admission budget.
     (let $full (alike:roomy (filter-atom $program $f (not (== (car-atom $f) budget))))
       (if (== (alike:steps $full $term) None) False
         (not (== (alike:steps (alike:sorts-only $program "alike sort") $term) None))))
     (alike:ordinary-program $program $term)))
(= (alike:ordinary-program $program $term)
   (let* (($state (cons-atom $term ())) ($found (transform:step $program "" $state)))
     (case (index-atom $found (- (size-atom $found) 1))
       (((stepped $n $finished)
          (let $sort (alike:sort-of $program (alike:top $term)) (if (== $sort None) True (not (== (alike:steps (alike:sorts-only $program $sort) $term) None)))))
        ($other False)))))
; The declarations alone, with one rule that never applies: without any the
; calculus does not look at sorts. A budget of the program is for its runs.
(= (alike:sorts-only $program $sort)
   (union-atom (filter-atom $program $form (not (alike:member (car-atom $form) (rewrite equation budget))))
     (quote ((budget 10000000) (result-sort "alike none" $sort) (rewrite "alike none" (at $sort ("alike none") ~> ("alike none")))))))
; A telescope can supply ordinary port sorts only when no later field or
; result mentions the name bound by an earlier Pi. Keep the actual telescope
; in the executed program. This view is for frames and new hole heads only.
(= (alike:has-telescope $forms)
   (foldl-atom $forms False $yes $f (if $yes True (== (car-atom $f) telescope))))
(= (alike:signature $forms)
   (foldl-atom $forms () $all $f
     (let $fields (case $f (((telescope $c $type) (alike:fields $c $type 0)) ($other None)))
       (union-atom $all (if (== $fields None) (cons-atom $f ()) $fields)))))
(= (alike:fields $c $type $i)
   (case $type
     (((result $s) (quote ((result-sort $c $s))))
      ((Pi $s $scope)
       (if (alike:binder $scope)
         (let ($name $rest) $scope
           (if (alike:mentions $rest (repr $name)) None
             (let $more (alike:fields $c $rest (+ $i 1))
               (if (== $more None) None (cons-atom (quote (congruence $c $i $s)) $more))))) None))
      ($other None))))
(= (alike:mentions $x $name)
   (if (alike:term $x)
     (foldl-atom $x False $yes $y (if $yes True (alike:mentions $y $name)))
     (if (alike:symbol $x) (== (str:concat (repr $x) ".") $name) False)))
(= (alike:plan-of $same $forms $head)
   (let $view (if (alike:has-telescope $forms) (alike:signature $forms) $forms)
     (alike:plan-with $same $forms $head $view)))
(= (alike:plan-with $same $forms $head $view)
   (case (alike:read $view)
     (((Reading $rules $frames $kinds)
        (let* (($groups (alike:groups $rules $frames $kinds)) ($starts (alike:starts $rules)) ($sharing (alike:sharing $rules))
               ($sort (alike:sort-of $view $head)))
          (if (alike:needs-whole $view $sort $frames $starts $groups)
            (let* (($local (filter-atom $same $m (not (== (car-atom $m) Between))))
                   ($facts (cons-atom (Dependent) $local)) ($program (alike:roomy $forms)))
              (Plan $facts () () () $frames $kinds $program))
            (if (alike:leads-between $same $rules) (Refused Sorts)
              (let* (($more (alike:more $view $rules $frames $groups $sort)) ($program (union-atom (alike:roomy $forms) $more)))
                (Plan $same $groups $starts $sharing $frames $kinds $program))))))
      ($refused $refused))))
; A dependent port cannot be detached: its siblings may determine its
; type or be typed by its value. Index families used only in closed
; premises do not prevent compression of an independent term language.
(= (alike:needs-whole $view $sort $frames $starts $groups)
   (foldl-atom $view False $yes $f
     (if $yes True
       (if (== (car-atom $f) telescope)
         (let $c (index-atom $f 1)
           (if (== $sort None) True
             (if (alike:framed $frames $c) True
               (if (alike:member $c $starts) True (alike:inside $c $groups)))))
         False))))
; A rule that makes something from which another one leads to another sort.
(= (alike:leads-between $same $rules)
   (foldl-atom $rules False $yes $rule
     (if $yes True
       (case $rule
         (((Turns $n $s $l $r $when) (alike:jumps $same $r))
          ((Shares $c $n $s $l $r $when) (alike:jumps $same $r))
          ((Starts $c $s $r) (if (alike:between $s) False (alike:jumps $same $r))))))))
(= (alike:jumps $same $x)
   (foldl-atom $same False $yes $w (if $yes True (case $w (((Between $c) (alike:inside $c $x)) ($other False))))))
; What a term must not contain, and the program neither: names that are
; made here, variables that are written as numbers, abstractions that are
; written with a word, a bound name at the head of a term, and the number
; -0.0, which is another one than 0.0 for the calculus and not for Relay.
; Only the program may contain a constant of the calculus such as @apply,
; which has to be performed first. And a term must not contain a head from
; which a rule leads to another sort, nor a constructor that is always
; written with a collection and is not.
(= (alike:strange $same $x) (if (alike:odd $x) True (alike:misplaced $same (alike:meant $same $x))))
(= (alike:odd $x) (alike:odd-below None () $x))
(= (alike:unreadable $forms)
   (let $words (foldl-atom $forms () $all $form (case $form (((native-binder $w) (cons-atom $w $all)) ($other $all))))
     (foldl-atom $forms False $yes $form (if $yes True (alike:odd-below $words () $form)))))
; A checked term returned by a lift can re-enter the typed reader.
; A generated name is usable only inside its own lexical binder.
(= (alike:odd-below $words $names $x)
   (if (alike:binder $x)
     (let* ((($dotted $body) $x) ($more (cons-atom (repr $dotted) $names)))
       (if (if (== $words Typed) False (alike:reserved $dotted)) True
           (alike:odd-below $words $more $body)))
     (if (alike:term $x)
       (let $c (car-atom $x)
         (if (if (alike:symbol $c) (if (alike:member (str:concat (repr $c) ".") $names) True
                (if (or (== $words None) (== $words Typed)) False (alike:member $c $words))) False) True
           (foldl-atom $x False $yes $y (if $yes True (alike:odd-below $words $names $y)))))
       (if (alike:variable $x) False
         (if (alike:reserved $x)
           (not (and (== $words Typed) (and (alike:symbol $x) (alike:member (str:concat (repr $x) ".") $names))))
           (let $text (repr $x)
             (if (str:starts-with $text "@") (or (== $words None) (== $words Typed))
                (if (str:starts-with $text "^") True (== $text "-0.0")))))))))
(= (alike:misplaced $same $x)
   (if (alike:term $x)
     (if (foldl-atom $same False $yes $w
           (if $yes True
             (case $w
               (((Binder $word) (== (car-atom $x) $word))
                ((Between $c) (== (car-atom $x) $c))
                ((Boxed $c $carrier) (if (== (car-atom $x) $c) (not (if (alike:sized $x 2) (alike:carries $carrier (index-atom $x 1)) False)) False))
                ($other False))))) True
       (foldl-atom $x False $yes $y (if $yes True (alike:misplaced $same $y))))
     False))
(= (alike:carries $carrier $x) (if (alike:term $x) (== (car-atom $x) $carrier) False))
; Names that are made here and must not be used already: bound variables
; are called alike_0, alike_1 and so on, and the rest are strings with a
; blank in them, "is P", "here P", "hole of P", "under binders", "alike RULE".
(= (alike:reserved $x)
   (if (alike:term $x) (foldl-atom $x False $yes $y (if $yes True (alike:reserved $y)))
     (if (alike:variable $x) False
       (let $text (repr $x)
         (foldl-atom ("alike" "\"is " "\"here " "\"hole of " "\"under " "\"alike ") False $yes $begins (if $yes True (str:starts-with $text $begins)))))))
(= (alike:group-of $groups $place)
   (let* (($head (car-atom $place)) ($n (size-atom $place)))
     (foldl-atom $groups None $found (Group $where $size $seen $heads)
       (if (if (== $n $size) (alike:member $head $heads) False) (Group $where $size $seen $heads) $found))))
(= (alike:hole $heads) (str:concat "hole of " (alike:text (car-atom $heads))))
; What the rules see of a place: ("is P") in the bag of heads, and
; ("here P") in a collection whose members share.
(= (alike:shown $word $groups $place)
   (if (alike:term $place)
     (case (alike:group-of $groups $place)
       ((None $place)
        ((Group $where $size $seen $heads) (cons-atom (str:concat $word (alike:text (car-atom $place))) (if $seen (cdr-atom $place) ())))))
     $place))
(= (alike:more $forms $rules $frames $groups $sort)
   (let* (($typed (not (== $sort None)))
          ($moves
             (foldl-atom $rules () $all $rule
               (case $rule
                 (((Turns $n $s $l $r $when)
                    (case (alike:group-of $groups $l)
                      ((None $all)
                       ((Group $where $size $seen $heads)
                         (let* (($p (alike:shown "is " $groups $l)) ($q (alike:shown "is " $groups $r)) ($from (alike:crowd $p $t $rest)) ($to (alike:crowd $q $t $rest))
                                ($now (alike:add (alike:write "alike " $n (size-atom $all) $sort $from $to $when) $all)))
                           (case $where
                             (((In $c)
                                (if (alike:member (Through $c) $frames)
                                  (let* (($p2 (alike:shown "here " $groups $l)) ($q2 (alike:shown "here " $groups $r)) ($end (cons-atom (cons-atom @rest (cons-atom $rest ())) ()))
                                         ($from2 (cons-atom $c (cons-atom $p2 $end))) ($to2 (cons-atom $c (cons-atom $q2 $end))))
                                    (alike:add (alike:write "alike here " $n (size-atom $now) (if $typed (alike:sort-of $forms $c) None) $from2 $to2 $when) $now))
                                  $now))
                              ($anywhere $now))))))))
                  ((Shares $c $n $s $l $r $when)
                    (let* (($own (filter-atom $groups $g (let (Group $where $size $seen $heads) $g (== $where (In $c)))))
                           ($ls (map-atom (cdr-atom $l) $m (alike:shown "here " $own $m))) ($rs (map-atom (cdr-atom $r) $m (alike:shown "here " $own $m)))
                           ($from (cons-atom $c $ls)) ($to (cons-atom $c $rs)))
                      (if (== $from $l) $all (alike:add (alike:write "alike " $n (size-atom $all) $s $from $to $when) $all))))
                  ($other $all)))))
          ($names (if $typed (alike:declared $forms $groups $sort) (quote ((collection alike:Heads bag))))))
     (union-atom $names (union-atom (quote ((context alike:Crowd 1))) $moves))))
(= (alike:crowd $member $term $rest)
   (quote (alike:Crowd (alike:Heads $member (@rest $rest)) $term)))
(= (alike:write $word $name $k $sort $from $to $when)
   (let $n (str:concat (str:concat $word (alike:text $name)) (str:concat " " (repr $k)))
     (if (== $when ())
       (if (== $sort None) (quote (rewrite $n $from ~> $to)) (quote (rewrite $n (at $sort $from ~> $to))))
       (let $c (cons-atom when $when)
         (if (== $sort None) (quote (rewrite $n $from ~> $to $c)) (quote (rewrite $n (at $sort $from ~> $to $c))))))))
(= (alike:sort-of $forms $c)
   (foldl-atom $forms None $found $form
     (if (< (size-atom $form) 3) $found
       (if (not (== (index-atom $form 1) $c)) $found
         (case (car-atom $form)
           ((result-sort (index-atom $form 2))
            (collection (foldl-atom $form $found $s $option (if (if (alike:sized $option 2) (== (car-atom $option) sort) False) (index-atom $option 1) $s)))
            ($other $found)))))))
; Sorts for the new constructors, copied from those of the places.
(= (alike:declared $forms $groups $sort)
   (foldl-atom $groups
     (quote ((result-sort alike:Crowd $sort) (congruence alike:Crowd 0 alike:Heads) (congruence alike:Crowd 1 $sort)
             (result-sort alike:Heads alike:Heads) (collection alike:Heads bag (rest (HashBag alike:Head)) (sort alike:Heads))))
     $all (Group $where $size $seen $heads)
     (let* (($first (car-atom $heads)) ($hole (alike:hole $heads)) ($its (alike:sort-of $forms $first))
            ($place (cons-atom (quote (result-sort $hole $its)) (alike:ports $forms $first $hole)))
            ($shown (foldl-atom $heads () $more $h
                      (let* (($is (str:concat "is " (alike:text $h))) ($here (str:concat "here " (alike:text $h))) ($s (alike:sort-of $forms $h))
                             ($one (cons-atom (quote (result-sort $is alike:Head)) (if $seen (alike:ports $forms $h $is) ())))
                             ($two (if (== $where Anywhere) $one (cons-atom (quote (result-sort $here $s)) $one))))
                        (union-atom $more $two)))))
       (union-atom $all (union-atom $place $shown)))))
(= (alike:ports $forms $c $new)
   (foldl-atom $forms () $all $form
     (case $form
       (((congruence $d $port $s) (if (== $c $d) (alike:add (quote (congruence $new $port $s)) $all) $all))
        ((congruence $d $port $s $body) (if (== $c $d) (alike:add (quote (congruence $new $port $s $body)) $all) $all))
        ($other $all)))))

; A term taken apart: (alike:Crowd HEADS TERM). Bound variables get their
; names from their depth, and the members of a collection without order
; are sorted, so that two terms which mean the same are the same here.
; alike:given is for a term as somebody writes it.
(= (alike:given $plan $term)
   (if (alike:typed? $plan) (alike:project $plan $term)
     (if (not (== (car-atom $plan) Plan)) $plan
       (let $x (alike:clean $plan () (alike:renamed (index-atom $plan 1) $term)) (alike:apart $plan $x)))))
(= (alike:apart $plan $term) (alike:gather $plan () $term))
(= (alike:gather $plan $heads $term)
   (let* (((Bare $skeleton $more) (alike:bare $plan () True $term)) ($all (sort-atom (union-atom $heads $more))) ($bag (cons-atom alike:Heads $all)))
     (alike:Crowd $bag $skeleton)))
(= (alike:bare $plan $names $free $given)
   (if (not (alike:term $given)) (let $y (alike:named $names $given) (Bare $y ()))
     (if (alike:binder $given) (alike:bare-body $plan $names False $given)
     (let* (((Plan $same $groups $starts $sharing $frames $kinds $program) $plan) ($x $given) ($c (car-atom $given)) ($group (alike:group-of $groups $x)))
       (case $group
         ((None (alike:bare-node $plan $names (if $free (not (alike:member $c $starts)) False) $x))
          ((Group $where $size $seen $heads)
            (let* (((Bare $place $none) (alike:bare-node $plan $names False $x)) ($own (cdr-atom $place)))
              (if (if $free (if $seen (not (alike:reserved $own)) True) False)
                (let* (($hole (cons-atom (alike:hole $heads) $own)) ($is (alike:shown "is " $groups $place)) ($one (cons-atom $is ()))) (Bare $hole $one))
                (Bare $place ()))))))))))
(= (alike:bare-node $plan $names $free $x)
   (let* (((Plan $same $groups $starts $sharing $frames $kinds $program) $plan) (($c $args) (decons-atom $x)) ($kind (alike:kind-of $kinds $c))
          ((Bare $parts $heads)
             (foldl-atom (range-atom 0 (size-atom $args)) (Bare () ()) (Bare $done $all) $i
               (let* (($arg (index-atom $args $i))
                      ($in (if $free (if (== $kind set) False (alike:lets $frames $c $i $arg)) False))
                      ($own (if (if $free (alike:member $c $sharing) False) (alike:belongs $groups $c $arg) False))
                      ((Bare $part $more) (if (alike:binder $arg) (alike:bare-body $plan $names $in $arg) (alike:bare $plan $names (if $own False $in) $arg)))
                      ($members (if $own (alike:split $groups $part) (cons-atom $part ())))
                      ($now (union-atom $done $members)) ($both (union-atom $all $more)))
                 (Bare $now $both))))
          ($whole (case $kind
                    (((Flat $unit) (alike:spliced $c $unit $parts))
                     (bag (let $sorted (sort-atom $parts) (cons-atom $c $sorted)))
                     (set (let $sorted (sort-atom (alike:join () $parts)) (cons-atom $c $sorted)))
                     ($other (cons-atom $c $parts))))))
     (Bare $whole $heads)))
(= (alike:spliced $c $unit $parts)
   (let $all (foldl-atom $parts () $list $p
               (if (== $p $unit) $list
                 (if (if (alike:term $p) (== (car-atom $p) $c) False) (union-atom $list (cdr-atom $p)) (union-atom $list (cons-atom $p ())))))
     (if (== (size-atom $all) 1) (car-atom $all)
       (if (if (== $all ()) (not (== $unit None)) False) $unit (let $sorted (sort-atom $all) (cons-atom $c $sorted))))))
; A binder is (x. BODY): its name ends with a dot. A frame leads into a row
; of binders, down to what is below the last one.
(= (alike:binder $x)
   (if (if (alike:term $x) (== (size-atom $x) 2) False) (alike:dotted (car-atom $x)) False))
(= (alike:dotted $x)
   (if (alike:symbol $x)
     (let* (($parts (str:split "." (repr $x))) ($n (size-atom $parts))) (if (< $n 2) False (== (index-atom $parts (- $n 1)) ""))) False))
(= (alike:bare-body $plan $names $free $x)
   (let* ((($dotted $body) $x) ($depth (repr (size-atom $names))) ($name (parse (str:concat "alike_" $depth)))
          ($text (repr $dotted)) ($more (union-atom $names (cons-atom (Name $text $name) ())))
          ((Bare $part $heads) (if (alike:binder $body) (alike:bare-body $plan $more $free $body) (alike:bare $plan $more $free $body)))
          ($new (parse (str:concat (str:concat "alike_" $depth) "."))) ($whole (cons-atom $new (cons-atom $part ()))))
     (Bare $whole $heads)))
(= (alike:named $names $x)
   (if (if (== $names ()) False (alike:symbol $x))
     (let $dotted (str:concat (repr $x) ".") (foldl-atom $names $x $found (Name $text $name) (if (== $text $dotted) $name $found)))
     $x))
; A place in a collection whose members share is two members of it.
(= (alike:belongs $groups $c $part)
   (if (alike:term $part)
     (case (alike:group-of $groups $part) (((Group (In $d) $size $seen $heads) (== $c $d)) ($other False))) False))
(= (alike:split $groups $part)
   (let* (((Group $where $size $seen $heads) (alike:group-of $groups $part)) ($is (alike:shown "here " $groups $part))
          ($hole (cons-atom (alike:hole $heads) (cdr-atom $part))))
     (cons-atom $is (cons-atom $hole ()))))

; One step may take more work than the calculus allows by default, for
; instance in a large bag. A budget that the program names is respected.
(= (alike:roomy $forms)
   (if (foldl-atom $forms False $yes $form (if $yes True (== (car-atom $form) budget))) $forms
     (union-atom $forms (quote ((budget 10000000))))))

; What one step of the calculus can lead to: (Steps TERM ...), or None if
; it did not finish.
(= (alike:steps $program $term)
   (if (alike:page? $program) (alike:observed-steps $program $term)
     (let* (($state (cons-atom $term ())) ($found (transform:step $program "" $state)) ($end (index-atom $found (- (size-atom $found) 1))))
       (case $end
         (((stepped (successors $n) (finished true))
            (let $all (foldl-atom $found () $list $part
                        (case $part (((successor $next) (union-atom $list (cons-atom $next ()))) ($other $list))))
              (cons-atom Steps $all)))
          ($other None))))))
; The map of all terms taken apart. After a step that changed more than the
; bag of heads, the term is taken apart again: a new place may stand there.
(= (alike:map $plan)
   (if (alike:member (Dependent) (index-atom $plan 1))
     (Asked (fn state
       (let (alike:Crowd $bag $term) state
         (case (alike:steps (index-atom $plan 7) $term)
           ((None Silence)
            ($steps (map-atom (cdr-atom $steps) $t (alike:apart $plan $t))))))))
     (alike:class-map $plan)))
(= (alike:class-map $plan)
   (Asked (fn state
     (let (Plan $same $groups $starts $sharing $frames $kinds $program) $plan
       (case (alike:steps $program state)
         ((None Silence)
          ($steps
            (foldl-atom (cdr-atom $steps) () $all $next
              (let* (((alike:Crowd $h $t) $next) ((alike:Crowd $h0 $t0) state) ($heads (cdr-atom $h)))
                (alike:add (if (== $t $t0) (let* (($sorted (sort-atom $heads)) ($bag (cons-atom alike:Heads $sorted))) (alike:Crowd $bag $t))
                             (alike:gather $plan $heads $t)) $all))))))))))
; Can a term be reached that has the places of the goal, up to an exchange
; of places that are alike? The answer is a report of module reach.
(= (alike:search $plan $start $goal $budget)
   (if (alike:typed? $plan) (alike:typed-query $plan $start $goal (Search $budget))
     (case $plan
       (((Refused $why) $plan)
        ((Invalid $why) $plan)
        ((Pending $why) $plan)
        ($fine (let (Plan $same $groups $starts $sharing $frames $kinds $program) $plan
                 (if (if (alike:strange $same $start) True (alike:strange $same $goal)) (Refused Names)
                   (reach:explore (alike:map $plan) (alike:given $plan $start) (alike:given $plan $goal) $budget))))))))
; The check reads the program itself, and so do the two below. It refuses
; what the search refuses.
(= (alike:read-again $forms $start $goal)
   (if (if (alike:has-telescope $forms) (not (alike:accepted $forms $goal)) False)
     (Refused Program) (alike:read-endpoints $forms $start $goal)))
(= (alike:read-endpoints $forms $start $goal)
   (case (alike:plan $forms $start)
     (((Plan $same $groups $starts $sharing $frames $kinds $program)
        (if (if (alike:strange $same $start) True (alike:strange $same $goal)) (Refused Names) (Plan $same $groups $starts $sharing $frames $kinds $program)))
      ($refused $refused))))
(= (alike:check $forms $start $goal $report)
   (if (alike:page? $forms) (alike:typed-check $forms $start $goal (Review $report))
     (let $plan (alike:read-again $forms $start $goal)
       (if (== (car-atom $plan) Refused) (Rejected $plan)
         (reach:check (alike:map $plan) (alike:given $plan $start) (alike:given $plan $goal) $report)))))

; The same way taken by the term itself, by steps of the program as it was
; given: (Lifted TERM ...). Of what can follow, one is always the next one
; up to an exchange. The last term is the goal up to an exchange.
(= (alike:lift $forms $start $path)
   (if (== (reach:kind $path) Path) (alike:lifted $forms $start $path) (NoWay $path)))
(= (alike:lifted $forms $start $path)
   (if (alike:page? $forms) (alike:typed-lift $forms $start $path)
     (let* (($plan (alike:plan $forms $start)) ((Plan $same $groups $starts $sharing $frames $kinds $more) $plan) ($program (alike:roomy (alike:forms $forms))) ($first (alike:renamed $same $start)))
       (map-atom (alike:lift-by $program $plan $first $path) $x (alike:written $same $x)))))
(= (alike:lift-by $program $plan $start $path)
   (foldl-atom (cdr-atom (cdr-atom $path)) (Lifted $start) $run $next
     (if (== (car-atom $run) Stuck) $run
       (let* (($now (index-atom $run (- (size-atom $run) 1))) ($steps (alike:steps $program $now)))
         (if (== $steps None) (Stuck $now)
           (let $fitting (filter-atom (cdr-atom $steps) $s (== (alike:apart $plan $s) $next))
             (if (== $fitting ()) (Stuck $now) (union-atom $run (cons-atom (car-atom $fitting) ())))))))))

; Whether a term itself can be reached, with each place where it is. What
; holds the parts of a term lets them go their own ways, so each part is
; followed alone, and the members of a bag are given to those of the goal.
; The answer is one of
;   (Path TERM ...)   the walk, with bound variables named by their depth
;   (Never PAIR ...)  what cannot become what, closed under every step
;   Unknown           the budget, which is for each part, was not enough, or
;                     the calculus did not finish a step or read the program
; A pair is (Not UNDER HERE PART GOAL), where UNDER has the sort of each
; name that is bound above, or Any if the program has no sorts. HERE says
; what happens to an abstraction in this place: it stays as it is if HERE
; is None. Otherwise steps go on below it, and HERE is its sort, or Any. If
; members X of a bag have too few members of the goal to become, that is
; (Crowded UNDER PART GOAL X).
(= (alike:exact $plan $start $goal $budget)
   (if (alike:typed? $plan) (alike:typed-query $plan $start $goal (Exact $budget))
     (case $plan
       (((Refused $why) $plan)
        ((Invalid $why) $plan)
        ((Pending $why) $plan)
        ($fine (let (Plan $same $groups $starts $sharing $frames $kinds $program) $plan
                 (if (if (alike:strange $same $start) True (alike:strange $same $goal)) (Refused Names)
                   (let $s (alike:clean $plan () (alike:renamed $same $start))
                     (if (== (alike:steps $program $s) None) Unknown
                       (alike:way $plan () None $s (alike:clean $plan () (alike:renamed $same $goal)) $budget))))))))))
; The term as it is, but for the names of bound variables and the order of
; members that have none.
(= (alike:clean $plan $names $term)
   (let* (((Plan $same $groups $starts $sharing $frames $kinds $program) $plan) ((Bare $clean $none) (alike:bare (Plan $same () $starts $sharing $frames $kinds $program) $names False $term)))
     $clean))
; How a head holds its parts: Alone if no rule starts there and each part
; has its port, Beside in a bag. The rest moves as a whole.
(= (alike:holds $plan $x)
   (if (alike:member (Dependent) (index-atom $plan 1)) Whole (alike:holds-by-head $plan $x)))
(= (alike:holds-by-head $plan $x)
   (if (not (alike:term $x)) Alone
     (let* (((Plan $same $groups $starts $sharing $frames $kinds $program) $plan) ($c (car-atom $x)) ($kind (alike:kind-of $kinds $c)))
       (if (if (alike:member $c $starts) True (alike:member $c $sharing)) Whole
         (case $kind ((None Alone) (vec Alone) (bag Beside) ($other Whole)))))))
(= (alike:like $s $v)
   (if (if (alike:term $s) (alike:term $v) False) (if (== (car-atom $s) (car-atom $v)) (== (size-atom $s) (size-atom $v)) False) False))
(= (alike:port $plan $c $i $part)
   (let (Plan $same $groups $starts $sharing $frames $kinds $program) $plan (alike:lets $frames $c $i $part)))

; No rule starts at an abstraction. It stays one, and what is below it goes
; its own way, if steps go on there at all.
(= (alike:way $plan $under $here $s $v $budget)
   (if (== $s $v) (let $one (cons-atom $s ()) (cons-atom Path $one))
     (if (alike:binder $s)
       (if (if (alike:binder $v) (not (== $here None)) False)
         (let* (((Below $deeper $rest $x $y) (alike:opened $under $here $s $v)) ($report (alike:way $plan $deeper $rest $x $y $budget)))
           (case (reach:kind $report)
             ((Path (let $name (car-atom $s) (cons-atom Path (map-atom (cdr-atom $report) $t (cons-atom $name (cons-atom $t ()))))))
              (Never (alike:never (Not $under $here $s $v) (cdr-atom $report)))
              ($unknown Unknown))))
         (alike:never (Not $under $here $s $v) ()))
       (case (alike:holds $plan $s)
         ((Whole (alike:part $plan $under $here $s $v $budget))
          ($how
            (if (not (alike:like $s $v)) (alike:never (Not $under $here $s $v) ())
              (if (== $how Alone) (alike:ports-way $plan $under $here $s $v $budget)
                (if (alike:port $plan (car-atom $s) 0 None) (alike:members-way $plan $under $here $s $v $budget) (alike:never (Not $under $here $s $v) ()))))))))))
(= (alike:never $pair $why) (cons-atom Never (cons-atom $pair $why)))
(= (alike:last $xs) (index-atom $xs (- (size-atom $xs) 1)))
; Port by port. One that can never get there decides, also after one that
; is not known.
(= (alike:ports-way $plan $under $here $s $v $budget)
   (let $first (cons-atom $s ())
     (foldl-atom (range-atom 1 (size-atom $s)) (cons-atom Path $first) $run $i
       (if (== (reach:kind $run) Never) $run
         (let* (($a (index-atom $s $i)) ($b (index-atom $v $i)))
           (if (== $a $b) $run
             (case (alike:port-way $plan $under (car-atom $s) (- $i 1) $a $b $budget)
               (((Way $terms)
                  (if (== $run Unknown) Unknown
                    (let $now (alike:last $run) (union-atom $run (map-atom (cdr-atom $terms) $t (alike:put $now $i $t))))))
                ((No $pairs) (alike:never (Not $under $here $s $v) $pairs))
                ($unknown Unknown)))))))))
(= (alike:put $x $i $t) (map-atom (range-atom 0 (size-atom $x)) $j (if (== $j $i) $t (index-atom $x $j))))
; What is behind one port: (Way TERMS), (No PAIRS) or Unknown.
(= (alike:port-way $plan $under $c $port $a $b $budget)
   (if (if (== $a $b) False (not (alike:port $plan $c $port $a))) (No ())
     (alike:told (alike:way $plan $under (alike:here $plan $c $port) $a $b $budget))))
(= (alike:told $report)
   (case (reach:kind $report)
     ((Path (let $terms (cdr-atom $report) (Way $terms)))
      (Never (let $pairs (cdr-atom $report) (No $pairs)))
      ($other Unknown))))
(= (alike:here $plan $c $port)
   (let (Plan $same $groups $starts $sharing $frames $kinds $program) $plan (alike:into $frames $c $port)))
; What is below two abstractions that stand here: (Below UNDER HERE X Y),
; with one more name. A frame leads into a whole row of them.
(= (alike:opened $under $here $a $b)
   (let* ((($name $x) $a) (($same $y) $b) ($typed (if (alike:sized $here 3) (== (car-atom $here) Arrow) False))
          ($sort (if $typed (index-atom $here 1) Any)) ($rest (if $typed (index-atom $here 2) Any)) ($deeper (union-atom $under (cons-atom $sort ()))))
     (Below $deeper $rest $x $y)))
(= (alike:bound $names $x)
   (let $n (size-atom $names)
     (foldl-atom (range-atom 0 $n) $x $all $k (let $name (index-atom $names (- (- $n $k) 1)) (cons-atom $name (cons-atom $all ()))))))

; A part that moves as a whole: all that it can be, until it is the goal
; or something that holds parts of its own, which are followed alone.
(= (alike:part $plan $under $here $s $v $budget)
   (let $report (reach:explore (alike:own $plan $under) $s $v $budget)
     (if (== (reach:kind $report) Path) $report
       (case (reach:entries $report)
         (((Entries $seen)
            (let $tried
                 (foldl-atom $seen (Tried None () True) (Tried $found $pairs $sure) (At $x $from)
                   (if (not (== $found None)) (Tried $found $pairs $sure)
                     (if (if (alike:binder $x) False (== (alike:holds $plan $x) Whole))
                       (let $more (cons-atom (Not $under $here $x $v) $pairs) (Tried None $more $sure))
                       (case (alike:told (alike:way $plan $under $here $x $v $budget))
                         (((Way $terms) (Tried (On $x $terms) $pairs $sure))
                          ((No $why) (let $more (union-atom $pairs $why) (Tried None $more $sure)))
                          ($unknown (Tried None $pairs False)))))))
              (case $tried
                (((Tried (On $x $terms) $pairs $sure) (union-atom (reach:walk $seen $x) (cdr-atom $terms)))
                 ((Tried None $pairs True) (if (== (reach:kind $report) Explored) (cons-atom Never $pairs) Unknown))
                 ($other Unknown)))))
          ($none Unknown))))))
(= (alike:own $plan $under)
   (Asked (fn part (if (if (alike:binder part) False (== (alike:holds $plan part) Whole)) (alike:moved $plan $under part) ()))))
(= (alike:moved $plan $under $part)
   (let (Plan $same $groups $starts $sharing $frames $kinds $program) $plan
     (if (== $under ()) (alike:cleaned $program $plan $part)
       (let* (($names (map-atom (range-atom 0 (size-atom $under)) $i (parse (str:concat (str:concat "alike_" (repr $i)) "."))))
              ($whole (cons-atom "under binders" (cons-atom (alike:bound $names $part) ())))
              ($wider (union-atom $program (alike:row $under (alike:sort-at $program $part)))))
         (case (alike:cleaned $wider $plan $whole)
           ((Silence Silence)
            ($all (foldl-atom $all () $list $next
                    (alike:add (foldl-atom $names (index-atom $next 1) $x $name (index-atom $x 1)) $list)))))))))
; One constructor that holds a part below all these names at once. Which
; steps the part takes depends on its own sort and on theirs, and not on
; what bound them.
(= (alike:row $under $sort)
   (if (== $sort None) (quote ((context "under binders" 0 body)))
     (let* (($n (size-atom $under)) ($first (car-atom $under))
            ($arrow (foldl-atom (range-atom 0 $n) $sort $all $k (let $a (index-atom $under (- (- $n $k) 1)) (Arrow $a $all)))))
       (quote ((result-sort "under binders" $sort) (congruence "under binders" 0 $arrow (body $first)) (context "under binders" 0 (body $first)))))))
; The sort of a part, from its head. A carrier such as (HashBag "Term") is
; the sort of what it carries.
(= (alike:sort-at $forms $part)
   (if (not (alike:term $part)) None
     (let* (($c (car-atom $part)) ($sort (alike:sort-of (if (alike:has-telescope $forms) (alike:signature $forms) $forms) $c)))
       (if (== $sort None) (if (alike:term $c) $c None) $sort))))

; A bag: which member can become which one of the goal, and then one for
; each. If a member finds none, those met on the way are too many.
(= (alike:members-way $plan $under $here $s $v $budget)
   (let* (($c (car-atom $s)) ($ms (cdr-atom $s)) ($vs (cdr-atom $v))
          ($table (alike:table $plan $under $c $ms $vs $budget))
          ($sure (alike:matched $table $ms $vs False)) ($hoped (alike:matched $table $ms $vs True)))
     (case $hoped
       (((Crowd $x)
          (let* (($members (map-atom $x $i (index-atom $ms $i)))
                 ($pairs (foldl-atom $table () $all (Can $a $b $told) (case $told (((No $why) (alike:join $all $why)) ($other $all)))))
                 ($why (cons-atom (Crowded $under $s $v $members) $pairs)))
            (alike:never (Not $under $here $s $v) $why)))
        ($full
          (case $sure
            (((Crowd $x) Unknown)
             ((Matched $match)
               (let $first (cons-atom $s ())
                 (let (Now $list $path)
                      (foldl-atom $match (Now $ms (cons-atom Path $first)) (Now $list $path) (Gets $i $j)
                        (let* (($terms (alike:told-of $table (index-atom $ms $i) (index-atom $vs $j)))
                               ($new (map-atom (cdr-atom $terms) $t (let $sorted (sort-atom (alike:put $list $i $t)) (cons-atom $c $sorted))))
                               ($more (union-atom $path $new)) ($next (alike:put $list $i (index-atom $vs $j))))
                          (Now $next $more)))
                   $path))))))))))
; For each two terms once, however often they occur.
(= (alike:table $plan $under $c $ms $vs $budget)
   (let* (($as (alike:join () $ms)) ($bs (alike:join () $vs)))
     (foldl-atom $as () $table $a
       (foldl-atom $bs $table $more $b
         (let $told (alike:port-way $plan $under $c 0 $a $b $budget) (let $line (cons-atom (Can $a $b $told) ()) (union-atom $more $line)))))))
(= (alike:told-of $table $a $b)
   (foldl-atom $table Unknown $found (Can $x $y $told) (if (if (== $x $a) (== $y $b) False) (case $told (((Way $terms) $terms) ($other $told))) $found)))
; Members are served one after the other. One whose place is taken asks
; the owner to look for another one, and so on, each place once.
(= (alike:matched $table $ms $vs $hope)
   (foldl-atom (range-atom 0 (size-atom $ms)) (Matched ()) $state $i
     (case $state
       (((Matched $match)
          (case (alike:find $table $ms $vs $hope $i $match ())
            (((Got $new $tried) (Matched $new))
             ((Lost $tried)
               (let $all (foldl-atom $match (cons-atom $i ()) $them (Gets $k $j) (if (alike:member $j $tried) (alike:add $k $them) $them)) (Crowd $all))))))
        ($crowd $crowd)))))
(= (alike:find $table $ms $vs $hope $i $match $tried)
   (foldl-atom (range-atom 0 (size-atom $vs)) (Lost $tried) $state $j
     (case $state
       (((Lost $seen)
          (if (if (alike:member $j $seen) True (not (alike:may $table (index-atom $ms $i) (index-atom $vs $j) $hope))) $state
            (let $now (alike:add $j $seen)
              (case (foldl-atom $match None $owner (Gets $k $l) (if (== $l $j) (Owner $k) $owner))
                ((None (let $new (alike:give $match $i $j) (Got $new $now)))
                 ((Owner $k)
                   (case (alike:find $table $ms $vs $hope $k $match $now)
                     (((Got $m $more) (let $new (alike:give $m $i $j) (Got $new $more)))
                      ($lost $lost)))))))))
        ($got $got)))))
(= (alike:give $match $i $j)
   (let $rest (filter-atom $match $g (let (Gets $k $l) $g (if (== $k $i) False (not (== $l $j))))) (union-atom $rest (cons-atom (Gets $i $j) ()))))
(= (alike:may $table $a $b $hope)
   (foldl-atom $table $hope $yes (Can $x $y $told) (if (if (== $x $a) (== $y $b) False) (case $told (((Way $terms) True) ((No $why) False) ($other $hope))) $yes)))

; Checking such a report, with the program as it was given: Reachable,
; Unreachable, Unknown or (Rejected WHY). A list of pairs is right if each
; of them leads to others of the list only, whatever step is taken. Then
; none of them ever comes true, since the shortest way to one that did
; would begin with a step to another one. A whole term stands nowhere: HERE
; is None.
(= (alike:check-exact $forms $start $goal $report)
   (if (alike:page? $forms) (alike:typed-check $forms $start $goal (ReviewExact $report))
     (let $plan (alike:read-again $forms $start $goal)
       (if (== (car-atom $plan) Refused) (Rejected $plan)
         (let* (($same (index-atom $plan 1)) ($plain (alike:forms $forms)) ($s (alike:clean $plan () (alike:renamed $same $start))))
           (if (== (alike:cleaned (alike:roomy $plain) $plan $s) Silence) Unknown
             (alike:check-by $plain $plan $s (alike:clean $plan () (alike:renamed $same $goal)) $report)))))))
(= (alike:check-by $forms $plan $s $g $report)
   (case (reach:kind $report)
     ((Path (let $program (alike:roomy $forms) (reach:check (Asked (fn term (alike:cleaned $program $plan term))) $s $g $report)))
      (Never
        (let $pairs (cdr-atom $report)
          (if (not (if (pattern:closed $pairs) (foldl-atom $pairs True $ok $pair (if $ok (alike:shaped $pair) False)) False)) (Rejected Malformed)
            (if (not (alike:member (Not () None $s $g) $pairs)) (Rejected (Misses $s))
              (foldl-atom $pairs Unreachable $state $pair
                (if (== $state Unreachable) (if (alike:closed $plan $pairs $pair) $state (Rejected $pair)) $state))))))
      ($other Unknown))))
(= (alike:shaped $pair)
   (case $pair
     (((Not $under $here $s $v) (== (get-metatype $under) Expression))
      ((Crowded $under $s $v $x) (if (== (get-metatype $under) Expression) (== (get-metatype $x) Expression) False))
      ($other False))))
(= (alike:cleaned $program $plan $term)
   (case (alike:steps $program $term)
     ((None Silence) ($steps (foldl-atom (cdr-atom $steps) () $all $next (alike:add (alike:clean $plan () $next) $all))))))
(= (alike:closed $plan $pairs (Crowded $under $s $v $x)) True)
(= (alike:closed $plan $pairs (Not $under $here $s $v))
   (if (== $s $v) False
     (if (alike:binder $s)
       (if (if (alike:binder $v) (not (== $here None)) False)
         (let (Below $deeper $rest $x $y) (alike:opened $under $here $s $v) (alike:member (Not $deeper $rest $x $y) $pairs))
         True)
       (case (alike:holds $plan $s)
         ((Whole
            (let $next (alike:moved $plan $under $s)
              (if (== $next Silence) False (foldl-atom $next True $ok $t (if $ok (alike:member (Not $under $here $t $v) $pairs) False)))))
          ($how
            (if (not (alike:like $s $v)) True
              (if (== $how Alone)
                (foldl-atom (range-atom 1 (size-atom $s)) False $yes $i
                  (if $yes True (alike:apart-for-ever $plan $pairs $under (car-atom $s) (- $i 1) (index-atom $s $i) (index-atom $v $i))))
                (if (not (alike:port $plan (car-atom $s) 0 None)) True
                  (foldl-atom $pairs False $yes $p
                    (if $yes True
                      (case $p
                        (((Crowded $u $a $b $x) (if (== (Three $u $a $b) (Three $under $s $v)) (alike:too-many $plan $pairs $under $s $v $x) False))
                         ($other False))))))))))))))
(= (alike:apart-for-ever $plan $pairs $under $c $port $a $b)
   (if (== $a $b) False
     (if (not (alike:port $plan $c $port $a)) True (let $here (alike:here $plan $c $port) (alike:member (Not $under $here $a $b) $pairs)))))
; More members than there are places in the goal that one of them may take.
(= (alike:too-many $plan $pairs $under $s $v $x)
   (let* (($left (foldl-atom $x (cdr-atom $s) $rest $m (if (== $rest None) None (alike:without $m $rest))))
          ($places (foldl-atom (cdr-atom $v) 0 $n $b
                     (if (foldl-atom $x False $yes $m (if $yes True (not (alike:apart-for-ever $plan $pairs $under (car-atom $s) 0 $m $b)))) (+ $n 1) $n))))
     (if (== $left None) False (< $places (size-atom $x)))))
(= (alike:without $m $xs)
   (let (Rest $gone $rest) (foldl-atom $xs (Rest False ()) (Rest $gone $rest) $x
                             (if (if $gone False (== $x $m)) (Rest True $rest) (let $more (union-atom $rest (cons-atom $x ())) (Rest $gone $more))))
     (if $gone $rest None)))
