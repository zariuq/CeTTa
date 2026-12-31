; Symbols that are associative and commutative: what a Dedukti file declares of them, and what its rewrite
; rules say of them. dk_session loads this file when a file declares the first one.
;
;   defac c [T].       c has the type T -> T -> T, and the claim about it is ac(c)
;   defacu c [T, e].   e has the type T, too, and the claims are ac(c) and unit(c, e)
;
; A sum of c is c a b, and its parts are those of a and those of b. The definition has the judgments about
; sums. In a pattern a sum stands for its parts in any order. So a rule with such a pattern fires if its
; premises can take the parts from the sum that stands there, one after the other. What is left each time is
; a sum again, and the last pattern stands for what is left in the end.
;
; &dk-session:sums has the names of these symbols, and the constant with the name NAME is (NAME).

; ---- Declarations.
(= (dk-sums:declare $m $id $t $unit $kind)
   (let* (($name (dk:id $id)) ($_new (dk-session:unless-new $m $name)) ($s (dk-session:full $m $name))
          ($b (dk-session:term $m (DkArrow $t (DkArrow $t $t)) () 0)))
     (case (checker:ask-about (TypeOf $name) (sorted $b))
       (((Yes ($c $_s))
         (case (dk-sums:unit $m $name $unit $c)
           (((Unit $claim)
             (let $_kept (dk-session:append! &dk-session:sums $s)
               (dk-session:declare $m $name $kind $c (definable ac) $claim)))
            ($stop $stop))))
        ($stop $stop)))))
; The type of c is a product over T, and the unit has this T.
(= (dk-sums:unit $m $name $unit $c)
   (if (== $unit nothing) (Unit ())
       (let* (((app "@tuple" $_pi $t $_more) (checker:entry $c)) ($v (dk-session:term $m $unit () 0)))
         (case (checker:ask-about (UnitOf $name) (checks $v (of t $t)))
           (((Yes ($u)) (Unit (unit $u))) ($stop $stop))))))
(= (dk-sums:is-symbol $f) (case $f ((($name) (is-member $name (get-state &dk-session:sums))) ($_ false))))

; ---- Patterns. (Sum C PARTS MORE) is a sum with its parts, applied to MORE.
(= (dk-sums:marked $p)
   (case $p
     ((("App" $_f $_a)
       (let ($f $args) (dk-session:spine $p ())
         (case (if (dk-sums:is-symbol $f) $args ())
           (((cons $a (cons $b $more))
             (let* (($parts (dk-sums:parts $f ($a $b))) ($others (dk-sums:all-marked $more))) (Sum $f $parts $others)))
            ($_ (let $all (dk-sums:all-marked $args) (dk-session:apply-to $f $all)))))))
      (("Lam" $t ($x $q)) (let $r (dk-sums:marked $q) ("Lam" $t ($x $r))))
      ($_ $p))))
(= (dk-sums:all-marked $ps)
   (case $ps
     ((() ()) ((cons $p $more) (let* (($q (dk-sums:marked $p)) ($rest (dk-sums:all-marked $more))) (cons $q $rest))))))
(= (dk-sums:parts $c $ps)
   (case $ps
     ((() ())
      ((cons $p $more)
       (let* (($first (dk-sums:parts-of $c $p)) ($rest (dk-sums:parts $c $more))) (append $first $rest))))))
(= (dk-sums:parts-of $c $p)
   (case $p
     ((("App" ("App" $d $a) $b) (if (== $c $d) (dk-sums:parts $c ($a $b)) (let $q (dk-sums:marked $p) ($q))))
      ($_ (let $q (dk-sums:marked $p) ($q))))))

; ---- What a rule tells. Next to c p q --> r Dedukti has the rule c p q x --> c r x for a longer sum, unless a
; variable of the pattern can take what is left, and next to c p --> r it has c p x --> r x. It forbids c --> r.
(= (dk-sums:told $left $right)
   (let $line (dk-sums:line $left $right)
     (case (dk-sums:longer $left $right)
       (((Arrow $l $r) (let $other (dk-sums:line $l $r) (append $line $other))) ($_ $line)))))
(= (dk-sums:longer $left $right)
   (let ($f $args) (dk-session:spine $left ())
     (if (not (dk-sums:is-symbol $f)) none
         (case $args
           ((() (checker:is-wrong "a rule for a symbol that is associative and commutative, without arguments"))
            (($_p) (dk-sums:with-rest $left $right))
            (($p $q) (let $parts (dk-sums:parts $f ($p $q))
                       (if (dk-sums:takes-rest $parts) none (dk-sums:with-rest ("App" $f $left) ("App" $f $right)))))
            ($_ none))))))
(= (dk-sums:with-rest $l $r)
   (let $_new (dk-session:append! &dk-session:variables rest) (Arrow ("App" $l rest) ("App" $r rest))))
(= (dk-sums:takes-rest $parts)
   (not (== () (collapse (let $p (superpose $parts) (if (dk-sums:is-rest $p $parts) $p (empty)))))))
; A variable that stands nowhere else, neither in another part nor in a place {t}.
(= (dk-sums:is-rest $p $parts)
   (let $places (get-state &dk-session:given-places)
     (and (dk-sums:is-variable $p) (== (dk-sums:times $p ($parts $places)) 1))))
(= (dk-sums:line $left $right)
   (let* (($_new (dk-session:new-line)) ($_none (change-state! &dk-sums:open ())) ($p (dk-sums:marked $left))
          ($l (dk-sums:fired $p)) ($_taken (dk-sums:take-all)))
     (dk-session:lines-for $l $right)))

; ---- The sums of a rule that have parts to be taken: (Open C K E PARTS ENV), where E is a flat sum of the
; size K and PARTS are the patterns that are left for it. ENV has the variables that are bound around it.
!(bind! &dk-sums:open (new-state ()))
; The sum that the rule rewrites is c a b, and its head is what is asked. So a and b are made flat, and there are
; two parts at least.
(= (dk-sums:fired $p)
   (case $p
     (((Sum $c $parts $more)
       (let* (($a (dk-session:unknown 0)) ($b (dk-session:unknown 0)) ($j (dk-sums:size)) ($s (dk-session:unknown 0))
              ($k (dk-sums:size)) ($e (dk-session:unknown 0)) ($_flat (dk-sums:ask () ((flat $c $b $j $s))))
              ($_onto (dk-sums:ask () ((onto $c $a $j $s ("More" $k) $e))))
              ($_open (dk-sums:open $c ("More" $k) $e $parts ()))
              ($holes (dk-session:holes $more ())))
         (dk-session:apply-to ("App" ("App" $c $a) $b) $holes)))
      ($_ (dk-session:form $p ())))))
; At another place it is the value of what stands there.
(= (dk-sums:form $c $parts $more $env)
   (let* (($d (dk-sums:whole $env)) ($k (dk-sums:size)) ($e (dk-sums:whole $env))
          ($_flat (dk-sums:ask $env ((flat $c $d $k $e)))) ($_open (dk-sums:open $c $k $e $parts $env))
          ($holes (dk-session:holes $more $env)))
     (dk-session:apply-to $d $holes)))
(= (dk-sums:open $c $k $e $parts $env) (dk-session:append! &dk-sums:open (Open $c $k $e $parts $env)))
; Unknowns for something that can mention all variables in ENV, and for a size.
(= (dk-sums:whole $env)
   (let* (($names (dk-session:names $env)) ($u (dk-session:unknown (size-atom $env)))) (dk-session:at $u $names)))
(= (dk-sums:size)
   (let* (($n (size-atom (get-state &dk-session:unknowns))) ($k (dk-session:local "@" $n))
          ($_kept (dk-session:append! &dk-session:unknowns (binding $k "Size"))))
     $k))
; More premises, for all values of the variables in ENV.
(= (dk-sums:ask $env $asked)
   (let* (($names (dk-session:names $env)) ($new (dk-sums:below $names $asked)) ($old (get-state &dk-session:premises))
          ($all (append $old $new)))
     (change-state! &dk-session:premises $all)))
(= (dk-sums:below $names $asked)
   (case $asked
     ((() ()) ((cons $j $more) (let $rest (dk-sums:below $names $more) (cons (Below $names $j) $rest))))))

; ---- One part after the other, the one of the least rank first, over all sums:
; 0  what has a constant, a bound variable or a function at its head
; 1  what is known already, since all its variables are found
; 2  a variable, if nothing else is left
; 3  a variable for which one part is enough
; 4  a variable that can need several parts
; 5  a variable that can take what is left
; 6  a place {t}, where t is not known yet
; One part is enough for a variable that stands in sums of one symbol only, if in each of them another one can take
; what is left. For if the rule fires with several parts for the first one, then also with one of them.
(= (dk-sums:take-all)
   (let $open (get-state &dk-sums:open)
     (if (== $open ()) true
         (let* (($steps (collapse (dk-sums:step $open))) ((Step $rank $sum $p) (dk-sums:first-step $steps))
                ($others (dk-sums:less $open $sum)) ($_left (change-state! &dk-sums:open $others))
                ($_taken (dk-sums:take $rank $sum $p)))
           (dk-sums:take-all)))))
(= (dk-sums:step $open)
   (let* (($sum (superpose $open)) ((Open $_c $_k $_e $parts $env) $sum) ($p (superpose $parts))
          ($rank (dk-sums:rank $p $parts $env)))
     (Step $rank $sum $p)))
(= (dk-sums:first-step $steps)
   (let (cons $first $more) $steps
     (if (== $more ()) $first
         (let* (($other (dk-sums:first-step $more)) ((Step $i $_s $_p) $first) ((Step $j $_t $_q) $other))
           (if (> $i $j) $other $first)))))
(= (dk-sums:rank $p $parts $env)
   (let ($f $_args) (dk-session:spine $p ())
     (if (not (== (dk-sums:known $p) none)) 1
         (if (dk-sums:is-place $f) 6
             (if (not (dk-sums:is-variable $f)) 0
                 (if (== (dk-sums:others $p $parts) ()) 2
                     (if (not (dk-sums:is-enough $f)) 4 (if (dk-sums:is-free $p $env) 5 3))))))))
(= (dk-sums:is-variable $x) (is-member $x (get-state &dk-session:variables)))
(= (dk-sums:is-found $x) (not (== (dk-session:look $x (get-state &dk-session:found)) none)))
(= (dk-sums:is-place $x) (not (== (dk-session:look $x (get-state &dk-session:given-places)) none)))
(= (dk-sums:others $p $parts) (collapse (let $q (superpose $parts) (if (== $p $q) (empty) $q))))
(= (dk-sums:is-enough $f)
   (let* (($open (get-state &dk-sums:open)) ($places (get-state &dk-session:given-places))
          ($sums (collapse (let $sum (superpose $open) (if (== (dk-sums:times $f $sum) 0) (empty) $sum))))
          ((cons (Open $c $_k $_e $_parts $_env) $_more) $sums)
          ($bad (collapse (let $sum (superpose $sums) (if (dk-sums:can-leave $f $c $sum) (empty) $sum)))))
     (and (== (dk-sums:times $f $places) 0) (== $bad ()))))
(= (dk-sums:can-leave $f $c (Open $d $_k $_e $parts $env))
   (and (== $c $d)
        (not (== () (collapse (let $p (superpose $parts) (if (dk-sums:is-rest-of $f $p $env) $p (empty))))))))
(= (dk-sums:is-rest-of $f $p $env)
   (let ($g $_args) (dk-session:spine $p ()) (and (not (== $f $g)) (dk-sums:is-free $p $env))))
; A variable that stands in one place only, where it can use all bound variables.
(= (dk-sums:is-free $p $env)
   (let* ((($f $args) (dk-session:spine $p ())) ($open (get-state &dk-sums:open))
          ($places (get-state &dk-session:given-places)))
     (and (dk-sums:is-variable $f)
          (and (== (size-atom $args) (size-atom $env)) (== (dk-sums:times $f ($open $places)) 1)))))
(= (dk-sums:times $x $t) (size-atom (collapse (let $y (dk-sums:leaf $t) (if (== $x $y) $y (empty))))))
(= (dk-sums:leaf $t)
   (if (== (get-metatype $t) Expression) (if (== $t ()) (empty) (let $u (superpose $t) (dk-sums:leaf $u))) $t))
(= (dk-sums:less $list $x)
   (let (cons $y $more) $list (if (== $x $y) $more (let $rest (dk-sums:less $more $x) (cons $y $rest)))))
; Ranking a part only looks up the capture. Project its domains once
; the part has been selected, before the premises that need them.
(= (dk-sums:known $p)
   (let* ((($f $args) (dk-session:spine $p ())) ($t (dk-session:look $f (get-state &dk-session:given-places))))
     (if (== $t none)
         (case (dk-session:look $f (get-state &dk-session:found))
           ((none none)
            (($u $others $prior $previous)
             (if (== (size-atom $args) (size-atom $others))
                 (let $typed (dk-session:typed-place $p) (Capture $f $u $args $typed ($u $others $prior $previous)))
                 none))))
         (if (== () (collapse (dk-sums:not-found $t))) (Bracket $t) none))))
(= (dk-sums:captured $part $env)
   (case $part
     (((Bracket $t) (dk-session:value $t ()))
      ((Capture $f $u $args $typed $first)
       (let $_agree (if (== $args ()) true (dk-session:agree $f $u $args $env $typed $first))
         (dk-session:at $u $args))))))
(= (dk-sums:not-found $t)
   (let $x (dk-sums:leaf $t) (if (and (dk-sums:is-variable $x) (not (dk-sums:is-found $x))) $x (empty))))

; ---- The premises that take a part. What stands at the part and at what is left is asked behind them.
; If the left side of the rule is a sum of variables, then the first one is not the unit. For else c x x y --> c x y
; would fire at each sum, with the unit for x.
(= (dk-sums:take $rank (Open $c $k $e $parts $env) $p)
   (let* (($part (if (== $rank 1) (dk-sums:captured (dk-sums:known $p) $env) $p))
          ($others (dk-sums:less $parts $p)) ($before (get-state &dk-session:premises))
          ($_none (change-state! &dk-session:premises ())) ($asked (dk-sums:taking $rank $c $k $e $part $others $env))
          ($behind (get-state &dk-session:premises)) ($_again (change-state! &dk-session:premises $before))
          ($_asked (dk-sums:ask $env $asked)) ($now (get-state &dk-session:premises)) ($all (append $now $behind)))
     (change-state! &dk-session:premises $all)))
(= (dk-sums:taking $rank $c $k $e $p $others $env)
   (case $rank
     ((1 (dk-sums:taking-known $c $k $e $p $others $env))
      (2 (let* (($x (dk-session:hole $p $env)) (($j $sum) (dk-sums:copies $c $others)))
           ((fits $c $k $e $j (x. $sum) $x))))
      ($_ (let* (($x (dk-session:hole $p $env)) (($l $r) (dk-sums:rest $c $others $env))
                 ($how (if (== $rank 4) some (if (dk-sums:is-first $rank $k) among taken))))
            (($how $c $k $e $x $l $r)))))))
(= (dk-sums:is-first $rank $k) (and (> $rank 2) (== (get-metatype $k) Expression)))
(= (dk-sums:taking-known $c $k $e $v $others $env)
   (let $w (dk-sums:whole $env)
     (if (== $others ()) ((flat $c $v $k $w) (equal $c $k $e $w))
         (let* (($j (dk-sums:size)) (($l $r) (dk-sums:rest $c $others $env)))
           ((flat $c $v $j $w) (minus $c $k $e $j $w $l $r))))))
; The sum of so many x, one for each of these patterns, with its size.
(= (dk-sums:copies $c $parts)
   (let (cons $_p $more) $parts
     (if (== $more ()) (("One") x) (let ($k $sum) (dk-sums:copies $c $more) (("More" $k) ("App" ("App" $c x) $sum))))))
; What is left, (K E). The last pattern stands for all of it, and if it is no variable, for one part.
(= (dk-sums:rest $c $others $env)
   (case $others
     ((($p) (if (== (dk-sums:known $p) none) (dk-sums:last $p $env) (dk-sums:left $c $others $env)))
      ($_ (dk-sums:left $c $others $env)))))
(= (dk-sums:last $p $env)
   (let* ((($f $_args) (dk-session:spine $p ())) ($any (or (dk-sums:is-variable $f) (dk-sums:is-place $f)))
          ($k (if $any (dk-sums:size) ("One"))) ($e (dk-session:hole $p $env)))
     ($k $e)))
(= (dk-sums:left $c $others $env)
   (let* (($k (dk-sums:size)) ($e (dk-sums:whole $env)) ($_open (dk-sums:open $c $k $e $others $env))) ($k $e)))

; A premise about places below binders holds for all values of the variables that are bound there. They get
; numbers behind those of the unknowns.
(= (dk-sums:close)
   (let* (($n (size-atom (get-state &dk-session:unknowns))) ($premises (get-state &dk-session:premises))
          ($closed (dk-sums:closed $premises $n)))
     (change-state! &dk-session:premises $closed)))
(= (dk-sums:closed $premises $n)
   (case $premises
     ((() ())
      ((cons $first $more)
       (let* (($rest (dk-sums:closed $more $n))
              ($j (case $first (((Below $names $asked) (dk-sums:for-all $names $asked $n)) ($_ $first)))))
         (cons $j $rest))))))
(= (dk-sums:for-all $names $asked $n)
   (if (== $names ()) $asked
       (let* (($pairs (dk-sums:numbered $names $n)) ($bindings (dk-session:bindings $pairs))
              ($j (dk-session:renamed $pairs $asked)))
         (sequent (cons context $bindings) $j))))
(= (dk-sums:numbered $names $n)
   (case $names
     ((() ())
      ((cons $x $more)
       (let* (($y (dk-session:local "@" $n)) ($rest (dk-sums:numbered $more (+ $n 1)))) (cons ($x $y) $rest))))))

; ---- Priorities for overlapping equations in a comparison of sums.
;
; Enumerating every intermediate sum can be much more expensive than
; trying a different choice at a constant. An Arrow in the input only
; suggests a question. For each repeated left side, ask the program
; which results of fires it actually derives in the current theory.
; Only a result already named in the term table can be used below.
(= (dk-sums:rule-inputs)
   (collapse (let $arrow (match &checker:entries (Entry $n "Arrow") $n)
     (match &checker:entries (Entry $_k (app "@tuple" $arrow $x $_y)) $x))))
(= (dk-sums:alternatives $s $x)
   (let $_one (checker:count)
     (case (tcalc:command $s (ask hint (fires (of t $x)) (budget 100000)))
       ((((cons asked (cons answered (cons $_cells (cons $_first $others)))))
         (collapse (let ((of t $y)) (superpose $others) (given (fires (of t $x) (of t $y))))))
        ($_ ())))))

(= (dk-sums:alternatives-at $s $items $seen $groups $left)
   (if (< $left 100000) (Try $groups $left)
       (case $items
         ((() (Try $groups $left))
          ((cons $x $more)
           (if (or (dk:member $x $seen) (not (dk:member $x $more)))
               (dk-sums:alternatives-at $s $more $seen $groups $left)
               (let* (($opts (dk-sums:alternatives $s $x)) ($added (if (== $opts ()) $groups (cons $opts $groups))))
                 (dk-sums:alternatives-at $s $more (cons $x $seen) $added (- $left 100000)))))))))

; The premises are closed consequences of this very session. Putting
; them first in a local context changes which reduction is tried first.
; Expose a selected head there, then ask for the original equality.
; No premise is added to the library. Only a proof can end this search.
(= (dk-sums:compare-at $s $q $picked $left)
   (case $picked
     ((() (More $left))
      ((cons (given (fires $x $_)) $_rest)
       (let* (($ctx (cons context $picked))
              ($_one (checker:count))
              ($_head (tcalc:command $s (ask hint (sequent $ctx (head $x)) (budget 100000))))
              ($_two (checker:count)))
         (case (tcalc:command $s (ask hint (sequent $ctx $q) (budget 500000)))
           ((((asked answered (terms hint $_next))) Found)
            ($_ (More (- $left 600000))))))))))

; Try at most one preference per left side. Spend the same allowance
; across the branches, including the ones that lead nowhere.
(= (dk-sums:try-groups $s $q $groups $picked $left)
   (if (< $left 600000) (More 0)
       (case $groups
         ((() (dk-sums:compare-at $s $q $picked $left))
          ((cons $opts $more)
           (case (dk-sums:try-groups $s $q $more $picked $left)
             ((Found Found)
              ((More $rest) (dk-sums:try-each $s $q $opts $more $picked $rest)))))))))
(= (dk-sums:try-each $s $q $opts $more $picked $left)
   (if (< $left 600000) (More 0)
       (case $opts
         ((() (More $left))
          ((cons $choice $later)
           (case (dk-sums:try-groups $s $q $more (cons $choice $picked) $left)
             ((Found Found)
              ((More $rest) (dk-sums:try-each $s $q $later $more $picked $rest)))))))))

(= (dk-sums:other-choices $s $q)
   (let $cap (min (get-state &checker:budget) (get-state &checker:second-budget))
     (if (< $cap 700000) false
         (let (Try $gs $budget) (dk-sums:alternatives-at $s (dk-sums:rule-inputs) () () $cap)
           (== (dk-sums:try-groups $s $q $gs () $budget) Found)))))
