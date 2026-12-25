; A small kernel for Lean. It reads the records of an export itself, follows the steps
; of a proof, and decides whether they prove what a declaration claims. Whoever proposes
; the steps is not trusted: a step names a rule and earlier lines, and its conclusion is
; computed here.
;
; A function that does not apply has no answer, and a declaration is accepted only if its
; check answers. Every function has at most one answer.
!(import! &self str)
!(import! &self integer)
!(import! &self "proof/LiteralLaws.metta")
!(import! &self "proof/StandardAxioms.metta")

; ---- Numbers. A pair that is made twice has one number. So has a list or a term that is
; written with pairs, and comparing is comparing numbers.
(= (kernel:fresh)
   (let* (($n (get-state &kernel:next)) ($after (+ $n 1)) ($_ (change-state! &kernel:next $after)))
     $n))

(= (kernel:pair $a $b)
   (case (collapse (match &kernel:pairs (Pair $a $b $n) $n))
     (((cons $n ()) $n)
      (() (let* (($n (kernel:fresh)) ($_ (add-atom &kernel:pairs (Pair $a $b $n)))) $n)))))

(= (kernel:number $x)
   (case $x
     ((() 0) ((cons $a $b) (kernel:pair (kernel:number $a) (kernel:number $b))) ($_ $x))))

; A name is the pair of its prefix and its last component.
(= (kernel:name $parts) (kernel:name-in 0 $parts))
(= (kernel:name-in $prefix $parts)
   (case $parts
     ((() $prefix) ((cons $part $more) (kernel:name-in (kernel:pair $prefix $part) $more)))))

; ---- Lists. The function of a map and the test of a search are data, and kernel:do says
; what each does.
(= (kernel:each $f $xs)
   (case $xs ((() ()) ((cons $x $more) (cons (kernel:do $f $x) (kernel:each $f $more))))))

(= (kernel:every $test $xs)
   (case $xs
     ((() true) ((cons $x $more) (if (kernel:do $test $x) (kernel:every $test $more) false)))))

(= (kernel:some $test $xs)
   (case $xs
     ((() false) ((cons $x $more) (if (kernel:do $test $x) true (kernel:some $test $more))))))

(= (kernel:append $xs $ys)
   (case $xs ((() $ys) ((cons $x $more) (cons $x (kernel:append $more $ys))))))

(= (kernel:flat $lists)
   (case $lists ((() ()) ((cons $xs $more) (kernel:append $xs (kernel:flat $more))))))

; XS backwards, before YS.
(= (kernel:onto $xs $ys)
   (case $xs ((() $ys) ((cons $x $more) (kernel:onto $more (cons $x $ys))))))

; Two lists of the same length as one list of pairs, and a list with its numbers from I on.
(= (kernel:pairs $xs $ys)
   (case $xs
     ((() (let () $ys ()))
      ((cons $x $more)
       (let (cons $y $others) $ys (cons (Pair $x $y) (kernel:pairs $more $others)))))))
(= (kernel:numbered $i $xs) (kernel:pairs (kernel:count $i (+ $i (size-atom $xs))) $xs))
(= (kernel:count $i $n) (if (== $i $n) () (cons $i (kernel:count (+ $i 1) $n))))

(= (kernel:only (cons $x ())) $x)
(= (kernel:fit $xs $ys) (== (size-atom $xs) (size-atom $ys)))
(= (kernel:distinct $xs)
   (case $xs
     ((() true)
      ((cons $x $more) (if (kernel:some (Is $x) $more) false (kernel:distinct $more))))))

; What stands in YS at the place of X in XS, or else.
(= (kernel:at-place $xs $ys $x $else)
   (case (Pair $xs $ys)
     (((Pair (cons $z $others) (cons $y $more))
       (if (== $x $z) $y (kernel:at-place $others $more $x $else)))
      ($_ $else))))

(= (kernel:do (Is $x) $y) (== $x $y))
(= (kernel:do (Among $ys) $x) (kernel:some (Is $x) $ys))

; The integers in a message are its only numbers.
(= (kernel:do Number $x)
   (if (== (get-metatype $x) Grounded) (== (get-type $x) Number) false))
(= (kernel:do Text $x)
   (if (== (get-metatype $x) Grounded) (== (get-type $x) String) false))
(= (kernel:do Natural $x) (if (kernel:do Number $x) (<= 0 $x) false))
(= (kernel:larger $a $b) (if (< $a $b) $b $a))
(= (kernel:either $a $b) (if $a true $b))

; ---- Levels: Zero, (Succ L), (Max L M), (IMax L M), and the parameters (Param N). In the
; file N is the number of a name. Those of a declaration are (Param 0), (Param 1) and so on.

; The levels LS in place of the parameters PS, which must be all. (None is no level.)
(= (kernel:do (Level $ps $ls) $l)
   (case $l
     ((Zero Zero)
      ((Succ $a) (Succ (kernel:do (Level $ps $ls) $a)))
      ((Max $a $b) (Max (kernel:do (Level $ps $ls) $a) (kernel:do (Level $ps $ls) $b)))
      ((IMax $a $b) (IMax (kernel:do (Level $ps $ls) $a) (kernel:do (Level $ps $ls) $b)))
      ($_ (kernel:at-place $ps $ls $l None)))))

; Nothing else is a level, so an answer, whichever it is, says that L is one. The levels of a
; message are asked this before anything else, since a list or a level and a number may have
; the same number.
(= (kernel:do HasParam $l)
   (case $l
     ((Zero false)
      ((Param $n) (if (kernel:do Number $n) true (empty)))
      ((Succ $a) (kernel:do HasParam $a))
      ((Max $a $b) (kernel:either (kernel:do HasParam $a) (kernel:do HasParam $b)))
      ((IMax $a $b) (kernel:either (kernel:do HasParam $a) (kernel:do HasParam $b))))))

; Two levels are equal if they are so for all values of the parameters. They are compared
; by cases: SIGNS says of some parameters whether they are positive. The level is then a
; maximum of atoms, (Atom Constant K) for K and (Atom I K) for parameter I plus K.
; (Split I) says that the answer depends on the sign of I.
(= (kernel:same-level $a $b) (if (== $a $b) true (kernel:same-case () $a $b)))
(= (kernel:no-higher $a $b) (kernel:same-level (Max $a $b) $b))
(= (kernel:do SameLevel (Pair $l $m)) (kernel:same-level $l $m))

(= (kernel:same-case $signs $a $b)
   (case (Pair (kernel:atoms $signs $a) (kernel:atoms $signs $b))
     (((Pair (Split $i) $_) (kernel:same-split $i $signs $a $b))
      ((Pair $_ (Split $i)) (kernel:same-split $i $signs $a $b))
      ((Pair (Atoms $s) (Atoms $t))
       (if (kernel:every (Below $signs $t) $s) (kernel:every (Below $signs $s) $t) false)))))

(= (kernel:same-split $i $signs $a $b)
   (if (kernel:same-case (cons (Sign $i false) $signs) $a $b)
       (kernel:same-case (cons (Sign $i true) $signs) $a $b) false))

(= (kernel:sign $signs $i)
   (case $signs
     ((() (Split $i))
      ((cons (Sign $j $positive) $more) (if (== $i $j) $positive (kernel:sign $more $i))))))

(= (kernel:positive $signs $l)
   (case $l
     ((Zero false)
      ((Succ $_) true)
      ((Param $i) (kernel:sign $signs $i))
      ((IMax $_ $b) (kernel:positive $signs $b))
      ((Max $a $b)
       (case (Pair (kernel:positive $signs $a) (kernel:positive $signs $b))
         (((Pair true $_) true) ((Pair $_ true) true) ((Pair false $q) $q) ((Pair $p $_) $p)))))))

(= (kernel:atoms $signs $l)
   (case $l
     ((Zero (Atoms ()))
      ((Param $i) (if (== (kernel:sign $signs $i) false) (Atoms ()) (Atoms ((Atom $i 0)))))
      ((Succ $a)
       (case (kernel:atoms $signs $a)
         (((Atoms $s) (Atoms (cons (Atom Constant 1) (kernel:each Raised $s)))) ($split $split))))
      ((Max $a $b) (kernel:atoms-of-both (kernel:atoms $signs $a) (kernel:atoms $signs $b)))
      ((IMax $a $b)
       (case (kernel:positive $signs $b)
         ((false (Atoms ()))
          (true (kernel:atoms-of-both (kernel:atoms $signs $a) (kernel:atoms $signs $b)))
          ($split $split)))))))

(= (kernel:atoms-of-both $x $y)
   (case (Pair $x $y)
     (((Pair (Atoms $s) (Atoms $t)) (Atoms (kernel:append $s $t)))
      ((Pair (Split $i) $_) (Split $i))
      ((Pair $_ $split) $split))))

(= (kernel:do Raised (Atom $x $k)) (Atom $x (+ $k 1)))
(= (kernel:do (Below $signs $t) $x) (kernel:some (AtLeast $signs $x) $t))
(= (kernel:do (AtLeast $signs (Atom $i $k)) (Atom $j $m))
   (if (== $i $j) (<= $k $m)
       (if (== $i Constant)
           (if (<= $k $m) true (if (== (kernel:sign $signs $j) true) (<= $k (+ $m 1)) false))
           false)))

; ---- Terms. A term is the number of a node. The leaves are
;   (Bound I)           the variable of the I-th binder outside, from 0
;   (Local N A)         a free variable at level N, of type A
;   (Sort L)  (Const C LS)  (Nat N)  (Str CODES)  (Bytes OCTETS)
;   (Proj S I)          field I of the structure S, as the function that gives it
; and the other nodes have two parts, which are terms:
;   (App F A)  (Lam A B)  (Pi A B)
;   (Let T B)           only as written in the file, T is (Typed A V) for the value V : A
; With a term are kept, as (Marks K N P Z), how many binders outside it reads, the first
; level above its free variables, whether it has a universe parameter or a let.
(= (kernel:node $form)
   (let $key (kernel:key $form)
     (case (collapse (match &kernel:nodes (Node $key $e) $e))
       (((cons $e ()) $e)
        (() (let* (($marks (kernel:marks-of $form)) ($e (kernel:fresh))
                   ($_node (add-atom &kernel:nodes (Node $key $e)))
                   ($_term (add-atom &kernel:terms (Term $e $form $marks))))
              $e))))))

; A node is found by its kind and two numbers.
(= (kernel:key $form)
   (case $form
     (((Bound $i) (Bound $i 0)) ((Nat $n) (Nat $n 0)) ((Sort $l) (Sort (kernel:number $l) 0))
      ((Bytes $xs) (Bytes (kernel:number $xs) 0))
      ((Str $codes) (Str (kernel:number $codes) 0)) ((Const $c $ls) (Const $c (kernel:number $ls)))
      ($_ $form))))

; The two parts of a node, and the number of binders that the second one is under; and the
; node with these parts.
(= (kernel:parts $form)
   (case $form
     (((App $a $b) (Parts App 0 $a $b)) ((Lam $a $b) (Parts Lam 1 $a $b))
      ((Pi $a $b) (Parts Pi 1 $a $b)) ((Let $a $b) (Parts Let 1 $a $b))
      ((Typed $a $b) (Parts Typed 0 $a $b)) ($_ Leaf))))

(= (kernel:whole $kind $a $b)
   (case $kind
     ((App (App $a $b)) (Lam (Lam $a $b)) (Pi (Pi $a $b)) (Let (Let $a $b))
      (Typed (Typed $a $b)))))

(= (kernel:form $e)
   (kernel:only (collapse (match &kernel:terms (Term $e $form $_marks) $form))))
(= (kernel:marks $e)
   (kernel:only (collapse (match &kernel:terms (Term $e $_form $marks) $marks))))

(= (kernel:marks-of $form)
   (case (kernel:parts $form)
     (((Parts $kind $under $a $b)
       (let* (((Marks $j $m $o $y) (kernel:marks $a)) ((Marks $k $n $p $z) (kernel:marks $b)))
         (Marks (kernel:larger $j (- $k $under)) (kernel:larger $m $n) (kernel:either $o $p)
                (if (== $kind Let) true (kernel:either $y $z)))))
      (Leaf
       (case $form
         (((Bound $i) (Marks (+ $i 1) 0 false false))
          ((Local $n $a)
           (let (Marks $_k $_n $p $z) (kernel:marks $a) (Marks 0 (+ $n 1) $p $z)))
          ((Sort $l) (Marks 0 0 (kernel:do HasParam $l) false))
          ((Const $_c $ls)
           (Marks 0 0 (kernel:some (Is true) (kernel:each HasParam $ls)) false))
          ($_ (Marks 0 0 false false))))))))

; ---- Replacement. An operation says what becomes of a part of a term below K binders, or
; that its parts follow (Inside). Terms put in have no loose variables, so nothing is
; shifted.
;   (Open ES)        the terms ES for the outermost loose variables, innermost first
;   (Close N X)      the variable X of level N becomes the one of a new binder
;   (Put M XS ES)    the terms ES for the terms XS, which have variables from level M on
;   (Levels PS LS)   the levels LS for the universe parameters PS
(= (kernel:image $op $e) (kernel:below $op (kernel:number $op) 0 $e))

(= (kernel:below $op $o $k $e)
   (let (Seen $form $marks)
        (kernel:only (collapse (match &kernel:terms (Term $e $form $marks) (Seen $form $marks))))
     (case (kernel:change $op $k $e $form $marks)
       ((Inside
         (case (collapse (match &kernel:images (Image $o $k $e $r) $r))
           (((cons $r ()) $r)
            (() (let* (($r (kernel:rebuilt $op $o $k $e $form))
                       ($_ (add-atom &kernel:images (Image $o $k $e $r))))
                  $r)))))
        ($r $r)))))

(= (kernel:rebuilt $op $o $k $e $form)
   (case (kernel:parts $form)
     (((Parts $kind $under $a $b)
       (let* (($c (kernel:below $op $o $k $a)) ($d (kernel:below $op $o (+ $k $under) $b)))
         (kernel:node (kernel:whole $kind $c $d))))
      (Leaf $e))))

(= (kernel:change (Open $es) $k $e $form (Marks $i $_n $_p $_z))
   (if (<= $i $k) $e (case $form (((Bound $j) (index-atom $es (- $j $k))) ($_ Inside)))))
(= (kernel:change (Close $m $x) $k $e $_form (Marks $_i $n $_p $_z))
   (if (== $e $x) (kernel:node (Bound $k)) (if (<= $n $m) $e Inside)))
(= (kernel:change (Put $m $xs $es) $_k $e $_form (Marks $_i $n $_p $_z))
   (if (<= $n $m) $e (kernel:at-place $xs $es $e Inside)))
(= (kernel:change (Levels $ps $ls) $_k $e $form (Marks $_i $_n $p $_z))
   (if $p
       (case $form
         (((Sort $l) (kernel:node (Sort (kernel:do (Level $ps $ls) $l))))
          ((Const $c $ms) (kernel:node (Const $c (kernel:each (Level $ps $ls) $ms))))
          ($_ Inside)))
       $e))

(= (kernel:do (Image $op) $e) (kernel:image $op $e))
(= (kernel:open $b $es) (kernel:image (Open $es) $b))

; The function (HEAD is Lam) or product (Pi) over the variables XS, innermost first.
(= (kernel:over $head $xs $b)
   (case $xs
     ((() $b)
      ((cons $x $outer)
       (let* (((Local $n $a) (kernel:form $x)) ($c (kernel:image (Close $n $x) $b)))
         (kernel:over $head $outer (kernel:node (kernel:whole $head $a $c))))))))

; COUNT binders opened at variables from level N on, put before XS.
(= (kernel:opened $count $n $xs $t)
   (if (== $count 0) (Opened $xs $t)
       (let* (((Pi $a $b) (kernel:form $t)) ($x (kernel:node (Local $n $a))))
         (kernel:opened (- $count 1) (+ $n 1) (cons $x $xs) (kernel:open $b (cons $x ()))))))

(= (kernel:inside $count $t)
   (if (== $count 0) $t (let (Pi $_a $b) (kernel:form $t) (kernel:inside (- $count 1) $b))))

; The number of binders of a product, and the node at its end.
(= (kernel:end $t $count)
   (case (kernel:form $t)
     (((Pi $_a $b) (kernel:end $b (+ $count 1))) ($form (End $count $form)))))

; F at the arguments ES, the last one first, and the way back.
(= (kernel:apply $f $es)
   (case $es ((() $f) ((cons $e $more) (kernel:node (App (kernel:apply $f $more) $e))))))
(= (kernel:spine $e)
   (case (kernel:form $e)
     (((App $f $a) (let (Spine $g $es) (kernel:spine $f) (Spine $g (cons $a $es))))
      ($_ (Spine $e ())))))

; ---- Lines. A line (Proved S A B T) says A = B : T. Its scope S lists the variables that
; this rests on, the innermost first, each as (Free N X) with its level. Their levels go
; down, and their types mention only variables further out in S.
(= (kernel:raw $i)
   (kernel:only (collapse (match &kernel:lines (Line $i $s $a $b $t) (Proved $s $a $b $t)))))

(= (kernel:line $i)
   (let (Proved $s $a $b $t) (kernel:raw $i)
     (Proved $s (kernel:force $a) (kernel:force $b) $t)))

; ---- Deferred endpoints. Types and scopes are needed when checking a step.
; Read endpoints at a use that inspects them. A suspended application or
; abstraction has already checked its premises. Its children belong to the
; same graph and the number of the suspension cannot be reused in this file.
(= (kernel:suspend $shape)
   (let* (($id (kernel:fresh)) ($_ (add-atom &kernel:holds (Hold $id $shape))))
     (Waiting $id)))

(= (kernel:defer $shape)
   (case $shape
     (((App (Waiting $_f) $_x) (kernel:suspend $shape))
      ((App $_f (Waiting $_x)) (kernel:suspend $shape))
      ((App $_f $_x) (kernel:node $shape))
      ((Under $_n $_x $_a $_b) (kernel:suspend $shape)))))

(= (kernel:joint $s $left $right $t)
   (let* (($l (kernel:defer $left)) ($r (if (== $left $right) $l (kernel:defer $right))))
     (Proved $s $l $r $t)))

; A mixed spine can be closed in one walk. A frame's number codes
; its complete sequence of local references, innermost first.
(= (kernel:force $x) (kernel:render $x 0 () Start))

(= (kernel:render $ref $frame $xs $top)
   (case $ref
     (((Waiting $id)
       (case (collapse (match &kernel:rendered (Rendered $id $frame $e) $e))
         (((cons $e ()) $e)
          (() (let* (($shape (kernel:only (collapse (match &kernel:holds (Hold $id $node) $node))))
                     ($e (kernel:build $shape $frame $xs $top))
                     ($_ (add-atom &kernel:rendered (Rendered $id $frame $e))))
                $e)))))
      ($_ (if (== $frame 0) $ref
              (kernel:below (Closing $xs $top) (kernel:pair Closing $frame) 0 $ref))))))

(= (kernel:build $shape $frame $xs $top)
   (case $shape
     (((App $f $x)
       (kernel:node (App (kernel:render $f $frame $xs $top) (kernel:render $x $frame $xs $top))))
      ((Under $n $x $a $b)
       (let* (($domain (kernel:render $a $frame $xs $top))
              ($inside (kernel:pair $x $frame)) ($limit (kernel:extend $top $n))
              ($body (kernel:render $b $inside (cons $x $xs) $limit)))
         (kernel:node (Lam $domain $body)))))))

(= (kernel:extend $top $n)
   (case $top ((Start (+ $n 1)) (Sparse Sparse) ($_ (if (== $top $n) (+ $n 1) Sparse)))))

; Check the whole local reference, including its type. Level alone
; does not distinguish two variables from different scopes.
(= (kernel:change (Closing $xs $top) $k $e $form (Marks $_i $n $_p $_z))
   (if (== $n 0) $e
       (case $form
         (((Local $m $_a) (kernel:resolve $xs $top $k $e $m))
          ($_ Inside)))))

(= (kernel:resolve $xs $top $k $e $m)
   (case (kernel:position $xs $top $e $m)
     ((Missing $e) ((Found $j) (kernel:node (Bound (+ $k $j)))))))

(= (kernel:position $xs $top $e $m)
   (if (== $top Sparse) (kernel:find-local $xs 0 $e)
       (if (< $m $top)
           (let $j (- $top (+ $m 1))
             (if (< $j (size-atom $xs))
                 (if (== $e (index-atom $xs $j)) (Found $j) Missing)
                 Missing))
           Missing)))

(= (kernel:find-local $xs $k $e)
   (case $xs
     ((() Missing)
      ((cons $x $more)
       (if (== $e $x) (Found $k) (kernel:find-local $more (+ $k 1) $e))))))

; What rests on S and what rests on T, together.
(= (kernel:join $s $t)
   (if (== $s $t) $s
       (case (Pair $s $t)
         (((Pair () $_) $t)
          ((Pair $_ ()) $s)
          ((Pair (cons (Free $m $x) $u) (cons (Free $n $y) $v))
           (if (< $m $n) (cons (Free $n $y) (kernel:join $s $v))
               (if (< $n $m) (cons (Free $m $x) (kernel:join $u $t))
                   (if (== $x $y) (cons (Free $m $x) (kernel:join $u $v)) (empty)))))))))

(= (kernel:within $s $t) (== (kernel:join $s $t) $t))
(= (kernel:scope $xs)
   (case $xs
     ((() ())
      ((cons $x $more)
       (let (Local $n $_a) (kernel:form $x) (kernel:join ((Free $n $x)) (kernel:scope $more)))))))

; The scope S together with those of the lines IS.
(= (kernel:rest $is $s)
   (case $is
     ((() $s)
      ((cons $i $more)
       (let (Proved $u $_a $_b $_t) (kernel:line $i) (kernel:rest $more (kernel:join $s $u)))))))

; The scope outside the binders for XS, which must be the innermost variables of S in this
; order. M is the level of the last one.
(= (kernel:leave $xs $m $s)
   (case $xs
     ((() (Outside $m $s))
      ((cons $x $more) (let (cons (Free $n $x) $outer) $s (kernel:leave $more $n $outer))))))

; ---- Rules. The conclusion of a step from those of the lines that it cites. A line also
; shows the type of its left side. A variable that occurs twice in the patterns asks for
; equal terms.

; A new variable of level N, above all that its type rests on. The type is the left side of
; line I.
(= (kernel:derive (Var $n $i))
   (let* (((Proved $s $a $_b $k) (kernel:line $i)) ((Sort $_l) (kernel:form $k))
          (true (kernel:do Natural $n)) (true (<= (kernel:above $s) $n))
          ($x (kernel:node (Local $n $a))))
     (Proved (cons (Free $n $x) $s) $x $x $a)))
(= (kernel:above $s) (case $s ((() 0) ((cons (Free $n $_x) $_outer) (+ $n 1)))))

(= (kernel:derive (Sort $l $m))
   (let* (($_l (kernel:do HasParam $l)) ($_m (kernel:do HasParam $m))
          (true (kernel:same-level $l $m)))
     (Proved () (kernel:node (Sort $l)) (kernel:node (Sort $m)) (kernel:node (Sort (Succ $l))))))

; A constant. It is called by the number of its name in the file.
(= (kernel:derive (Const $id $ls $ms))
   (let* (($_ls (kernel:each HasParam $ls)) ($_ms (kernel:each HasParam $ms))
          ($c (kernel:at "in" $id)) ((Constant $_c $ps $t) (kernel:constant $c))
          (true (kernel:fit $ps $ls)) (true (kernel:every SameLevel (kernel:pairs $ls $ms))))
     (Proved () (kernel:node (Const $c $ls)) (kernel:node (Const $c $ms))
             (kernel:image (Levels $ps $ls) $t))))

; The value of a constant, or the rule of a recursor at the constructor with the number AT.
(= (kernel:derive (Equation $id $at $ls))
   (let* (($_ls (kernel:each HasParam $ls))
          ($c (kernel:at "in" $id)) ($k (kernel:at "in" $at))
          ((Equation $_c $_k $ps $l $r $t) (kernel:equation $c $k))
          (true (kernel:fit $ps $ls)) ($op (Levels $ps $ls)))
     (Proved () (kernel:image $op $l) (kernel:image $op $r) (kernel:image $op $t))))

(= (kernel:derive (Symm $i))
   (let (Proved $s $a $b $t) (kernel:line $i) (Proved $s $b $a $t)))

(= (kernel:derive (Trans $i $j))
   (let* (((Proved $s $a $b $t) (kernel:line $i)) ((Proved $u $b $c $t) (kernel:line $j)))
     (Proved (kernel:join $s $u) $a $c $t)))

; Equal types have the same elements.
(= (kernel:derive (Conv $i $j))
   (let* (((Proved $s $a $b $k) (kernel:line $i)) ((Sort $_l) (kernel:form $k))
          ((Proved $u $c $d $a) (kernel:line $j)))
     (Proved (kernel:join $s $u) $c $d $b)))

; The argument's type must match even if it is absent from the result.
; A dependent codomain demands the actual argument before publication.
(= (kernel:derive (App $i $j))
   (let* (((Proved $s $f $g $p) (kernel:raw $i)) ((Pi $a $b) (kernel:form $p))
          ((Proved $u $x $y $a) (kernel:raw $j))
          ((Marks $k $_n $_p $_z) (kernel:marks $b))
          ($t (if (== $k 0) $b (kernel:open $b (cons (kernel:force $x) ())))))
     (kernel:joint (kernel:join $s $u) (App $f $x) (App $g $y) $t)))

; A function or a product. The domain, its universe and the body type
; are checked now. An application can consume a suspended lambda.
(= (kernel:derive (Bind $head $v $i $j))
   (let* (((Proved $s $a $c $k) (kernel:line $i)) ((Sort $l) (kernel:form $k))
          ((Proved $u $b $d $t) (kernel:raw $j)) ($x (kernel:do LeftOf $v))
          ((Local $n $a) (kernel:form $x))
          ((Outside $_n $outer) (kernel:leave (cons $x ()) 0 (kernel:rest (cons $v ()) $u)))
          ($scope (kernel:join $s $outer)))
     (case $head
       ((Lam (kernel:joint $scope (Under $n $x $a $b) (Under $n $x $c $d)
               (kernel:over Pi (cons $x ()) $t)))
        (Pi (let (Sort $m) (kernel:form $t)
              (Proved $scope (kernel:over Pi (cons $x ()) (kernel:force $b))
                      (kernel:node (Pi $c (kernel:image (Close $n $x) (kernel:force $d))))
                      (kernel:node (Sort (IMax $l $m))))))))))

(= (kernel:derive (Eta $i))
   (let* (((Proved $s $f $_g $t) (kernel:line $i)) ((Pi $a $_b) (kernel:form $t))
          ($b (kernel:node (App $f (kernel:node (Bound 0))))))
     (Proved $s (kernel:node (Lam $a $b)) $f $t)))

; Two proofs of one proposition are equal.
(= (kernel:derive (Irrelevant $i $j $k))
   (let* (((Proved $s $p $_q $sort) (kernel:line $i)) ((Sort Zero) (kernel:form $sort))
          ((Proved $u $a $_a $p) (kernel:line $j)) ((Proved $v $b $_b $p) (kernel:line $k)))
     (Proved (kernel:join $s (kernel:join $u $v)) $a $b $p)))

; A function of variables at as many arguments. VS are lines of the variables, J is that of
; the body and IS are those of the arguments, all with the innermost variable first.
(= (kernel:derive (Beta $vs $j $is))
   (let* (((Proved $s $e $_e $t) (kernel:line $j)) ($xs (kernel:each LeftOf $vs))
          ($es (kernel:each LeftOf $is))
          ((Outside $m $u) (kernel:leave $xs 0 (kernel:rest $vs $s))) ($put (Put $m $xs $es)))
     (Proved (kernel:inputs $put $xs $is $u) (kernel:apply (kernel:over Lam $xs $e) $es)
             (kernel:image $put $e) (kernel:image $put $t))))

(= (kernel:do LeftOf $i) (let (Proved $_s $a $_b $_t) (kernel:line $i) $a))

; The lines IS give the variables XS arguments of their types.
(= (kernel:inputs $put $xs $is $s)
   (case (Pair $xs $is)
     (((Pair () ()) $s)
      ((Pair (cons $x $more) (cons $i $others))
       (let* (((Local $_n $a) (kernel:form $x)) ($t (kernel:image $put $a))
              ((Proved $u $_e $_f $t) (kernel:line $i)))
         (kernel:inputs $put $more $others (kernel:join $s $u)))))))

; ---- Structures. A type with one constructor is a structure if its type and that of the
; constructor are written as products and projections are permitted.
; (Structure PS C T NP NI NF L ETA) has its universe
; parameters, its constructor C : T, the numbers of its parameters, indices and fields,
; its sort, and whether eta is allowed.
(= (kernel:structure $s)
   (let* (((Inductive $_s (Says $_cs $np $ni $_nested $rec $info) (cons $c ())) (kernel:inductive $s))
          ($eta (kernel:projection $info $rec $ni))
          ((Constant $_s1 $ps $k) (kernel:constant $s)) ((End $n (Sort $l)) (kernel:end $k 0))
          ($n (+ $np $ni)) ((Constant $_c $_ps $t) (kernel:constant $c))
          ((End $m $_form) (kernel:end $t 0)))
     (Structure $ps $c $t $np $ni (- $m $np) $l $eta)))

; Field F of x = y, an element of a structure. If this might be a proposition, then the
; field and all earlier ones that the rest of the constructor's type depends on must be
; propositions: the lines IS say so for the earlier ones.
(= (kernel:derive (Field $f $i $j $is $k))
   (let* (((Proved $s $a $_b $q) (kernel:line $i)) ((Proved $u $x $y $a) (kernel:line $j))
          ((Spine $h $es) (kernel:spine $a)) ((Const $c $ls) (kernel:form $h))
          ((Structure $ps $_c $t $np $ni $_nf $level $_eta) (kernel:structure $c))
          (true (kernel:fit $ps $ls))
          ($l (kernel:do (Level $ps $ls) $level)) ((Sort $l) (kernel:form $q))
          ($data (if (kernel:declares) true (kernel:no-higher (Succ Zero) $l)))
          ($p (kernel:inside $np (kernel:image (Levels $ps $ls) $t)))
          ((Domain $v $d) (kernel:domain $c $x $data $f 0 $p (kernel:params-in $es $np $ni) $is
                                         (kernel:join $s $u)))
          ((Proved $r $d $_d $o) (kernel:line $k)) ((Sort $m) (kernel:form $o))
          (true (if $data true (kernel:same-level $m Zero))))
     (Proved (kernel:join $v $r) (kernel:do (FieldOf $c $x) $f) (kernel:do (FieldOf $c $y) $f) $d)))

(= (kernel:do (FieldOf $c $x) $f) (kernel:node (App (kernel:node (Proj $c $f)) $x)))

; The parameters, if ES are NP parameters and NI indices, the last one first.
(= (kernel:params-in $es $np $ni)
   (if (== $ni 0) (if (== (size-atom $es) $np) $es (empty))
       (let (cons $_index $more) $es (kernel:params-in $more $np (- $ni 1)))))

; The type of field F, when P is the type of the constructor from field G on, and ES are
; the parameters and the earlier fields of X.
(= (kernel:domain $c $x $data $f $g $p $es $is $s)
   (let* (((Pi $a $b) (kernel:form $p)) ($d (kernel:open $a $es)))
     (if (== $f $g) (let () $is (Domain $s $d))
         (let $more (cons (kernel:do (FieldOf $c $x) $g) $es)
           (if (if $data false (kernel:depends $b $es))
               (let* (((cons $i $others) $is) ((Proved $u $d $_d $k) (kernel:line $i))
                      ((Sort Zero) (kernel:form $k)) ($w (kernel:join $s $u)))
                 (kernel:domain $c $x $data $f (+ $g 1) $b $more $others $w))
               (kernel:domain $c $x $data $f (+ $g 1) $b $more $is $s))))))

; The innermost variable of B occurs if its value matters.
(= (kernel:depends $b $es)
   (let* (($p (kernel:node (Sort Zero))) ($q (kernel:node (Sort (Succ Zero)))))
     (if (== (kernel:open $b (cons $p $es)) (kernel:open $b (cons $q $es))) false true)))

; A field of the constructor at arguments, which the lines KS prove, is the argument.
(= (kernel:derive (Project $i $j $ks))
   (let* (((Proved $s $a $_a $t) (kernel:line $i)) ((App $p $m) (kernel:form $a))
          ((Proj $c $f) (kernel:form $p)) ((Spine $h $es) (kernel:spine $m))
          ((Const $ctor $ls) (kernel:form $h))
          ((Structure $ps $ctor $type $np $_ni $nf $_level $_eta) (kernel:structure $c))
          (true (== (size-atom $es) (+ $np $nf))) (true (kernel:fit $ps $ls))
          ((Proved $u $v $_v $t) (kernel:line $j)) ($v (index-atom $es (- $nf (+ $f 1))))
          ((Arguments $w $es $_end)
           (kernel:arguments $s (kernel:image (Levels $ps $ls) $type) $ks ())))
     (Proved (kernel:join $w $u) $a $v $t)))

; The lines KS prove arguments of the product T. ES are the arguments so far, the last one
; first, and S is what they rest on. The rest of T is left.
(= (kernel:arguments $s $t $ks $es)
   (case $ks
     ((() (Arguments $s $es $t))
      ((cons $k $more)
       (let* (((Pi $a $b) (kernel:form $t)) ((Proved $u $e $_e $a) (kernel:line $k))
              ($rest (kernel:open $b (cons $e ()))))
         (kernel:arguments (kernel:join $s $u) $rest $more (cons $e $es)))))))

; An element of a structure is the constructor at its parameters and its fields, if the
; structure has no indices and is not recursive.
(= (kernel:derive (Rebuild $i $j))
   (let* (((Proved $s $x $_x $t) (kernel:line $i)) ((Proved $u $r $_r $t) (kernel:line $j))
          ((Spine $h $es) (kernel:spine $t)) ((Const $c $ls) (kernel:form $h))
          ((Structure $ps $ctor $_type $np $ni $nf $_l true) (kernel:structure $c)) (0 $ni)
          (true (kernel:fit $ps $ls))
          ($g (kernel:node (Const $ctor $ls))) ($params (kernel:params-in $es $np $ni))
          ($fields (kernel:each (FieldOf $c $x) (kernel:count 0 $nf)))
          ($r (kernel:apply $g (kernel:onto $fields $params))))
     (Proved (kernel:join $s $u) $x $r $t)))

; ---- What is declared. (Constant C PS T) has the universe parameters PS and the type T.
; (Equation C K PS L R T) is the rule of the recursor C at the constructor K, or the value
; of C, if K is the empty name. (Inductive C (Says CS NP NI NESTED REC POLICY) KS)
; retains the checked block names, parameter, index and nested-family counts, recursion
; and its policy, and constructor names. (Assumption C) records an extra axiom.
(= (kernel:constant $c)
   (kernel:only (collapse (match &kernel:constants (Constant $c $ps $t) (Constant $c $ps $t)))))
(= (kernel:equation $c $k)
   (kernel:only (collapse (match &kernel:equations (Equation $c $k $ps $l $r $t)
                                                   (Equation $c $k $ps $l $r $t)))))
(= (kernel:inductive $c)
   (kernel:only (collapse (match &kernel:inductives (Inductive $c $says $ks)
                                                    (Inductive $c $says $ks)))))

; New facts. Every name is declared once.
(= (kernel:declare $facts)
   (let* (($cs (kernel:declared $facts)) (true (kernel:distinct $cs))
          (true (kernel:every Fresh $cs)))
     (kernel:each Add $facts)))

(= (kernel:declared $facts)
   (case $facts
     ((() ())
      ((cons (Constant $c $_ps $_t) $more) (cons $c (kernel:declared $more)))
      ((cons $_ $more) (kernel:declared $more)))))

(= (kernel:do Fresh $c) (== (collapse (kernel:constant $c)) ()))
(= (kernel:do Add $fact)
   (case $fact
     (((Constant $_c $_ps $_t) (add-atom &kernel:constants $fact))
      ((Equation $_c $_k $_ps $_l $_r $_t) (add-atom &kernel:equations $fact))
      ((Inductive $_c $_says $_ks) (add-atom &kernel:inductives $fact))
      ((Assumption $_c) (add-atom &kernel:assumptions $fact)))))

; ---- Statements of the library, as the tables write them. (all x A B) and (fun x A B) bind
; x, (at C LS) is a constant at levels, (lit N) a literal, and a number stands for a
; successor of Nat.zero. ENV has the meanings (Is X E) of the names, and new variables get
; levels from N on.
(= (kernel:written $env $n $e)
   (case $e
     (((all $x $a $b) (kernel:written-under Pi $env $n $x $a $b))
      ((fun $x $a $b) (kernel:written-under Lam $env $n $x $a $b))
      ((at $x $ls)
       (kernel:node (Const (kernel:library $x) (kernel:each (WrittenLevel $env) $ls))))
      ((Sort $l) (kernel:node (Sort (kernel:do (WrittenLevel $env) $l))))
      ((lit $k) (kernel:node (Nat $k)))
      ((cons $f $es) (kernel:written-at $env $n (kernel:written $env $n $f) $es))
      ($x (kernel:meaning $env $x)))))

(= (kernel:written-under $head $env $n $x $a $b)
   (let $y (kernel:node (Local $n (kernel:written $env $n $a)))
     (kernel:over $head (cons $y ()) (kernel:written (cons (Is $x $y) $env) (+ $n 1) $b))))

(= (kernel:written-at $env $n $f $es)
   (case $es
     ((() $f)
      ((cons $e $more)
       (kernel:written-at $env $n (kernel:node (App $f (kernel:written $env $n $e))) $more)))))

(= (kernel:do (WrittenLevel $env) $l)
   (case $l
     ((0 Zero) (1 (Succ Zero))
      (QuotLevel (let $u (kernel:meaning $env u)
                   (if (kernel:declares) (Max (Succ Zero) $u) $u)))
      ($_ (kernel:meaning $env $l)))))

(= (kernel:meaning $env $x)
   (case $env
     (((cons (Is $x $e) $_more) $e)
      ((cons $_ $more) (kernel:meaning $more $x))
      (() (case $x
            ((0 (kernel:meaning () Nat.zero))
             (1 (kernel:written () 0 (quote (Nat.succ 0))))
             (2 (kernel:written () 0 (quote (Nat.succ 1))))
             (Prop (kernel:node (Sort Zero)))
             ($_ (kernel:node (Const (kernel:library $x) ())))))))))

(= (kernel:library $x) (kernel:name (library:parts $x)))

; New variables XS for those that a statement begins with, each with a name and a type.
(= (kernel:given $vars $xs $n $env)
   (case $vars
     ((() (Given $xs $n $env))
      ((cons $var $more)
       (let $x (kernel:node (Local $n (kernel:written $env $n (index-atom $var 1))))
         (kernel:given $more (cons $x $xs) (+ $n 1) (cons (Is (index-atom $var 0) $x) $env)))))))

; The constant C as the library declares it: E is the type, over the parameters u and v.
(= (kernel:from-library $c $arity $e)
   (Constant $c (kernel:params $arity) (kernel:written (kernel:u-v) 0 $e)))
(= (kernel:params $count) (kernel:each Parameter (kernel:count 0 $count)))
(= (kernel:do Parameter $n) (Param $n))
(= (kernel:u-v) ((Is u (Param 0)) (Is v (Param 1))))
(= (kernel:do (FromLibrary $c) $parts)
   (let $found (library:statement $parts)
     (kernel:from-library $c (index-atom $found 0) (index-atom $found 1))))

; The constant C is declared as the library declares the name with these parts.
(= (kernel:standard $c $parts) (== (kernel:constant $c) (kernel:do (FromLibrary $c) $parts)))
(= (kernel:do Standard $parts) (kernel:standard (kernel:name $parts) $parts))

; What the library has is installed: an inductive type, alone in its block, with its type, its
; numbers of parameters and indices, whether it is recursive, and the names and types of its
; constructors; the equality, whose only constructor may have any name; the quotient, which
; is declared as a whole and after the equality.
(= (kernel:do Installed (Inductive $parts))
   (let* (((Inductive $np $ni $rec $names) (library:inductive $parts))
          ($c (kernel:name $parts)) ($ks (kernel:each Name $names))
          ((Inductive $_c (Says (cons $c ()) $np $ni 0 $rec $info) $ks) (kernel:inductive $c))
          ($_check (kernel:attribute $info false)))
     (kernel:every Standard (cons $parts $names))))
(= (kernel:do Installed Equality)
   (if (kernel:do Standard ("Eq")) (kernel:do OneConstructor ("Eq" "refl")) false))
(= (kernel:do Installed Quotient) (kernel:do Standard ("Quot")))
(= (kernel:do Name $parts) (kernel:name $parts))

; The type has one constructor, declared as the library's is, whatever its name is.
(= (kernel:do OneConstructor $parts)
   (let* (((cons $first $_part) $parts) ($d (kernel:name (cons $first ())))
          ((Inductive $_d $_says (cons $c ())) (kernel:inductive $d)))
     (kernel:standard $c $parts)))

; ---- Literals. They need the type of numbers of the library, which is looked up once.
(= (kernel:numbers)
   (if (get-state &kernel:numbers) true
       (let true (kernel:do Installed (Inductive ("Nat"))) (change-state! &kernel:numbers true))))

; A numeral is zero or the successor of the one before it.
(= (kernel:derive (Successor $n))
   (let* ((true (kernel:do Natural $n)) (true (kernel:numbers))
          ($b (if (== $n 0) (kernel:meaning () 0)
                  (kernel:written () 0 (Nat.succ (lit (- $n 1)))))))
     (Proved () (kernel:node (Nat $n)) $b (kernel:meaning () Nat))))

; A string is made of the list of its characters, each given by its code point. Line I
; types that.
(= (kernel:derive (Characters $codes $i))
   (let* ((true (kernel:every Scalar $codes)) ($list (kernel:characters $codes))
          ($b (kernel:written () 0 (quote (String.ofList $list))))
          ($t (kernel:meaning () String)) ((Proved $s $b $_b $t) (kernel:line $i)))
     (let $v (kernel:node (Str $codes))
       (Proved $s $v (if (kernel:declares) $v $b) $t))))

(= (kernel:characters $codes)
   (case $codes
     ((() (quote ((at List.nil (0)) Char)))
      ((cons $c $more)
       (let $rest (kernel:characters $more)
         (quote ((at List.cons (0)) Char (Char.ofNat (lit $c)) $rest)))))))

(= (kernel:do Scalar $c)
   (if (kernel:do Natural $c)
       (if (< $c 55296) true (if (< 57343 $c) (< $c 1114112) false)) false))

; The argument of a list constructor or of Array.mk at UInt8.
; Check the specialized type against the admitted declaration.
(= (kernel:at-byte $name $byte $kind)
   (let* (((Constant $_c $params $type) (kernel:constant (kernel:library $name)))
          ((cons $_u ()) $params)
          ((Pi $kind $body) (kernel:form (kernel:image (Levels $params (Zero)) $type))))
     (kernel:open $body (cons $byte ()))))

; ByteArray has one constructor. Read its name from the family.
(= (kernel:byte-library)
   (let* ((true (kernel:declares)) (true (kernel:numbers))
          ($kind (kernel:node (Sort (Succ Zero))))
          ($byte (kernel:meaning () UInt8)) ($t (kernel:meaning () ByteArray))
          ($natural (kernel:meaning () Nat)) ($pack (kernel:library ByteArray))
          ((Constant $_uint () $kind) (kernel:constant (kernel:library UInt8)))
          ((Constant $_from () $of) (kernel:constant (kernel:library UInt8.ofNat)))
          ($of (kernel:node (Pi $natural $byte)))
          ($list (kernel:written () 0 (quote ((at List (0)) UInt8))))
          ($list (kernel:at-byte List.nil $byte $kind))
          ($cons (kernel:node (Pi $byte (kernel:node (Pi $list $list)))))
          ($cons (kernel:at-byte List.cons $byte $kind))
          ($array (kernel:written () 0 (quote ((at Array (0)) UInt8))))
          ((Inductive $_a $_says $ctors) (kernel:inductive (kernel:library Array)))
          (true (kernel:some (Is (kernel:library Array.mk)) $ctors))
          ($build (kernel:node (Pi $list $array))) ($build (kernel:at-byte Array.mk $byte $kind))
          ((Constant $pack () $kind) (kernel:constant $pack))
          ((Inductive $pack $_info (cons $ctor ())) (kernel:inductive $pack))
          ((Constant $ctor () $wrap) (kernel:constant $ctor)) ($wrap (kernel:node (Pi $array $t))))
     (ByteLibrary $ctor $t)))

(= (kernel:do Byte $n) (if (kernel:do Natural $n) (< $n 256) false))
(= (kernel:octet-list $xs)
   (case $xs
     ((() (quote ((at List.nil (0)) UInt8)))
      ((cons $x $more)
       (let $tail (kernel:octet-list $more)
         (quote ((at List.cons (0)) UInt8 (UInt8.ofNat (lit $x)) $tail)))))))

(= (kernel:byte-data $xs)
   (let $list (kernel:octet-list $xs) (kernel:written () 0 (quote ((at Array.mk (0)) UInt8 $list)))))

(= (kernel:packed $ctor $xs)
   (kernel:node (App (kernel:node (Const $ctor ())) (kernel:byte-data $xs))))

; A typed representation licenses the literal. Equality to its whole
; representation still requires the separate eta rule.
(= (kernel:derive (Octets $xs $i))
   (let* ((true (kernel:every Byte $xs)) ((ByteLibrary $ctor $t) (kernel:byte-library))
          ($b (kernel:packed $ctor $xs)) ((Proved $s $b $_b $t) (kernel:line $i))
          ($x (kernel:node (Bytes $xs))))
     (Proved $s $x $x $t)))

; Projection zero of an already typed literal reads its data.
(= (kernel:read-first $type $i)
   (let* (((Proved $s $a $_a $t) (kernel:line $i)) ((App $p $x) (kernel:form $a))
          ((Proj $c 0) (kernel:form $p)) ($c (kernel:library $type))
          ($_shape (kernel:structure $c)))
     (ReadingFirst $s $a $t (kernel:form $x))))

(= (kernel:derive (ByteData $i $j))
   (let* ((true (kernel:declares))
          ((ReadingFirst $s $a $t (Bytes $xs)) (kernel:read-first ByteArray $i))
          ($data (kernel:byte-data $xs)) ((Proved $u $data $_d $t) (kernel:line $j)))
     (Proved (kernel:join $s $u) $a $data $t)))

; Encode the scalar values in the literal. Its list representation
; must have this exact byte field by an independent equation.
(= (kernel:tail-byte $n) (+ 128 (% $n 64)))
(= (kernel:do Encode $x)
   (if (< $x 128) (cons $x ())
       (let* (($y (integer:shift-right $x 6)) ($last (kernel:tail-byte $x)))
         (if (< $x 2048) (cons (+ 192 $y) (cons $last ()))
             (let* (($z (integer:shift-right $y 6)) ($end (cons (kernel:tail-byte $y) (cons $last ()))))
               (if (< $x 65536) (cons (+ 224 $z) $end)
                   (cons (+ 240 (integer:shift-right $z 6)) (cons (kernel:tail-byte $z) $end))))))))

(= (kernel:derive (TextData $i $j $k))
   (let* (((ByteLibrary $ctor $t) (kernel:byte-library))
          ((ReadingFirst $s $a $t (Str $codes)) (kernel:read-first String $i))
          ($xs (kernel:flat (kernel:each Encode $codes)))
          ($literal (kernel:node (Bytes $xs))) ((Proved $u $literal $_l $t) (kernel:line $j))
          ($list (kernel:characters $codes))
          ($written (kernel:written () 0 (quote (String.ofList $list))))
          ($seen (kernel:do (FieldOf (kernel:library String) $written) 0))
          ($b (kernel:packed $ctor $xs)) ((Proved $v $seen $b $t) (kernel:line $k)))
     (Proved (kernel:join (kernel:join $s $u) $v) $a $literal $t)))

; ---- Operations on literals. One is computed here if its constant satisfies the laws of
; the table, which determine its values. (Licence I NAME F ENV) says that the laws NAME
; were proved for the constant F, and what the names in them mean. The constant has the type
; that the library gives it. Laws of no constant are about the two truth values.
(= (kernel:answer (Laws $name $roles))
   (let* (((Family $_kind $f $clauses) (literal:family $name)) (true (kernel:numbers))
          (true (if (== $f None) (kernel:every Standard (("Bool" "true") ("Bool" "false")))
                    (kernel:do Standard (library:parts $f))))
          ($env (kernel:clauses $clauses $roles ())) ($i (kernel:next-line))
          ($_ (add-atom &kernel:licences (Licence $i $name $f $env))))
     $i))

(= (kernel:licence $i)
   (kernel:only (collapse (match &kernel:licences (Licence $i $name $f $env)
                                                  (Licence $i $name $f $env)))))

; Each clause has a role, the number of a licence or of a line, except for those that only
; help to find a proof.
(= (kernel:clauses $clauses $roles $env)
   (case $clauses
     ((() (let () $roles $env))
      ((cons (abbrev $_x $_e) $more) (kernel:clauses $more $roles $env))
      ((cons (unfold $_x $_e) $more) (kernel:clauses $more $roles $env))
      ((cons $clause $more)
       (let (cons $i $others) $roles
         (kernel:clauses $more $others (kernel:clause $clause $i $env)))))))

(= (kernel:clause $clause $i $env)
   (case $clause
     (((family $_key $name)
       (let (Licence $_i $name $_f $more) (kernel:licence $i) (kernel:append $more $env)))
      ((have $x $vars $a $_e)
       (let* (((Given $xs $n $inner) (kernel:given $vars () 0 $env))
              ((Proved () $f $_f $t) (kernel:line $i))
              ($t (kernel:over Pi $xs (kernel:written $inner $n $a))))
         (cons (Is $x $f) $env)))
      ((law $_key $vars $l $r $a)
       (let* (((Given $xs $n $inner) (kernel:given $vars () 0 $env))
              ((Proved $s $b $c $t) (kernel:line $i)) ($b (kernel:written $inner $n $l))
              ($c (kernel:written $inner $n $r)) ($t (kernel:written $inner $n $a))
              (true (kernel:within $s (kernel:scope $xs))))
         $env)))))

; A previous right endpoint can supply a large numeral without
; repeating its digits. This is only an abbreviation for Compute.
; It carries no equation from the line that supplied the numeral.
(= (kernel:do Operand (Literal $n)) $n)
(= (kernel:do Operand (Result $i))
   (let* (((Proved $_s $_a $b $_t) (kernel:raw $i))
          ((Nat $n) (kernel:form $b)))
     $n))

(= (kernel:do Operand (Predecessor $i))
   (let* (($n (kernel:do Operand (Result $i)))
          (true (kernel:do Natural $n)) (false (== $n 0)))
     (- $n 1)))

(= (kernel:derive (SuccessorFrom $operand))
   (let $n (kernel:do Operand $operand)
     (kernel:derive (Successor $n))))

(= (kernel:derive (ComputeFrom $i $operands))
   (let $ns (kernel:each Operand $operands)
     (kernel:derive (Compute $i $ns))))

; The operands NS are listed with the last one first.
(= (kernel:derive (Compute $i $ns))
   (let* (((Licence $_i $name $f $_env) (kernel:licence $i)) (true (kernel:every Natural $ns))
          ($value (kernel:value $name $ns)))
     (Proved () (kernel:apply (kernel:meaning () $f) (kernel:each Numeral $ns))
             (kernel:written () 0 $value)
             (kernel:meaning () (case $value (((lit $_n) Nat) ($_ Bool)))))))

(= (kernel:do Numeral $n) (kernel:node (Nat $n)))

(= (kernel:value $name $operands)
   (case $operands
     (((cons $n ()) (let log2 $name (lit (if (== $n 0) 0 (- (integer:bit-length $n) 1)))))
      ((cons $n (cons $m ()))
       (case $name
         ((add (lit (+ $m $n)))
          (sub (lit (if (< $m $n) 0 (- $m $n))))
          (mul (lit (* $m $n)))
          (pow (lit (kernel:power $m $n)))
          (shiftLeft (lit (if (== $m 0) 0 (integer:shift-left $m $n))))
          (shiftRight
           (lit (if (<= (integer:bit-length $m) $n) 0 (integer:shift-right $m $n))))
          (beq (if (== $m $n) Bool.true Bool.false))
          (ble (if (<= $m $n) Bool.true Bool.false))
          (div (lit (if (== $n 0) 0 (kernel:quotient-of $m $n))))
          (modCore (lit (if (== $n 0) $m (% $m $n))))
          (modWrap (lit (if (== $n 0) $m (% $m $n))))
          (gcd (lit (kernel:gcd $m $n)))
          (land (lit (integer:and $m $n)))
          (lor (lit (integer:or $m $n)))
          (xor (lit (integer:xor $m $n)))))))))

; N = Q D + R, for U = 1. The quotient is found from its highest binary place down.
(= (kernel:divided $n $d $u)
   (if (< $n $d) (Division 0 $n)
       (let (Division $q $r) (kernel:divided $n (+ $d $d) (+ $u $u))
         (if (< $r $d) (Division $q $r) (Division (+ $q $u) (- $r $d))))))

; For positive D, the nonnegative quotient and remainder determine N.
; The division here is exact, and its answer is checked before use.
(= (kernel:quotient-of $n $d)
   (let $r (% $n $d)
     (kernel:checked-quotient $n $d (/ (- $n $r) $d) $r)))

(= (kernel:checked-quotient $n $d $q $r)
   (let* ((true (kernel:do Natural $q)) (true (kernel:do Natural $r))
          (true (< $r $d)) (true (== (+ (* $q $d) $r) $n)))
     $q))

(= (kernel:power $m $n)
   (if (== $n 0) 1
       (let* (((Division $h $r) (kernel:divided $n 2 1)) ($p (kernel:power $m $h)))
         (if (== $r 0) (* $p $p) (* (* $p $p) $m)))))

(= (kernel:gcd $m $n) (if (== $m 0) $n (kernel:gcd (% $n $m) $m)))

; ---- Reading. A record of the file defines a name ("in"), a level ("il") or an expression
; ("ie") with a number, or it declares something. Name 0 is the empty one and level 0 is
; Zero.

; Every file begins with nothing in the spaces and the cells of the kernel. These are all.
(= (kernel:start)
   (let* (($_ (kernel:forget)) ($_next (change-state! &kernel:next 1))
          ($_line (change-state! &kernel:line 0)) ($_claims (change-state! &kernel:claims ()))
          ($_numbers (change-state! &kernel:numbers false))
          ($_asked (change-state! &kernel:asked Nothing))
          ($_name (add-atom &kernel:file (At "in" 0 0))))
     (add-atom &kernel:file (At "il" 0 Zero))))

(= (kernel:forget)
   (let* (($_a (remove-atom &kernel:pairs (Pair $_a1 $_a2 $_a3)))
          ($_b (remove-atom &kernel:nodes (Node $_b1 $_b2)))
          ($_c (remove-atom &kernel:terms (Term $_c1 $_c2 $_c3)))
          ($_d (remove-atom &kernel:images (Image $_d1 $_d2 $_d3 $_d4)))
          ($_holds (remove-atom &kernel:holds (Hold $_id $_body)))
          ($_rendered (remove-atom &kernel:rendered (Rendered $_held $_keys $_out)))
          ($_e (remove-atom &kernel:lines (Line $_e1 $_e2 $_e3 $_e4 $_e5)))
          ($_f (remove-atom &kernel:constants (Constant $_f1 $_f2 $_f3)))
          ($_g (remove-atom &kernel:equations (Equation $_g1 $_g2 $_g3 $_g4 $_g5 $_g6)))
          ($_h (remove-atom &kernel:inductives (Inductive $_h1 $_h2 $_h3)))
          ($_i (remove-atom &kernel:assumptions (Assumption $_i1)))
          ($_j (remove-atom &kernel:licences (Licence $_j1 $_j2 $_j3 $_j4)))
          ($_k (remove-atom &kernel:file (At $_k1 $_k2 $_k3))))
     (remove-atom &kernel:expanded (Expanded $_l1 $_l2 $_l3))))

(= (kernel:at $table $id)
   (kernel:only (collapse (match &kernel:file (At $table $id $x) $x))))
(= (kernel:do (At $table) $id) (kernel:at $table $id))

(= (kernel:heard $record)
   (case $record
     (((JsonObject ((JsonPair $a $u) (JsonPair $b $v)))
       (if (kernel:some (Is $a) ("in" "il" "ie")) (kernel:enter $a $u $b $v)
           (kernel:enter $b $v $a $u)))
      ((JsonObject ((JsonPair $kind $info))) (Declaration $kind $info)))))

; Each number is defined once.
(= (kernel:enter $table $id $tag $x)
   (let* ((true (kernel:do Natural $id)) (() (collapse (kernel:at $table $id)))
          ((Entry $table $e) (kernel:entry $tag $x)))
     (add-atom &kernel:file (At $table $id $e))))

; The values of a record that has exactly these keys, each as (Key K HOW). A value is the
; number of something in a table, or a list of such numbers, or a natural number, or a text,
; or only X is allowed, or it is taken as it stands.
(= (kernel:take (JsonObject $pairs) $keys)
   (let true (kernel:fit $pairs $keys) (cons Of (kernel:each (Value $pairs) $keys))))
(= (kernel:do (Value $pairs) (Key $key $how))
   (kernel:read $how (kernel:only (kernel:values $pairs $key))))

(= (kernel:values $pairs $key)
   (case $pairs
     ((() ())
      ((cons (JsonPair $key $x) $more) (cons $x (kernel:values $more $key)))
      ((cons $_ $more) (kernel:values $more $key)))))

(= (kernel:read $how $x)
   (case $how
     ((Itself $x)
      (Number (if (kernel:do Natural $x) $x (empty)))
      (Text (if (kernel:do Text $x) $x (empty)))
      ((Only $y) (if (== $x $y) $x (empty)))
      ((List $table) (let (JsonArray $ids) $x (kernel:each (At $table) $ids)))
      ($table (kernel:at $table $x)))))

(= (kernel:entry $tag $x)
   (case $tag
     (("str"
       (let (Of $a $s) (kernel:take $x ((Key "pre" "in") (Key "str" Text)))
         (Entry "in" (kernel:pair $a $s))))
      ("num"
       (let (Of $a $i) (kernel:take $x ((Key "pre" "in") (Key "i" Number)))
         (Entry "in" (kernel:pair $a $i))))
      ("param" (Entry "il" (Param (kernel:at "in" $x))))
      ("succ" (Entry "il" (Succ (kernel:at "il" $x))))
      ("max" (let (cons $l (cons $m ())) (kernel:read (List "il") $x) (Entry "il" (Max $l $m))))
      ("imax" (let (cons $l (cons $m ())) (kernel:read (List "il") $x) (Entry "il" (IMax $l $m))))
      ("mdata" (let (Of $e) (kernel:take $x ((Key "expr" "ie"))) (Entry "ie" $e)))
      ($_ (Entry "ie" (kernel:node (kernel:expression $tag $x)))))))

(= (kernel:expression $tag $x)
   (case $tag
     (("bvar" (Bound (kernel:read Number $x)))
      ("sort" (Sort (kernel:at "il" $x)))
      ("natVal" (Nat (kernel:read Number $x)))
      ("strVal" (let true (kernel:every Scalar $x) (Str $x)))
      ("byteArrayVal"
       (let* ((true (kernel:declares)) (true (kernel:every Scalar $x)))
         (Bytes (library:octets $x))))
      ("const"
       (let (Of $c $ls) (kernel:take $x ((Key "name" "in") (Key "us" (List "il")))) (Const $c $ls)))
      ("app" (let (Of $f $a) (kernel:take $x ((Key "fn" "ie") (Key "arg" "ie"))) (App $f $a)))
      ("lam" (let (Of $a $b) (kernel:take $x ((Key "type" "ie") (Key "body" "ie"))) (Lam $a $b)))
      ("forallE"
       (let (Of $a $b) (kernel:take $x ((Key "type" "ie") (Key "body" "ie"))) (Pi $a $b)))
      ("letE"
       (let (Of $a $v $b) (kernel:take $x ((Key "type" "ie") (Key "value" "ie") (Key "body" "ie")))
         (Let (kernel:node (Typed $a $v)) $b)))
      ("proj"
       (let (Of $s $i $a)
            (kernel:take $x ((Key "typeName" "in") (Key "idx" Number) (Key "struct" "ie")))
         (App (kernel:node (Proj $s $i)) $a))))))

; ---- Lets. A term is read with the value of every let in its place. Each let
; (let x : T := v in b) also leaves (Claim S V T): v : T, where S are the variables around the
; let, whether x is used or not. The claims of the declaration that is read are collected.

; The term E, which has no loose variable, and whose free ones are in the scope S. Variables of
; S above those of E play no part, so E is read once for all places that differ only in them.
(= (kernel:expanded $s $e)
   (let (Marks 0 $_n $_p $_z) (kernel:marks $e)
     (kernel:expand $s () 0 $e)))
(= (kernel:do (Expanded $s) $e) (kernel:expanded $s $e))

; The term E in scope S, with its loose variables replaced by the let-free terms ES (numbered O).
(= (kernel:expand $s $es $o $e)
   (let (Marks $i $n $_p $z) (kernel:marks $e)
     (if $z
         (if (== $i 0)
             (let $around (kernel:up-to $n $s)
               (kernel:expanded-at (kernel:pair 0 (kernel:number $around)) $around () 0 $e))
             (kernel:expanded-at (kernel:pair $o (kernel:number $s)) $s $es $o $e))
         (if (== $i 0) $e (kernel:filled $es $o $e)))))

(= (kernel:expanded-at $k $s $es $o $e)
   (case (collapse (match &kernel:expanded (Expanded $k $e $r) $r))
     (((cons $r ()) $r)
      (() (let* (($r (kernel:without-lets $s $es $o $e))
                 ($_ (add-atom &kernel:expanded (Expanded $k $e $r))))
            $r)))))

; The variables of S below level N.
(= (kernel:up-to $n $s)
   (case $s
     (((cons (Free $m $_x) $outer) (if (< $m $n) $s (kernel:up-to $n $outer))) ($_ ()))))

(= (kernel:without-lets $s $es $o $e)
   (case (kernel:parts (kernel:form $e))
     (((Parts Let 1 $t $b)
       (let* (((Typed $a $v) (kernel:form $t)) ($c (kernel:expand $s $es $o $a))
              ($w (kernel:expand $s $es $o $v))
              ($claims (get-state &kernel:claims)) ($all (cons (Claim $s $w $c) $claims))
              ($_ (change-state! &kernel:claims $all)))
         (kernel:expand $s (cons $w $es) (kernel:pair $w $o) $b)))
      ((Parts $kind 0 $a $b)
       (let* (($c (kernel:expand $s $es $o $a)) ($d (kernel:expand $s $es $o $b)))
         (kernel:node (kernel:whole $kind $c $d))))
      ((Parts $kind 1 $a $b)
       (let* (($n (kernel:above $s)) ($x (kernel:node (Local $n (kernel:expand $s $es $o $a))))
              ($inner (cons (Free $n $x) $s)))
         (kernel:over $kind (cons $x ())
                      (if (== $o 0)
                          (kernel:expand $inner () 0 (kernel:open $b (cons $x ())))
                          (kernel:expand $inner (cons $x $es) (kernel:pair $x $o) $b))))))))

; The same as (kernel:open E ES), for a list with the number O.
(= (kernel:filled $es $o $e)
   (kernel:below (Open $es) (kernel:pair Open (kernel:pair $o 0)) 0 $e))

; Every declaration has its own claims.
(= (kernel:forget-lets)
   (let $_ (remove-atom &kernel:expanded (Expanded $_o $_e $_r))
     (change-state! &kernel:claims ())))

; A line proves the claim V : T, if it rests only on the variables around the let.
(= (kernel:do IsProved (Pair (Claim $around $v $t) $k))
   (let (Proved $s $v $_v $t) (kernel:line $k) (kernel:within $s $around)))

; ---- Declarations. Every record has a name, universe parameters and a type, besides the
; values of other keys.
(= (kernel:record $info $keys)
   (kernel:take $info (cons (Key "name" "in") (cons (Key "levelParams" (List "in"))
                                                    (cons (Key "type" "ie") $keys)))))

; The constant that it declares, with parameters by their places, and the operation that puts
; them into its terms.
(= (kernel:signature $c $names $e)
   (let* (($ps (kernel:params (size-atom $names))) ($op (kernel:renamed $names $ps)))
     (Signature (Constant $c $ps (kernel:stated $op $e)) $op)))
(= (kernel:renamed $names $ps)
   (let* ((true (kernel:distinct $names)) (true (kernel:fit $names $ps)))
     (Levels (kernel:each Parameter $names) $ps)))

; A term of a declaration. It has no loose variable and no other parameter.
(= (kernel:stated $op $e) (kernel:expanded () (kernel:image $op $e)))

; What a declaration asks to be proved, if CONSTANT is (Constant C PS T):
;   (Value KIND CONSTANT E CLAIMS)   E : T, and the claims of its lets
;   (Axiom CONSTANT CLAIMS)          T is a type
;   (Families ..), (Block ..)        about an inductive block, see below
;   (Generated FACTS CLAIMS)         the claims of the lets in a block that generates FACTS
(= (kernel:goal $kind $info)
   (case $kind
     (("def" (kernel:value-goal $kind $info ((Key "safety" (Only "safe")))))
      ("thm" (kernel:value-goal $kind $info ()))
      ("opaque" (kernel:value-goal $kind $info ((Key "isUnsafe" (Only false)))))
      ("axiom"
       (let* (((Of $c $names $t $_safe) (kernel:record $info ((Key "isUnsafe" (Only false)))))
              ((Signature $constant $_op) (kernel:signature $c $names $t)))
         (Axiom $constant (get-state &kernel:claims))))
      ("inductive" (kernel:families $info)))))

(= (kernel:value-goal $kind $info $keys)
   (let* (((cons $_of (cons $c (cons $names (cons $t (cons $v $_allowed)))))
           (kernel:record $info (cons (Key "value" "ie") $keys)))
          ((Signature $constant $op) (kernel:signature $c $names $t)) ($e (kernel:stated $op $v)))
     (Value $kind $constant $e (get-state &kernel:claims))))

; What is known when a goal is proved by (Proof I J KS): the line I is for the type, J is for
; the value, and KS are for the lets.
(= (kernel:facts (Value $kind $constant $e $claims) $i $j $ks)
   (let* (((Constant $c $ps $t) $constant) ((Proved () $e $_e $t) (kernel:line $j))
          ($level (kernel:sort-of $i $t))
          (true (if (== $kind "thm") (kernel:same-level $level Zero) true))
          (true (kernel:every IsProved (kernel:pairs $claims $ks)))
          ($l (kernel:node (Const $c $ps))))
     (if (== $kind "opaque") (cons $constant ())
         (cons $constant (cons (Equation $c 0 $ps $l $e $t) ())))))

(= (kernel:facts (Axiom $constant $claims) $i $_j $ks)
   (let* (((Constant $c $_ps $t) $constant) ($_l (kernel:sort-of $i $t))
          (true (kernel:every IsProved (kernel:pairs $claims $ks))))
     (if (kernel:of-library $constant (("propext") ("Classical" "choice") ("Quot" "sound")))
         (cons $constant ()) (cons $constant (cons (Assumption $c) ())))))

(= (kernel:facts (Generated $facts $claims) $_i $_j $ks)
   (let true (kernel:every IsProved (kernel:pairs $claims $ks)) $facts))

(= (kernel:sort-of $i $t)
   (let* (((Proved () $t $_t $k) (kernel:line $i)) ((Sort $l) (kernel:form $k))) $l))

; An axiom that has the name of one of the library's must be that one, and what it speaks of
; must be the library's. Any other is an assumption of what follows.
(= (kernel:of-library $constant $known)
   (case $known
     ((() false)
      ((cons $parts $more)
       (let (Constant $c $_ps $_t) $constant
         (if (== $c (kernel:name $parts))
             (let* (((Axiom $arity $e $needed) (axiom:statement $parts))
                    ($constant (kernel:from-library $c $arity $e)))
               (if (kernel:every Installed $needed) true (empty)))
             (kernel:of-library $constant $more)))))))

; The quotient is declared as a whole at its first record, which is Accepted. Each of its
; records must say what the library says, without lets, and says it once.
(= (kernel:quotient $info)
   (let* (((Of $c $names $t $kind) (kernel:record $info ((Key "kind" Itself))))
          ($parts (case $kind (("type" ("Quot")) ("ctor" ("Quot" "mk"))
                               ("lift" ("Quot" "lift")) ("ind" ("Quot" "ind")))))
          ($c (kernel:name $parts)) ((Signature $constant $_op) (kernel:signature $c $names $t))
          ($constant (kernel:do (FromLibrary $c) $parts)) (() (get-state &kernel:claims))
          (() (collapse (kernel:at "quot" $kind)))
          ($answer (if (== $kind "type")
                       (let $_facts (kernel:declare (kernel:quotient-facts)) Accepted)
                       (let true (kernel:do Installed Quotient) Stored)))
          ($_once (add-atom &kernel:file (At "quot" $kind $c))))
     $answer))

; It needs the equality. Its one rule says that a function lifted to it has its own value
; at a representative.
(= (kernel:quotient-facts)
   (let* ((true (kernel:do Installed Equality))
          ($parts (("Quot" "lift") ("Quot") ("Quot" "mk") ("Quot" "ind")))
          ($constants (kernel:each QuotientPart $parts))
          ((Rule $vars $l $r $a) (library:rule ("Quot" "lift")))
          ((Given $xs $n $env) (kernel:given $vars () 0 (kernel:u-v)))
          ($left (kernel:over Lam $xs (kernel:written $env $n $l)))
          ($right (kernel:over Lam $xs (kernel:written $env $n $r)))
          ($type (kernel:over Pi $xs (kernel:written $env $n $a))) ($k (kernel:library Quot.mk))
          ((cons (Constant $c $ps $_t) $_more) $constants))
     (cons (Equation $c $k $ps $left $right $type) $constants)))

(= (kernel:do QuotientPart $parts) (kernel:do (FromLibrary (kernel:name $parts)) $parts))

; ---- Messages. The kernel hears the records of the file in their order, and after a
; declaration the steps of its proof and the proof itself. It answers
;   (Record R)    Stored, or what the declaration asks to be proved, or Accepted, if that is
;                 nothing, as for the quotient
;   (Step S)      the number of the line that the step adds
;   (Laws N IS)   the number of a licence for an operation on literals
;   (Types IS)    for an inductive block whose types have the lines IS: what is left to prove
;   (Fields ..)   for the proofs of its constructors and containers: what it generates
;   (Proof ..)    Accepted
;   End           (Assuming CS), if nothing is left to be proved: CS are the axioms that are none
;                 of the library's
; and nothing to anything else. No declaration is heard before the last one is accepted.
(= (kernel:hear $message) (let true (kernel:do Ground $message) (kernel:answer $message)))

; A message has no variables. Check each number with an integer-only
; operation. Subtracting a nonfinite input from itself could raise.
(= (kernel:do Ground $x)
   (case (get-metatype $x)
     ((Variable false)
      (Expression (kernel:every Ground $x))
      (Grounded
       (if (== (get-type $x) Number) (case (integer:xor $x $x) ((0 true) ($_ false))) true))
      ($_ true))))

(= (kernel:answer (Record $record))
   (case (kernel:heard $record)
     (((Declaration $kind $info)
       (let* ((Nothing (get-state &kernel:asked)) ($_ (kernel:forget-lets)))
         (if (== $kind "quot") (kernel:quotient $info) (kernel:ask (kernel:goal $kind $info)))))
      ($_ Stored))))

(= (kernel:ask $goal) (let $_ (change-state! &kernel:asked $goal) $goal))

(= (kernel:answer (Step $step))
   (let* (((Proved $s $a $b $t) (kernel:derive $step)) ($i (kernel:next-line))
          ($_line (add-atom &kernel:lines (Line $i $s $a $b $t))))
     $i))

(= (kernel:next-line)
   (let* (($i (get-state &kernel:line)) ($after (+ $i 1))
          ($_ (change-state! &kernel:line $after)))
     $i))

(= (kernel:answer (Types $is)) (kernel:ask (kernel:block (get-state &kernel:asked) $is)))
(= (kernel:answer (Fields $ctors $containers))
   (kernel:ask (kernel:generated (get-state &kernel:asked) $ctors $containers)))
(= (kernel:answer End)
   (let Nothing (get-state &kernel:asked)
     (Assuming (collapse (match &kernel:assumptions (Assumption $c) $c)))))
(= (kernel:answer (Proof $i $j $ks))
   (let* (($facts (kernel:facts (get-state &kernel:asked) $i $j $ks))
          (false (kernel:some Reserved (kernel:declared $facts)))
          ($_facts (kernel:declare $facts)) ($_ (kernel:ask Nothing)))
     Accepted))

; The names of the quotient are kept for it.
(= (kernel:do Reserved $c)
   (kernel:some (Named $c) (("Quot") ("Quot" "mk") ("Quot" "lift") ("Quot" "ind"))))
(= (kernel:do (Named $c) $parts) (== $c (kernel:name $parts)))

; ---- Inductive blocks. The file gives the types, the constructors and the recursors of a
; block. While the block is checked, each type former at the parameters is a free variable,
; and so is every container of a nested occurrence. So only an occurrence at these levels
; and parameters can be typed, nothing is known of a container but its type, and no line
; needs a declaration that is not yet made. What the variables stand for is put in at the
; end.

; Compare the resolved names before replacing them by positions. Every member
; of the mutual declaration has the same parameters. A recursor can add just
; the first unused u, u_1, ... at the front. Its required arity is checked
; against the elimination rule when its type is generated.
(= (kernel:level-names (JsonObject $pairs))
   (kernel:read (List "in") (kernel:only (kernel:values $pairs "levelParams"))))

(= (kernel:eliminator-name $names $i)
   (let $name (kernel:pair 0 (if (== $i 0) "u" (str:concat "u_" (kernel:decimal $i))))
     (if (kernel:some (Is $name) $names) (kernel:eliminator-name $names (+ $i 1)) $name)))

(= (kernel:do (FamilyNames $names) $info) (== (kernel:level-names $info) $names))
(= (kernel:do (RecursorNames $names) $info)
   (let $levels (kernel:level-names $info)
     (if (== $levels $names) true
         (== $levels (cons (kernel:eliminator-name $names 0) $names)))))

(= (kernel:family-records $info)
   (let* (($records (kernel:take $info ((Key "types" Itself) (Key "ctors" Itself) (Key "recs" Itself))))
          ((Of (JsonArray (cons $type $more)) (JsonArray $ctors) (JsonArray $recs)) $records)
          ($names (kernel:level-names $type))
          (true (kernel:every (FamilyNames $names) (kernel:append $more $ctors)))
          (true (kernel:every (RecursorNames $names) $recs)))
     $records))

; A header fixes the release. All recognized compiler labels on a historical
; export must agree. The newer format already identifies the declaration rules.
(= (kernel:select-format $format $meta)
   (case $format
     (("3.2.0" (kernel:select Declared))
      ("3.1.0"
       (let* (($builds (kernel:values $meta "lean"))
              ($labels (kernel:flat (kernel:each Compilers $builds))))
         (case (kernel:each Release $labels)
           ((() (kernel:select Historical))
            ((cons $edition $more)
             (let true (kernel:every (Is $edition) $more) (kernel:select $edition))))))))))

(= (kernel:do Compilers $metadata)
   (case $metadata (((JsonObject $pairs) (kernel:values $pairs "version")) ($_ ()))))

; Old exporters also wrote arbitrary text here. Only exact releases
; in the two discriminating series can choose a newer interpretation.
(= (kernel:do Release $text)
   (if (kernel:do Text $text)
       (let $n (str:byte-length $text)
         (if (< $n 5) Historical
             (case (str:byte-slice $text 0 5)
               (("4.37." (kernel:build-tag $text $n ("4.37.0" "4.37.0-rc1" "4.37.1") Intermediate))
                ("4.38." (kernel:build-tag $text $n ("4.38.0" "4.38.0-rc1") Declared))
                ($_ Historical)))))
       Historical))

(= (kernel:build-tag $text $n $tags $edition)
   (let true (kernel:some (Build $text $n) $tags) $edition))

; A release may be followed by the commit written by Lean.
(= (kernel:do (Build $text $n) $tag)
   (if (== $text $tag) true
       (let $k (+ 9 (str:byte-length $tag))
         (if (== $n (+ $k 40))
             (if (== (str:byte-slice $text 0 $k) (str:concat $tag ", commit "))
                 (kernel:hash-digits $text $k $n) false)
             false))))

(= (kernel:hash-digits $text $i $end)
   (if (== $i $end) true
       (let* (($j (+ $i 1)) ($x (str:byte-slice $text $i $j)))
         (if (kernel:some (Is $x) ("0" "1" "2" "3" "4" "5" "6" "7" "8" "9"
                                  "a" "b" "c" "d" "e" "f" "A" "B" "C" "D" "E" "F"))
             (kernel:hash-digits $text $j $end) false))))

; The edition is selected by the file. A historical-format file may
; declare the newer features in its first block. The grammar of every
; subsequent block must agree, including blocks with several families.
(= (kernel:select $edition)
   (case $edition
     ((Historical true)
      (Intermediate (add-atom &kernel:file (At "edition" 0 Intermediate)))
      (Declared (add-atom &kernel:file (At "features" 0 Declared))))))

(= (kernel:declares)
   (case (collapse (kernel:at "features" 0))
     ((() false) ((cons Declared ()) true))))

(= (kernel:revision)
   (if (kernel:declares) Declared
       (case (collapse (kernel:at "edition" 0))
         ((() Historical) ((cons Intermediate ()) Intermediate)))))

(= (kernel:reader (cons (JsonObject $fields) $_more))
   (if (kernel:declares) ReadFeatures
       (if (== (kernel:values $fields "hasLargeElim") ()) ReadType
           (let* ((() (collapse (match &kernel:constants (Constant $_c $_params $_type) Seen)))
                  (true (kernel:select Declared)))
             ReadFeatures))))

(= (kernel:do Boolean $v) (if (== $v true) true (== $v false)))
(= (kernel:do ReadFeatures $info)
   (let* (((Of $c $names $e $cs $ks $np $ni $nested $rec $imp $k $proj $eta $large $_safe)
           (kernel:record $info ((Key "all" (List "in")) (Key "ctors" (List "in"))
             (Key "numParams" Number) (Key "numIndices" Number) (Key "numNested" Number)
             (Key "isRec" Itself) (Key "isImpredicative" Itself) (Key "isK" Itself)
             (Key "hasProjections" Itself) (Key "hasEta" Itself)
             (Key "hasLargeElim" Itself) (Key "isUnsafe" (Only false)))))
          (true (kernel:every Boolean
                  (cons $rec (cons $imp (cons $k (cons $proj (cons $eta (cons $large ()))))))))
          ((Signature $constant $_op) (kernel:signature $c $names $e)))
     (Type $c $constant $ks (Says $cs $np $ni $nested $rec (Features $imp $k $proj $eta $large)))))

; A permission attached to the inductive declaration governs observations
; in every context where a term of that type is later used.
(= (kernel:projection $info $rec $indices)
   (case $info
     (((Features $_imp $_k true $eta $_large) $eta)
      ((Features $_imp $_k false $_eta $_large) (empty))
      ($_ (if $rec false (== $indices 0))))))

; The exported claims of a historical block are checked against the
; generated flags. A newer block supplies permissions, checked below.
(= (kernel:attribute $info $reflects)
   (case $info
     (((Features $_imp $_k $_proj $_eta $_large) $info)
      ($_ (let $reflects $info $info)))))

(= (kernel:do Attributes (Type $_c $_constant $_ks (Says $_cs $_np $_ni $_nested $_rec $info))) $info)

; The field universe is unrestricted only for an impredicative block.
(= (kernel:ceiling $level $features)
   (case $features
     (((Features true $_k $_p $_e $_l) (let true (kernel:same-level $level Zero) AnySort))
      ((Features false $_k $_p $_e $_l) $level)
      ($_ (if (kernel:same-level $level Zero) AnySort $level)))))

; Shared flags agree across the whole block. Check a projection
; permission on a container at its specialized type.
(= (kernel:can-project $imp $proj $ctors $indices)
   (if $proj (if $imp false (if (== $indices 0) (== (size-atom $ctors) 1) false)) true))
(= (kernel:do (MemberFeatures $imp $k $large $rec)
              (Type $_c $_constant $ks (Says $_cs $_np $ni $_nested $_flag
                                              (Features $imp $k $proj $eta $large))))
   (if (kernel:can-project $imp $proj $ks $ni)
       (if $eta (if $rec false $proj) true) false))
(= (kernel:do (ContainerFeatures $imp $k) (Family $_h $e $ni $_l))
   (let* (((Spine $head $_args) (kernel:spine $e)) ((Const $c $_levels) (kernel:form $head))
          ((Inductive $_c (Says $_cs $_np $_ni $_nested $_rec (Features $_imp $k $proj $_eta $_large)) $ks)
           (kernel:inductive $c)))
     (kernel:can-project $imp $proj $ks $ni)))

; Large elimination can observe a proof only if its family is empty,
; has K, or admits eta. K requires a proposition with one nullary constructor.
(= (kernel:permissions $level $families $types $others $built $rec $features)
   (case $features
     (((Features $imp $k $_proj $eta $large)
       (let* ((true (kernel:every (MemberFeatures $imp $k $large $rec) $types))
              (true (kernel:every (ContainerFeatures $imp $k) $others))
              (true (if $k (kernel:is-single $level $families $built) true))
              (true (if $large
                        (if $imp false
                            (if (kernel:no-higher (Succ Zero) $level) true
                                (if (== (size-atom $families) 1)
                                    (case (size-atom $built)
                                      ((0 true) (1 (kernel:either $k $eta)) ($_ false)))
                                    false)))
                        true)))
         (Permissions $large $k $large)))
      ($_ (Permissions (kernel:eliminates $level $families $built)
                       (kernel:is-single $level $families $built) true)))))

; The records, each with its name and (Says ..), what it says about the block. A line shall
; prove for each type that it equals a product over the parameters, the same for all types,
; and the indices, that ends in a sort.
(= (kernel:families $info)
   (let* (((Of (JsonArray $types) (JsonArray $ctors) (JsonArray $recs))
           (kernel:family-records $info))
          ($records (kernel:each ReadConstructor $ctors)) ($_ (kernel:forget-lets))
          ($read (kernel:each (kernel:reader $types) $types)))
     (Families $read $records (kernel:each ReadRecursor $recs) (get-state &kernel:claims))))

(= (kernel:do ReadType $info)
   (let* (((Of $c $names $e $cs $ks $np $ni $nested $rec $reflexive $_safe)
           (kernel:record $info ((Key "all" (List "in")) (Key "ctors" (List "in"))
             (Key "numParams" Number) (Key "numIndices" Number) (Key "numNested" Number)
             (Key "isRec" Itself) (Key "isReflexive" Itself) (Key "isUnsafe" (Only false)))))
          ((Signature $constant $_op) (kernel:signature $c $names $e)))
     (Type $c $constant $ks (Says $cs $np $ni $nested $rec $reflexive))))

; The type of a constructor is kept as it is written, too. Its lets are read inside the block.
(= (kernel:do ReadConstructor $info)
   (let* (((Of $k $names $e $c $i $np $nf $_safe)
           (kernel:record $info ((Key "induct" "in") (Key "cidx" Number) (Key "numParams" Number)
             (Key "numFields" Number) (Key "isUnsafe" (Only false)))))
          ((Signature $constant $op) (kernel:signature $k $names $e)))
     (Ctor $k $constant (kernel:image $op $e) $nf (Says $c $i $np))))

(= (kernel:do ReadRecursor $info)
   (let (Of $r $names $e $cs $np $nt $nm $ni $k (JsonArray $rules) $_safe)
        (kernel:record $info ((Key "all" (List "in")) (Key "numParams" Number)
          (Key "numMotives" Number) (Key "numMinors" Number) (Key "numIndices" Number)
          (Key "k" Itself) (Key "rules" Itself) (Key "isUnsafe" (Only false))))
     (Recursor $r (Text $names $e) $rules (Says $cs $np $nt $nm $ni $k))))

(= (kernel:record-of $records $c)
   (let (cons $record $more) $records
     (if (== (index-atom $record 1) $c) $record (kernel:record-of $more $c))))

; The block when its types have the lines IS. XS are the variables of the parameters. OWN
; are its types and OTHERS the containers, each (Family H E NI L): the variable H stands for
; E, which has NI indices and lives in Sort L. The constructors are (Constructor F G NF T
; CLAIMS): G is a constructor of family number F at the parameters, with NF fields, and T
; its type there. INNER is the scope of the parameters and the own types. The levels from
; FREE on are not used.
(= (kernel:block (Families $types $records $recs $claims) $is)
   (let* (($_lets (kernel:forget-lets))
          ((cons (Type $_c $first $_ks (Says $_cs $np $_ni $_nested $_r $_x)) $_types) $types)
          ((Constant $_first $ps $_t) $first) ((cons $i $_is) $is)
          ((Proved $_s $_a $r $_k) (kernel:line $i))
          ((Opened $xs $_end) (kernel:opened $np 0 () $r))
          ($own (kernel:each (OwnFamily $ps $xs) (kernel:numbered $np (kernel:pairs $types $is))))
          ($hs (kernel:each VariableOf $own)) ($put (Put -1 (kernel:each TermOf $own) $hs))
          ($inner (kernel:join (kernel:scope $hs) (kernel:scope $xs)))
          ($listed (kernel:flat (kernel:each ConstructorsOf (kernel:numbered 0 $types))))
          (true (kernel:fit $listed $records))
          ($given (kernel:each (OwnConstructor $ps $xs $put $records) $listed))
          ($found (kernel:containers $np (kernel:each TypeOf $given) ()))
          ($nown (size-atom $own)) ($n (+ $np $nown))
          ($others (kernel:each (ContainerFamily $inner) (kernel:numbered $n $found)))
          ($in (Put $np $found (kernel:each VariableOf $others)))
          ($more (kernel:flat (kernel:each ContainerConstructors (kernel:numbered $nown $found))))
          ($ctors (kernel:each (Rewritten $in $inner) (kernel:append $given $more)))
          ($nt (+ $nown (size-atom $others))) ($free (+ $np (+ $nt (+ $nt (size-atom $ctors)))))
          ((cons (Family $_h $_e $_m $level) $_own) $own)
          (true (kernel:every (InSort $level) (kernel:append $own $others))))
     (Block $types $records $recs $xs $inner $level $own $others $ctors $free
            (kernel:append $claims (get-state &kernel:claims)))))

(= (kernel:do VariableOf (Family $h $_e $_ni $_l)) $h)
(= (kernel:do TermOf (Family $_h $e $_ni $_l)) $e)
(= (kernel:do TypeOf (Constructor $_f $_g $_nf $t $_claims)) $t)
(= (kernel:do (InSort $level) (Family $_h $_e $_ni $l)) (kernel:same-level $l $level))
(= (kernel:do (Member $ls $es) $c) (kernel:apply (kernel:node (Const $c $ls)) $es))
(= (kernel:do (Rewritten $op $inner) (Constructor $f $g $nf $t $claims))
   (let $h (kernel:image $op (kernel:expanded $inner $g))
     (Constructor $f $h $nf (kernel:image $op $t) $claims)))

(= (kernel:family $n $x $e)
   (let (End $ni (Sort $l)) (kernel:end $x 0) (Family (kernel:node (Local $n $x)) $e $ni $l)))

(= (kernel:do (OwnFamily $ps $xs) (Pair $n (Pair (Type $c $constant $_ks $_says) $i)))
   (let* (((Constant $_c $ps $t) $constant) ((Proved () $t $r $k) (kernel:line $i))
          ((Sort $_l) (kernel:form $k)) ((Instance $x ()) (kernel:instance Pi $xs $r)))
     (kernel:family $n $x (kernel:do (Member $ps $xs) $c))))

; The constructors that the types list, in this order. Each has a record, which says its
; type, its place there and the number of parameters.
(= (kernel:do ConstructorsOf (Pair $f (Type $c $_constant $ks $_says)))
   (kernel:each (ListedBy $f $c) (kernel:numbered 0 $ks)))
(= (kernel:do (ListedBy $f $c) (Pair $i $k)) (Listed $f $k $c $i))

(= (kernel:do (OwnConstructor $ps $xs $put $records) (Listed $f $k $c $i))
   (let* (($np (size-atom $xs))
          ((Ctor $_k $constant $e $nf (Says $c $i $np)) (kernel:record-of $records $k))
          ((Constant $_k1 $ps $_t) $constant) ((Instance $r $claims) (kernel:instance Pi $xs $e)))
     (Constructor $f (kernel:do (Member $ps $xs) $k) $nf (kernel:image $put $r) $claims)))

; A product (HEAD is Pi) or a function (Lam) at the variables XS, whose types are its domains.
; A parameter domain written differently needs a proof of equality in the scope
; of the earlier parameters. Its own variable has not yet been introduced.
(= (kernel:instance $head $xs $t)
   (case $xs
     ((() (Instance $t ()))
      ((cons $x $outer)
       (let* (((Instance $p $claims) (kernel:instance $head $outer $t))
              ((Parts $head $_under $e $b) (kernel:parts (kernel:form $p)))
              ((Local $_n $c) (kernel:form $x)) ($outside (kernel:scope $outer))
              ($a (kernel:expanded $outside $e)))
         (Instance (kernel:open $b (cons $x ()))
                   (if (== $a $c) $claims (cons (Same $a $c $outside) $claims))))))))

; ---- Containers. A container is an inductive type of an earlier block at parameters that
; mention this block. It becomes one more family, with all types of its block, in the order
; in which they are met in the constructors as they are written, outermost first. Their own
; constructors are searched after those of this block. QUEUE are the types still to be
; searched, and a term with a variable from level N on mentions the block.
(= (kernel:containers $n $queue $found)
   (case $queue
     ((() $found)
      ((cons $t $more)
       (case (kernel:first-new $found (kernel:nested $n $t))
         ((None (kernel:containers $n $more $found))
          ($e (let* (((Container $_c $ls $es $_np $cs $_ks) (kernel:container $e))
                     ($group (kernel:each (Member $ls $es) $cs))
                     ($ctors (kernel:each ContainerConstructors (kernel:numbered 0 $group)))
                     ($all (kernel:append $queue (kernel:each TypeOf (kernel:flat $ctors)))))
                (kernel:containers $n $all (kernel:append $found $group))))))))))

(= (kernel:first-new $found $es)
   (case $es
     ((() None)
      ((cons $e $more)
       (if (kernel:some (Is $e) $found) (kernel:first-new $found $more) $e)))))

; The containers in a term. If a variable of a binder occurs in one, no line types it.
(= (kernel:nested $n $e)
   (let (Marks $_k $m $_p $_z) (kernel:marks $e)
     (if (<= $m $n) ()
         (if (kernel:is-container $e) (cons $e ())
             (case (kernel:parts (kernel:form $e))
               (((Parts $_kind $_under $a $b)
                 (kernel:append (kernel:nested $n $a) (kernel:nested $n $b)))
                (Leaf ())))))))

(= (kernel:is-container $e)
   (case (collapse (kernel:container $e))
     (((cons (Container $_c $_ls $es $np $_cs $_ks) ()) (== $np (size-atom $es))) (() false))))

(= (kernel:container $e)
   (let* (((Spine $h $es) (kernel:spine $e)) ((Const $c $ls) (kernel:form $h))
          ((Inductive $_c (Says $cs $np $_ni $_nested $_rec $_refl) $ks) (kernel:inductive $c)))
     (Container $c $ls $es $np $cs $ks)))

(= (kernel:do (ContainerFamily $inner) (Pair $n $e))
   (let (Container $c $ls $es $_np $_cs $_ks) (kernel:container (kernel:expanded $inner $e))
     (kernel:family $n (kernel:special $ls $es $c) $e)))

(= (kernel:do ContainerConstructors (Pair $f $e))
   (let (Container $_c $ls $es $_np $_cs $ks) (kernel:container $e)
     (kernel:each (ContainerConstructor $f $ls $es) $ks)))

(= (kernel:do (ContainerConstructor $f $ls $es) $k)
   (let* (($t (kernel:special $ls $es $k)) ((End $nf $_form) (kernel:end $t 0)))
     (Constructor $f (kernel:do (Member $ls $es) $k) $nf $t ())))

; The type of the constant C at levels and parameters.
(= (kernel:special $ls $es $c)
   (let (Constant $_c $ps $t) (kernel:constant $c)
     (kernel:open (kernel:inside (size-atom $es) (kernel:image (Levels $ps $ls) $t)) $es)))

; ---- The proof of a block, (Fields CTORS CONTAINERS). For each container it has (Typed KS
; I): the lines KS of its parameters, which rest on the parameters of the block and its own
; types (INNER), and the line I of its type, which rests on the parameters alone (OUTER).
(= (kernel:do (IsTyped $outer $inner) (Pair (Family $h $e $_ni $_l) (Typed $ks $i)))
   (let* (((Container $c $ls $es $_np $_cs $_ks) (kernel:container (kernel:expanded $inner $e)))
          ((Local $_n $x) (kernel:form $h)) ((Constant $_c $ps $t) (kernel:constant $c))
          ((Arguments $s $es $_k) (kernel:arguments () (kernel:image (Levels $ps $ls) $t) $ks ()))
          (true (kernel:within $s $inner)) ((Proved $v $x $_x $k) (kernel:line $i))
          ((Sort $_m) (kernel:form $k)))
     (kernel:within $v $outer)))

; For each constructor the proof has (Fields IS FIELDS KS): the lines of the claims about
; its parameters, its fields, and the lines of the indices of its result. READING has what
; the variables of the block stand for (MEANING), its sort and its families. A constructor
; is read as (Built F G XS RECS DATA USED ES), with the fields XS and the result indices ES.
(= (kernel:do (Builds $reading $n $ctx) (Pair $ctor (Fields $is $fields $ks)))
   (let* (((Constructor $f $g $nf $t $claims) $ctor) ($nf (size-atom $fields))
          (true (kernel:every (IsSame $ctx) (kernel:pairs $claims $is)))
          ((Read $xs $recs $data $used $inner $target)
           (kernel:fields $reading $n $t $fields () () () () $ctx)))
     (Built $f $g $xs $recs $data $used
            (kernel:indices $reading $inner $f $ks (kernel:result $inner $target)))))

; The result of a constructor is written as a family at indices, so it is no let.
(= (kernel:result $ctx $t)
   (case (kernel:form $t) (((Let $_t $_b) (empty)) ($_ (kernel:expanded $ctx $t)))))

(= (kernel:do (IsSame $ctx) (Pair (Same $a $c $outside) $i))
   (let* (((Proved $s $a $c $k) (kernel:line $i)) ((Sort $_l) (kernel:form $k))
          (true (kernel:within $s $outside)))
     (kernel:within $s $ctx)))

; The fields of a constructor. T is what is left of its type, N the next level. For a field
; (Field I J USE) the line I says that its type A equals the domain D in T, in a sort that
; the block allows, the line J that A equals C, and USE how C is read. Read are the variables
; XS of the fields, the recursive ones RECS, the fields DATA that are no proofs, and the
; domains USED, as they are written, that mention the block or are read as recursive.
(= (kernel:fields $reading $n $t $proofs $xs $recs $data $used $ctx)
   (case $proofs
     ((() (Read $xs $recs $data $used $ctx $t))
      ((cons (Field $i $j $use) $more)
       (let* (((Reading $meaning $level $_families) $reading)
              ((Pi $written $b) (kernel:form $t)) ($d (kernel:expanded $ctx $written))
              ((Proved $s $a $d $k) (kernel:line $i)) ((Proved $u $a $c $k) (kernel:line $j))
              ((Sort $l) (kernel:form $k)) (true (kernel:within (kernel:join $s $u) $ctx))
              (true (if (== $level AnySort) true (kernel:no-higher $l $level)))
              ($x (kernel:node (Local $n $a)))
              ($new (kernel:recursion $reading $ctx (+ $n 1) $x $c $use))
              ($values (if (kernel:same-level $l Zero) $data (cons $x $data)))
              ($none (if (== $new ()) (kernel:without $meaning $written) false))
              ($uses (if $none $used (cons $written $used))))
         (kernel:fields $reading (+ $n 1) (kernel:open $b (cons $x ())) $more (cons $x $xs)
                        (kernel:append $new $recs) $values $uses (cons (Free $n $x) $ctx)))))))

; USE is None for a field X whose type C does not mention the block. It is (At F COUNT KS)
; if C is a product over COUNT binders YS that do not mention the block, and ends in family
; F at indices ES with the lines KS. Then the field is (Recursive X YS F ES).
(= (kernel:recursion $reading $ctx $n $x $c $use)
   (let (Reading $meaning $_level $_families) $reading
     (case $use
       ((None (if (kernel:without $meaning $c) () (empty)))
        ((At $f $count $ks)
         (let* ((true (kernel:do Natural $count))
                ((Opened $ys $target) (kernel:opened $count $n () $c))
                (true (kernel:without $meaning (kernel:over Pi $ys (kernel:node (Sort Zero)))))
                ($inner (kernel:join (kernel:scope $ys) $ctx))
                ($es (kernel:indices $reading $inner $f $ks $target)))
           ((Recursive $x $ys $f $es))))))))

; A term does not mention the block if it stays as it is when the meaning is put in.
(= (kernel:without $meaning $e) (== (kernel:image $meaning $e) $e))
(= (kernel:do (Without $meaning) $e) (kernel:without $meaning $e))

; TARGET is family F at indices that the lines KS prove, and that do not mention the block.
(= (kernel:indices $reading $ctx $f $ks $target)
   (let* (((Reading $meaning $_level $families) $reading)
          ((Family $h $_e $_ni $_l) (index-atom $families $f)) ((Local $_n $x) (kernel:form $h))
          ((Arguments $s $es $k) (kernel:arguments () $x $ks ())) ((Sort $_m) (kernel:form $k))
          (true (kernel:within $s $ctx)) ($target (kernel:apply $h $es))
          (true (kernel:every (Without $meaning) $es)))
     $es))

; ---- What a block generates. The recursor of a family takes the parameters, a motive for
; each family, a minor premise for each constructor, the indices and the major premise.
(= (kernel:do (Motive $sort $free) (Pair $n (Family $h $_e $ni $_l)))
   (let (Opened $is $major) (kernel:applied $h $ni $free)
     (kernel:node (Local $n (kernel:over Pi $is (kernel:node (Pi $major $sort)))))))

; A family at new variables for its indices.
(= (kernel:applied $h $ni $free)
   (let* (((Local $_n $x) (kernel:form $h)) ((Opened $is $_k) (kernel:opened $ni $free () $x)))
     (Opened $is (kernel:apply $h $is))))

; The motive of family F at the indices ES and the element E.
(= (kernel:claim $ms $f $es $e) (kernel:node (App (kernel:apply (index-atom $ms $f) $es) $e)))

; A minor premise takes the fields and an inductive hypothesis for each recursive one.
(= (kernel:do (Minor $ms) (Pair $n (Built $f $g $xs $recs $_data $_used $es)))
   (let $result (kernel:claim $ms $f $es (kernel:apply $g $xs))
     (kernel:node (Local $n (kernel:over Pi $xs (kernel:hypotheses $ms $recs $result))))))

(= (kernel:hypotheses $ms $recs $b)
   (case $recs
     ((() $b)
      ((cons (Recursive $x $ys $f $es) $more)
       (let $a (kernel:over Pi $ys (kernel:claim $ms $f $es (kernel:apply $x $ys)))
         (kernel:hypotheses $ms $more (kernel:node (Pi $a $b))))))))

; The recursive call for a field. RS are the recursors, and ARGS what they have in common.
(= (kernel:do (Call $rs $args) (Recursive $x $ys $f $es))
   (let $r (kernel:apply (kernel:apply (index-atom $rs $f) $args) $es)
     (kernel:over Lam $ys (kernel:node (App $r (kernel:apply $x $ys))))))

; The recursors eliminate into every sort if the block is never a proposition, or if it is
; one family with at most one constructor, each field of which is a proof or an index of
; the result.
(= (kernel:eliminates $level $families $built)
   (if (kernel:no-higher (Succ Zero) $level) true
       (if (== (size-atom $families) 1)
           (if (< (size-atom $built) 2) (kernel:every ShowsItsData $built) false) false)))
(= (kernel:do ShowsItsData (Built $_f $_g $_xs $_recs $data $_used $es))
   (kernel:every (Among $es) $data))

; A proposition whose only constructor has no fields.
(= (kernel:is-single $level $families $built)
   (case (Pair (size-atom $families) $built)
     (((Pair 1 (cons (Built $_f $_g () $_recs $_data $_used $_es) ()))
       (kernel:same-level $level Zero))
      ($_ false))))

; A block is recursive if the domain of a field mentions it, and reflexive if such a domain
; is written as a product.
(= (kernel:do Recurs (Built $_f $_g $_xs $_recs $_data $used $_es))
   (if (== $used ()) false true))
(= (kernel:do Reflects (Built $_f $_g $_xs $_recs $_data $used $_es))
   (kernel:some IsProduct $used))
(= (kernel:do IsProduct $t) (case (kernel:form $t) (((Pi $_a $_b) true) ($_ false))))

; A block is right if every record of the file says what the block generates. The lets in the
; records leave claims.
(= (kernel:generated
     (Block $types $records $recs $xs $inner $level $own $others $ctors $free $claims)
     $proofs $typings)
   (let* (($_lets (kernel:forget-lets))
          ($families (kernel:append $own $others)) ($nt (size-atom $families))
          ($hs (kernel:each VariableOf $families)) ($es (kernel:each TermOf $families))
          ($whole (Image (Put -1 $hs $es))) ($inside (Put -1 (kernel:each $whole $es) $hs))
          ($meaning (Put -1 $hs (kernel:each $whole (kernel:each (Expanded $inner) $es))))
          ($outer (kernel:scope $xs)) ($ctx (kernel:join (kernel:scope $hs) $inner))
          (true (kernel:every (IsTyped $outer $inner) (kernel:pairs $others $typings)))
          ((cons $first $_rest) $types) ($policy (kernel:do Attributes $first))
          ($reading (Reading $meaning (kernel:ceiling $level $policy) $families))
          ($built (kernel:each (Builds $reading $free $ctx) (kernel:pairs $ctors $proofs)))
          ($cs (kernel:each NameOf $types)) ($np (size-atom $xs)) ($n (+ $np $nt))
          ((cons (Constant $_c $ps $_t) $_more) (kernel:each ConstantOf $types))
          ($rec (kernel:some Recurs $built)) ($reflexive (kernel:some Reflects $built))
          ((Permissions $large $k $computes)
           (kernel:permissions $level $families $types $others $built $rec $policy))
          ($l (if $large (Param -1) Zero))
          ($rps (if (== $l Zero) $ps (cons $l $ps))) ($sort (kernel:node (Sort $l)))
          ($ms (kernel:each (Motive $sort $free) (kernel:numbered $n $families)))
          ($minors (kernel:each (Minor $ms) (kernel:numbered (+ $n $nt) $built)))
          ($args (kernel:onto $minors (kernel:onto $ms ())))
          ($rs (kernel:each (RecursorOf $cs $rps) (kernel:count 0 $nt)))
          ($front (Front $cs $rps $xs $ctx $meaning $inside $ms $minors $args $rs $k $free))
          (true (kernel:fit $recs $families)) ($numbered (kernel:numbered 0 $families))
          ($equations (if $computes $built ()))
          ($recursors (kernel:flat (kernel:each (RecursorFacts $front $equations $recs) $numbered)))
          ($type-fact (TypeFact $cs $np (size-atom $others) $rec $reflexive))
          ($inductives (kernel:each $type-fact (kernel:pairs $types $own)))
          ($constants (kernel:each ConstantOf (kernel:append $types $records))))
     (Generated (kernel:append $constants (kernel:append $inductives $recursors))
                (kernel:append $claims (get-state &kernel:claims)))))

(= (kernel:do NameOf $record) (index-atom $record 1))
(= (kernel:do ConstantOf $record) (index-atom $record 2))

(= (kernel:do (TypeFact $cs $np $nested $rec $reflexive) (Pair $type (Family $_h $_e $ni $_l)))
   (let* (((Type $c $_constant $ks (Says $cs $np $ni $nested $rec $info)) $type)
          ($policy (kernel:attribute $info $reflexive)))
     (Inductive $c (Says $cs $np $ni $nested $rec $policy) $ks)))

; The recursor of the type T is T.rec. Those of the containers are T.rec_1, T.rec_2 and so
; on, for the first type T.
(= (kernel:do (RecursorOf $cs $rps) $f)
   (let $i (- $f (size-atom $cs))
     (kernel:node (Const (if (< $i 0) (kernel:pair (index-atom $cs $f) "rec")
                             (kernel:pair (index-atom $cs 0)
                                          (str:concat "rec_" (kernel:decimal (+ $i 1)))))
                         $rps))))

(= (kernel:decimal $n)
   (let* (((Division $q $r) (kernel:divided $n 10 1))
          ($d (index-atom ("0" "1" "2" "3" "4" "5" "6" "7" "8" "9") $r)))
     (if (== $q 0) $d (str:concat (kernel:decimal $q) $d))))

; A nested recursor has the parameters of this block. Reducing
; it also requires permission from the earlier container. Check
; every generated equation even when none may be used.
(= (kernel:computes $cs $f $container)
   (if (< $f (size-atom $cs)) true
       (if (kernel:declares)
           (let* (((Spine $head $_args) (kernel:spine $container))
                  ((Const $c $_levels) (kernel:form $head))
                  ((Inductive $_c (Says $_cs $_np $_ni $_nested $_rec
                    (Features $_imp $_k $_proj $_eta $large)) $_ks) (kernel:inductive $c)))
             $large)
           true)))

(= (kernel:do (RecursorFacts $front $built $recs) (Pair $f (Family $h $container $ni $_l)))
   (let* (((Front $cs $rps $xs $_ctx $_meaning $_inside $ms $minors $args $rs $k $free) $front)
          ((Const $r $_levels) (kernel:form (index-atom $rs $f)))
          ((Opened $is $major) (kernel:applied $h $ni $free))
          ($claim (kernel:claim $ms $f $is (kernel:node (Bound 0))))
          ($t (kernel:over Pi $args (kernel:over Pi $is (kernel:node (Pi $major $claim)))))
          ($np (size-atom $xs)) ($nt (size-atom $ms)) ($nm (size-atom $minors))
          ((Recursor $_r $text $rules (Says $cs $np $nt $nm $ni $k)) (kernel:record-of $recs $r))
          ((Text $names $e) $text) ($op (kernel:renamed $names $rps))
          ($t (kernel:inner Pi $front $op $e))
          ($mine (kernel:of-family $f (kernel:numbered 0 $built)))
          ($clauses (kernel:each (RuleFact $front $f $r $op) (kernel:pairs $mine $rules))))
     (cons (Constant $r $rps (kernel:closed Pi $front $t))
           (if (kernel:computes $cs $f $container) $clauses ()))))

; The constructors of family F with their numbers in the block.
(= (kernel:of-family $f $numbered)
   (case $numbered
     ((() ())
      ((cons (Pair $m (Built $d $g $xs $recs $_data $_used $es)) $more)
       (let $rest (kernel:of-family $f $more)
         (if (== $d $f) (cons (Of $m $g $xs $recs $es) $rest) $rest))))))

; The term B of the block over the parameters, with the meaning of the families.
(= (kernel:closed $head $front $b)
   (let (Front $_cs $_rps $xs $_ctx $meaning $_inside $_ms $_minors $_args $_rs $_k $_free) $front
     (kernel:over $head $xs (kernel:image $meaning $b))))

; The term E of a record inside the block: at the parameters and with the families.
(= (kernel:inner $head $front $op $e)
   (let* (((Front $_cs $_rps $xs $ctx $_meaning $inside $_ms $_ns $_args $_rs $_k $_free) $front)
          ((Instance $b ()) (kernel:instance $head $xs (kernel:image $op $e))))
     (kernel:expanded $ctx (kernel:image $inside $b))))

; At the constructor number M of the block, the recursor R of its family F is the minor
; premise at the fields and the recursive calls.
(= (kernel:do (RuleFact $front $f $r $op) (Pair (Of $m $g $xs $recs $es) $rule))
   (let* (((Front $_cs $rps $ps $_ctx $_meaning $_inside $ms $minors $args $rs $_k $_free) $front)
          ($all (kernel:append $args $ps)) ($vars (kernel:append $xs $args))
          ($e (kernel:apply $g $xs))
          ($calls (kernel:append (kernel:each (Call $rs $all) $recs) $xs))
          ($right (kernel:over Lam $vars (kernel:apply (index-atom $minors $m) $calls)))
          ($at (kernel:apply (kernel:apply (index-atom $rs $f) $all) $es))
          ($left (kernel:over Lam $vars (kernel:node (App $at $e))))
          ($t (kernel:over Pi $vars (kernel:claim $ms $f $es $e)))
          ((Spine $h $_ps) (kernel:spine $g)) ((Const $k $_ls) (kernel:form $h))
          ((Of $k $nf $rhs)
           (kernel:take $rule ((Key "ctor" "in") (Key "nfields" Number) (Key "rhs" "ie"))))
          ($nf (size-atom $xs)) ($right (kernel:inner Lam $front $op $rhs)))
     (Equation $r $k $rps (kernel:closed Lam $front $left) (kernel:closed Lam $front $right)
               (kernel:closed Pi $front $t))))
