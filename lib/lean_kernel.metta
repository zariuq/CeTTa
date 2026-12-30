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
(= (kernel:name-link $c)
   (kernel:only (collapse (match &kernel:pairs (Pair $a $b $c) (Pair $a $b)))))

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
   (if (== (get-metatype $x) Grounded)
       (if (== (get-type $x) Number) (kernel:do Ground $x) false) false))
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
   (if (if (== $signs ()) (kernel:same-joins $a $b) false) true
       (if (kernel:same-case (cons (Sign $i false) $signs) $a $b)
           (kernel:same-case (cons (Sign $i true) $signs) $a $b) false)))

; A maximum of maxima is independent of grouping, order and repetition.
; Compare the leaves in both directions before splitting signs. Success
; lifts through successor and through the two ordered arguments of imax.
; Failure says nothing. A zero guard, for example, can hide any left side.
(= (kernel:same-joins $a $b)
   (if (== $a $b) true
       (case (Pair (kernel:summands $a ()) (kernel:summands $b ()))
         (((Pair (cons $x ()) (cons $y ()))
           (case (Pair $x $y)
             (((Pair (Succ $u) (Succ $v)) (kernel:same-joins $u $v))
              ((Pair (IMax $u $v) (IMax $w $z))
               (if (kernel:same-joins $u $w) (kernel:same-joins $v $z) false))
              ($_ false))))
          ((Pair $xs $ys)
           (if (kernel:every (CoveredBy $ys) $xs) (kernel:every (CoveredBy $xs) $ys) false))))))

(= (kernel:summands $l $xs)
   (case $l
     (((Max $a $b) (kernel:summands $a (kernel:summands $b $xs)))
      ($_ (cons $l $xs)))))

(= (kernel:do (CoveredBy $ys) $x) (kernel:some (SameJoin $x) $ys))
(= (kernel:do (SameJoin $x) $y) (kernel:same-joins $x $y))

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
   (let ($kind $a $b) (kernel:key $form)
     (case (collapse (match &kernel:nodes (Node $kind $a $b $e) $e))
       (((cons $e ()) $e)
        (() (let* (($marks (kernel:marks-of $form)) ($e (kernel:fresh))
                   ($_node (add-atom &kernel:nodes (Node $kind $a $b $e)))
                   ($stored (kernel:stored $kind $a $form))
                   ($_term (add-atom &kernel:terms (Term $e $stored $marks))))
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

; A large magnitude already occurs in the exact node key. The
; reverse lookup by node number retrieves it from the very same row.
; As for any numeral, its marks are closed under every substitution.
(= (kernel:stored $kind $a $form)
   (if (== $kind Nat) (if (< $a 4294967296) $form WideNumeral) $form))

(= (kernel:form $e)
   (let $form (kernel:only (collapse (match &kernel:terms (Term $e $f $_marks) $f)))
     (if (== $form WideNumeral)
         (kernel:only (collapse (match &kernel:nodes (Node Nat $n 0 $e) (Nat $n))))
         $form)))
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
; Keep the last of N variables. The next N-1 variables must be
; unused, including beneath further binders. Lower only outer indices.
(= (kernel:change (Thin $n) $k $e $form (Marks $i $_m $_p $_z))
   (if (<= $i (+ $k 1)) $e
       (case $form
         (((Bound $j) (if (<= (+ $k $n) $j) (kernel:node (Bound (- (+ $j 1) $n))) (empty)))
          ($_ Inside)))))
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
   (let* (((Proved $s $e $_e $t) (kernel:line $j))
          ((InstanceOf $outer $put $xs $es) (kernel:discharge $s $vs $is)))
     (Proved $outer (kernel:apply (kernel:over Lam $xs $e) $es)
             (kernel:image $put $e) (kernel:image $put $t))))

; Instantiate both ends of a checked equation at the same arguments.
; This contracts the abstraction, congruence and two beta reductions
; that would otherwise be needed for each use of the equation.
(= (kernel:derive (Substitute $vs $j $is))
   (let* (((Proved $s $x $y $t) (kernel:line $j))
          ((InstanceOf $outer $put $_xs $_es) (kernel:discharge $s $vs $is)))
     (Proved $outer (kernel:image $put $x) (kernel:image $put $y) (kernel:image $put $t))))

; Only an innermost suffix may be discharged. Check even unused
; arguments and retain every free dependency of every input.
(= (kernel:discharge $s $vs $is)
   (let* (($xs (kernel:each LeftOf $vs)) ($es (kernel:each LeftOf $is))
          ((Outside $m $u) (kernel:leave $xs 0 (kernel:rest $vs $s))) ($put (Put $m $xs $es))
          ($outer (kernel:inputs $put $xs $is $u)))
     (InstanceOf $outer $put $xs $es)))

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

; Instantiate a structure once, including its universe arguments.
; Keep its parameters apart from the indices and the still-bound fields.
; Both the typing rule and observation use this telescope.
(= (kernel:telescope $a)
   (let* (((Spine $h $rev) (kernel:spine $a)) ((Const $s $ls) (kernel:form $h))
          ((Structure $ps $_c $t $np $ni $nf $level $eta) (kernel:structure $s))
          (true (kernel:fit $ps $ls)) ($l (kernel:do (Level $ps $ls) $level))
          ($params (kernel:params-in $rev $np $ni))
          ($p (kernel:inside $np (kernel:image (Levels $ps $ls) $t))))
     (FamilyFields $s $l $ni $nf $eta $params $p)))

; A guarded projection must give a proof at every assignment where
; the receiver is a proof. imax m l equals max m l exactly then.
; The guard is determined here from the installed structure.
(= (kernel:field-admitted $guard $m)
   (case $guard
     ((Unrestricted true)
      ((WhenProp $l) (kernel:same-level (IMax $m $l) (Max $m $l))))))

; Field F of x = y. IS supply the domains of earlier fields on
; which the rest of the constructor type depends.
(= (kernel:derive (Field $f $i $j $is $k))
   (let* (((Proved $s $a $_b $q) (kernel:line $i)) ((Proved $u $x $y $a) (kernel:line $j))
          ((FamilyFields $c $l $_ni $_nf $_eta $params $p) (kernel:telescope $a))
          ((Sort $l) (kernel:form $q))
          ($guard (if (kernel:declares) Unrestricted
                      (if (kernel:no-higher (Succ Zero) $l) Unrestricted (WhenProp $l))))
          ((Domain $v $d) (kernel:domain $c $x $guard $f 0 $p $params $is (kernel:join $s $u)))
          ((Proved $r $d $_d $o) (kernel:line $k)) ((Sort $m) (kernel:form $o))
          (true (kernel:field-admitted $guard $m)))
     (Proved (kernel:join $v $r) (kernel:do (FieldOf $c $x) $f) (kernel:do (FieldOf $c $y) $f) $d)))

(= (kernel:do (FieldOf $c $x) $f) (kernel:node (App (kernel:node (Proj $c $f)) $x)))

; The parameters, if ES are NP parameters and NI indices, the last one first.
(= (kernel:params-in $es $np $ni)
   (if (== $ni 0) (if (== (size-atom $es) $np) $es (empty))
       (let (cons $_index $more) $es (kernel:params-in $more $np (- $ni 1)))))

; The type of field F, when P is the type of the constructor from field G on, and ES are
; the parameters and the earlier fields of X.
(= (kernel:domain $c $x $guard $f $g $p $es $is $s)
   (let* (((Pi $a $b) (kernel:form $p)) ($d (kernel:open $a $es)))
     (if (== $f $g) (let () $is (Domain $s $d))
         (let $more (cons (kernel:do (FieldOf $c $x) $g) $es)
           (if (if (== $guard Unrestricted) false (kernel:depends $b $es))
               (let* (((cons $i $others) $is) ((Proved $u $d $_d $k) (kernel:line $i))
                      ((Sort $m) (kernel:form $k)) (true (kernel:field-admitted $guard $m))
                      ($w (kernel:join $s $u)))
                 (kernel:domain $c $x $guard $f (+ $g 1) $b $more $others $w))
               (kernel:domain $c $x $guard $f (+ $g 1) $b $more $is $s))))))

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
          (true (kernel:fit $ps $ls))
          ((Proved $u $v $_v $t) (kernel:line $j)) ($v (kernel:field-value $es $np $nf $f))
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
   (let (cons $first $_part) $parts
     (kernel:standard (kernel:only-constructor (kernel:name (cons $first ()))) $parts)))
(= (kernel:only-constructor $family)
   (let (Inductive $_d $_says (cons $c ())) (kernel:inductive $family) $c))

; ---- Literals. They need the type of numbers of the library, which is looked up once.
(= (kernel:numbers)
   (if (get-state &kernel:numbers) true
       (let true (kernel:do Installed (Inductive ("Nat"))) (change-state! &kernel:numbers true))))

; A numeral is zero or the successor of the one before it.
(= (kernel:numeral-form $n)
   (let* ((true (kernel:do Natural $n)) (true (kernel:numbers)))
     (if (== $n 0) (kernel:meaning () 0)
         (kernel:written () 0 (Nat.succ (lit (- $n 1)))))))
(= (kernel:derive (Successor $n))
   (let $b (kernel:numeral-form $n)
     (Proved () (kernel:node (Nat $n)) $b (kernel:meaning () Nat))))

; A string is made of the list of its characters, each given by its code point. Line I
; types that.
(= (kernel:derive (Characters $codes $i))
   (let* ((true (kernel:every Scalar $codes)) ($b (kernel:written-string $codes))
          ($t (kernel:meaning () String)) ((Proved $s $b $_b $t) (kernel:line $i)))
     (let $v (kernel:node (Str $codes))
       (Proved $s $v (if (kernel:declares) $v $b) $t))))

(= (kernel:written-string $codes)
   (let $list (kernel:characters $codes) (kernel:written () 0 (quote (String.ofList $list)))))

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
          ($written (kernel:written-string $codes))
          ($seen (kernel:do (FieldOf (kernel:library String) $written) 0))
          ($b (kernel:packed $ctor $xs)) ((Proved $v $seen $b $t) (kernel:line $k)))
     (Proved (kernel:join (kernel:join $s $u) $v) $a $literal $t)))

; ---- Operations on literals. One is computed here if its constant satisfies the laws of
; the table, which determine its values. (Licence I NAME F ENV) says that the laws NAME
; were proved for the constant F, and what the names in them mean. The constant has the type
; that the library gives it. Laws of no constant are about the two truth values.
(= (kernel:answer (Laws $name $roles) $_policy)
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

(= (kernel:app-two $f $x $y) (kernel:node (App (kernel:node (App $f $x)) $y)))

; A licence for addition requires the installed Nat. Both computation
; equations of its recursor must be available. The iteration itself
; also works for a lambda: the proof uses the two given equations, not
; a particular implementation of the iterated function.
(= (kernel:derive (IterAdd $amount $law $i $base $step $j $k))
   (let* (((Licence $_add add Nat.add $_env) (kernel:licence $law))
          ($r (kernel:pair (kernel:library Nat) "rec"))
          ($_zero (kernel:equation $r (kernel:library Nat.zero)))
          ($_succ (kernel:equation $r (kernel:library Nat.succ)))
          ($nat (kernel:meaning () Nat))
          ((Translation $g $d) (kernel:translation $nat (kernel:line $i) (kernel:line $base) (kernel:line $step)))
          ((Measured $h $n) (kernel:measurement $nat $j)) ((Measured $a $y) (kernel:measurement $nat $k))
          ($result (kernel:translated-numeral $y $d $n $amount)))
     (Proved () (kernel:app-two $g $h $a) $result $nat)))

(= (kernel:translated-numeral $y $d $n $amount)
   (let true (kernel:checked-offset $d $n $amount) (kernel:node (Nat (+ $y $amount)))))

; At zero the function adds d. At the successor it composes the
; previous translation with itself. Both equations are open in the
; input, and the step also has a distinct iteration variable.
(= (kernel:translation $nat $function $base $step)
   (let* (($fn (kernel:node (Pi $nat (kernel:node (Pi $nat $nat)))))
          ((Proved () $g $_g $fn) $function)
          ((Proved ((Free $u $x)) $at-zero $shift $nat) $base)
          ((Local $u $nat) (kernel:form $x))
          ($at-zero (kernel:app-two $g (kernel:node (Nat 0)) $x))
          ((App $f $constant) (kernel:form $shift)) ((Nat $d) (kernel:form $constant))
          ($f (kernel:node (App (kernel:meaning () Nat.add) $x)))
          ((Proved ((Free $v $m) (Free $u $x)) $next $twice $nat) $step)
          ((Local $v $nat) (kernel:form $m)) (true (< $u $v))
          ($next (kernel:app-two $g (kernel:node (App (kernel:meaning () Nat.succ) $m)) $x))
          ($gm (kernel:node (App $g $m))) ($twice (kernel:node (App $gm (kernel:node (App $gm $x))))))
     (Translation $g $d)))

; Only shift after the proposed integer itself proves the necessary
; width. In particular a tiny claim at a huge exponent is harmless.
(= (kernel:checked-offset $d $n $amount)
   (if (kernel:do Natural $amount)
       (if (== $d 0) (== $amount 0)
           (== (kernel:shift-at-width $d $n (integer:bit-length $amount)) $amount))
       false))

; A positive seed fixes the width before any large integer is built.
; Keep a mismatched width distinct from a computed zero.
(= (kernel:shift-at-width $d $n $width)
   (if (== (+ (integer:bit-length $d) $n) $width)
       (integer:shift-left $d $n) OtherWidth))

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
          ($_b (remove-atom &kernel:nodes (Node $_b1 $_b2 $_b3 $_b4)))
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
         (kernel:let-tail $s $t $b $w (cons $w $es) (kernel:pair $w $o))))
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

; A closed repeated binding at A needs the ordinary claim about its
; first value and a proof that the common step maps A to A. The end
; of the run still denotes its exact iterated value. Fall back if an
; intermediate value escapes, or if the step has other dependencies.
(= (kernel:let-tail $s $t $b $w $es $o)
   (case (collapse (kernel:repeat $s $t $b $w))
     (((cons (Kept $rest $y) ()) (kernel:expand $s (cons $y $es) (kernel:pair $y $o) $rest))
      (() (kernel:expand $s $es $o $b)))))

(= (kernel:repeat () $t $b $w)
   (let* (((Let $t $next) (kernel:form $b)) ((Let $t $tail) (kernel:form $next))
          ((Typed $a $v) (kernel:form $t)) ((Marks 0 0 $_q false) (kernel:marks $w))
          ((Marks 0 0 $_p false) (kernel:marks $a)) ((Marks 1 0 $_u false) (kernel:marks $v))
          ((Spine $h $args) (kernel:spine $v)) ((Const $_c $_ls) (kernel:form $h))
          (true (kernel:diagonal-type $a (kernel:required $h) $args))
          ((Run $n $end) (kernel:run $t $tail 2))
          ($rest (kernel:image (Thin $n) $end))
          ($fn (kernel:node (Lam $a $v))) ($type (kernel:node (Pi $a $a)))
          ($y (kernel:iterated $fn $v $w $n)) ($claims (get-state &kernel:claims))
          ($_ (change-state! &kernel:claims (cons (Claim () $fn $type) $claims))))
     (Kept $rest $y)))

; A typing that holds at specific values might not hold at a variable.
; Require the actual nondependent A -> ... -> A telescope and pass
; that variable to every argument before introducing the open claim.
(= (kernel:diagonal-type $a $t $args)
   (case $args
     ((() (== $a $t))
      ((cons $x $more)
       (let* (((Bound 0) (kernel:form $x)) ((Pi $a $rest) (kernel:form $t)))
         (kernel:diagonal-type $a $rest $more))))))

(= (kernel:run $t $e $n)
   (case (kernel:form $e)
     (((Let $t $b) (kernel:run $t $b (+ $n 1))) ($_ (Run $n $e)))))

; The length belongs to the identity of a run. One file can contain
; different prefixes of the same iteration in either order. The same
; result may also have been reached from a later seed in that chain.
(= (kernel:iterated $fn $v $w $n)
   (let $key (Iteration $fn $w $n)
     (case (collapse (kernel:at "repeat" $key))
       (((cons $y ()) $y)
        (() (let* (($y (kernel:substitutions $v $w $n))
                   ($_ (add-atom &kernel:file (At "repeat" $key $y)))
                   ($_seed (case (collapse (kernel:at "repeat-seed" $y))
                            ((() (add-atom &kernel:file (At "repeat-seed" $y $w)))
                             ((cons $_seen ()) true)))))
              $y))))))

(= (kernel:iterations $fn $w)
   (collapse (match &kernel:file (At "repeat" (Iteration $fn $w $n) $y) (Last $n $y))))

(= (kernel:substitutions $v $x $n)
   (if (== $n 0) $x
       (let $y (kernel:open $v (cons $x ())) (kernel:substitutions $v $y (- $n 1)))))

; By substitution the final value has the seed's type. The number
; and the value are determined by the actual bindings in this file.
(= (kernel:derive (Repeated $n $i $j))
   (let* (((Proved () $x $_x $a) (kernel:line $i)) ((Proved () $f $_f $t) (kernel:line $j))
          ((Pi $a $a) (kernel:form $t)) ((Lam $a $_v) (kernel:form $f))
          ($y (kernel:at "repeat" (Iteration $f $x $n))))
     (Proved () $y $y $a)))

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
      ("opaque" (kernel:value-goal $kind $info (kernel:opaque-keys $info)))
      ("axiom"
       (let* (((Of $c $names $t $_safe) (kernel:record $info ((Key "isUnsafe" (Only false)))))
              ((Signature $constant $_op) (kernel:signature $c $names $t)))
         (Axiom $constant (get-state &kernel:claims))))
      ("inductive" (kernel:families $info)))))

; Before 4.38 an absent opaque safety flag means safe. A supplied
; flag is always checked, and the declared-feature format requires it.
(= (kernel:opaque-keys (JsonObject $pairs))
   (if (kernel:either (kernel:declares) (== (== (kernel:values $pairs "isUnsafe") ()) false))
       ((Key "isUnsafe" (Only false))) ()))

(= (kernel:value-goal $kind $info $keys)
   (let* (((cons $_of (cons $c (cons $names (cons $t (cons $v $_allowed)))))
           (kernel:record $info (cons (Key "value" "ie") $keys)))
          ((Signature $constant $op) (kernel:signature $c $names $t)) ($e (kernel:stated $op $v)))
     (Value $kind $constant $e (get-state &kernel:claims))))

; What is known when a goal is proved by (Proof I J KS): the line I is for the type, J is for
; the value, and KS are for the lets. In the declared-feature edition
; a theorem supplies its statement. Comparing its proof with another
; proof of that proposition uses proof irrelevance.
(= (kernel:facts (Value $kind $constant $e $claims) $i $j $ks)
   (let* (((Constant $c $ps $t) $constant) ((Proved () $e $_e $t) (kernel:line $j))
          ($level (kernel:sort-of $i $t))
          (true (if (== $kind "thm") (kernel:same-level $level Zero) true))
          (true (kernel:every IsProved (kernel:pairs $claims $ks)))
          ($l (kernel:node (Const $c $ps))))
     (if (if (== $kind "thm") (kernel:declares) (== $kind "opaque"))
         (cons $constant ())
         (cons $constant (cons (Equation $c 0 $ps $l $e $t) ())))))

(= (kernel:facts (Axiom $constant $claims) $i $_j $ks)
   (let* (((Constant $c $_ps $t) $constant) ($_l (kernel:sort-of $i $t))
          (true (kernel:every IsProved (kernel:pairs $claims $ks))))
     (if (kernel:axiom-role $constant)
         (cons $constant ()) (cons $constant (cons (Assumption $c) ())))))

(= (kernel:facts (Generated $facts $claims) $_i $_j $ks)
   (let true (kernel:every IsProved (kernel:pairs $claims $ks)) $facts))

(= (kernel:sort-of $i $t)
   (let* (((Proved () $t $_t $k) (kernel:line $i)) ((Sort $l) (kernel:form $k))) $l))

; An axiom that has the name of one of the library's must be that one, and what it speaks of
; must be the library's. Any other is an assumption of what follows.
(= (kernel:axiom-role $constant)
   (kernel:of-library $constant (("propext") ("Classical" "choice") ("Quot" "sound"))))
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
;   (Apart X Y)   Refuted, only for a checked contradiction of this declaration
;   End           (Assuming CS), if nothing is left to be proved: CS are the axioms that are none
;                 of the library's
; and nothing to anything else. No declaration is heard before the last one is accepted.
; A ByRelease request may return (Restricted WHY) on Step or Proof
; before admitting that line or declaration. Only the caller selects
; the axiom and conversion policies, including on independent replay.
(= (kernel:hear $message) (kernel:hear-with "open" $message))
(= (kernel:hear-with $policy $message)
   (let true (kernel:do Ground $message) (kernel:answer $message $policy)))

; A message has no variables. Check each number with an integer-only
; operation. Subtracting a nonfinite input from itself could raise.
(= (kernel:do Ground $x)
   (case (get-metatype $x)
     ((Variable false)
      (Expression (kernel:every Ground $x))
      (Grounded
       (if (== (get-type $x) Number) (case (integer:xor $x $x) ((0 true) ($_ false))) true))
      ($_ true))))

(= (kernel:answer (Record $record) $policy)
   (case (kernel:heard $record)
     (((Declaration $kind $info)
       (let* ((Nothing (get-state &kernel:asked)) ($_ (kernel:forget-lets)))
         (if (== $kind "quot") (kernel:quotient $info)
             (let* (($goal (kernel:offer (kernel:goal $kind $info)))
                    ($_keep (kernel:remember-source $policy $goal $info)))
               $goal))))
      ($_ Stored))))

; A let in the observed major can hide a constructor in the original
; file. Only a source declaration supplies this syntax. Its expanded
; type, value and annotation claims still need their complete proofs.
(= (kernel:remember-source $policy $goal $info)
   (case (Pair $policy $goal)
     (((Pair (ByRelease $_p) (Value $_kind (Constant $c $_ps $_t) $_v (cons $_claim $_rest)))
       (let* (((JsonObject $pairs) $info)
              ($e (kernel:read "ie" (kernel:only (kernel:values $pairs "type")))))
         (add-atom &kernel:file (At "before-lets" $c $e))))
      ($_ true))))

; Check unconditional restrictions of the records before asking for evidence.
; Publication checks the actual facts again, including all generated names.
(= (kernel:offer $goal)
   (let true (case $goal
               (((Families $types $ctors $recs $_claims) (kernel:block-records $types $ctors $recs))
                ((Axiom $constant $_claims)
                 (let* (((Constant $c $_ps $_t) $constant) ($_role (kernel:axiom-role $constant)))
                   (kernel:do Available $c)))
                ((Value $_kind (Constant $c $_ps $_t) $_e $_claims) (kernel:do Available $c))))
     (kernel:ask $goal)))

(= (kernel:do Available $c) (if (kernel:do Reserved $c) false (kernel:do Fresh $c)))

; ---- Contradictions. The driver asks this question about the original
; declaration when there is no accepted proof. Only a positive answer
; licenses refusal. No step, search state or proposed witness is consulted.
(= (kernel:conflict $goal)
   (case $goal
     (((Value $kind (Constant $_c $_ps $t) $v $claims)
       (if (kernel:some BadAnnotation $claims) true
           (if (kernel:bad-use $t) true
               (if (kernel:bad-use $v) true
                   (if (kernel:bad-type $kind $t) true (kernel:clash 0 $v (kernel:observe $t)))))))
      ((Axiom (Constant $_c $_ps $t) $claims)
       (if (kernel:some BadAnnotation $claims) true
           (if (kernel:bad-use $t) true (kernel:bad-type "axiom" $t))))
      ((Families $types $ctors $_recs $_claims)
       (if (kernel:some BadFormer $types) true
           (if (== (collapse (kernel:oversize $types $ctors)) (cons true ())) true
               (kernel:bad-containers $types $ctors)))))))

; A let leaves its typing obligation in the original scope even if
; substitution removed every use of its value.
(= (kernel:do BadAnnotation (Claim $outside $v $t))
   (== (collapse (kernel:clash (kernel:above $outside) $v $t)) (cons true ())))

; A type former must itself be a type before any name of the block exists.
(= (kernel:do BadFormer (Type $_c (Constant $_n $_ps $t) $_ks $_says))
   (if (kernel:bad-use $t) true (kernel:bad-type "inductive" $t)))

; A syntactically exposed field sort must meet the same ceiling as the
; Fields judgment. A block parameter is not a field. In a block with a
; hidden result sort there is no such test until the sort is established.
(= (kernel:oversize
     (cons (Type $_c (Constant $_n $_ps $t) $_ks (Says $_cs $np $_ni $_nested $_rec $info)) $more) $ctors)
   (let* (((End $_count (Sort $l)) (kernel:end (kernel:expose $t) 0)) ($limit (kernel:ceiling $l $info)))
     (if (kernel:some (OtherSort $l) $more) true
         (if (kernel:some (OtherParameters $t $np) (kernel:append $more $ctors)) true
             (if (== $limit AnySort) false (kernel:some (Wide $np $limit) $ctors))))))
(= (kernel:do (OtherSort $l) (Type $_c (Constant $_n $_ps $t) $_ks $_says))
   (case (kernel:end $t 0) (((End $_count (Sort $m)) (== (kernel:same-level $l $m) false)) ($_ false))))
(= (kernel:do (OtherParameters $t $np) $record)
   (let (Constant $_c $_ps $u) (kernel:do ConstantOf $record) (kernel:other-domain $np $t $u)))
(= (kernel:other-domain $n $t $u)
   (if (== $n 0) false
       (case (Pair (kernel:form $t) (kernel:form $u))
         (((Pair (Pi $a $b) (Pi $c $d))
           (case (Pair (kernel:form $a) (kernel:form $c))
             (((Pair (Sort $l) (Sort $m))
               (if (kernel:same-level $l $m) (kernel:other-domain (- $n 1) $b $d) true))
              ($_ false))))
          ($_ false)))))
(= (kernel:do (Wide $np $limit) (Ctor $_k $_constant $e $nf $_says))
   (let (Opened $xs $_target) (kernel:opened (+ $np $nf) 0 () $e)
     (kernel:some (WideDomain $np $limit) $xs)))
(= (kernel:do (WideDomain $np $limit) $x)
   (let (Local $n $a) (kernel:form $x)
     (if (< $n $np) false
         (case (collapse (kernel:form (kernel:required $a)))
           (((cons (Sort $m) ()) (== (kernel:no-higher $m $limit) false)) ($_ false))))))

; In a syntactically exposed telescope the only new names available in
; a constructor are the family variables at the common parameters. Reuse
; the substitution of the block, without assuming any typing lines.
(= (kernel:bad-containers $types $records)
   (let* (((cons (Type $_c (Constant $_n $ps $t) $_ks (Says $_cs $np $_ni $nested $_r $features)) $_) $types)
          ((End $_arity (Sort $l)) (kernel:end $t 0))
          ((Opened $xs $_end) (kernel:opened $np 0 () $t))
          ($own (kernel:each (VisibleFamily $ps $xs) (kernel:numbered $np $types)))
          ((WrittenBlock $inner $given $found) (kernel:written-block $types $records $ps $xs $own)))
     (if (== (size-atom $found) $nested)
         (if (kernel:some (BadContainer $np $l $features) $found) true
             (let (Specialized $_others $ctors)
                  (kernel:specialize-block $np (size-atom $own) $inner $given $found)
               (if (kernel:impossible-flags $np $types $ctors) true
                   (kernel:some (BadConstructor $np) $ctors))))
         true)))
; Read every constructor in the specialized block, including those
; contributed by its containers. Before opening the fields, their
; variables are still bound. The parameters have levels below NP.
; Consequently the largest free level plus one exceeds NP exactly
; when the written domain mentions a family, even below an argument.
(= (kernel:impossible-flags $np $types $ctors)
   (let $flags (kernel:constructor-flags $np $ctors (Occurs false false))
     (kernel:some (Contradicts $flags) $types)))

(= (kernel:constructor-flags $np $ctors $seen)
   (case $ctors
     ((() $seen)
      ((cons (Constructor $_f $_g $_nf $t $_claims) $more)
       (let $next (kernel:field-flags $np $t $seen)
         (kernel:constructor-flags $np $more $next))))))

(= (kernel:field-flags $np $t (Occurs $used $arrow))
   (case (kernel:form $t)
     (((Pi $a $b)
       (let (Marks $_i $n $_p $_z) (kernel:marks $a)
         (if (< $np $n)
             (kernel:field-flags $np $b (Occurs true (kernel:either $arrow (kernel:do IsProduct $a))))
             (kernel:field-flags $np $b (Occurs $used $arrow)))))
      ($_ (Occurs $used $arrow)))))

(= (kernel:do (Contradicts (Occurs $used $arrow))
              (Type $_c $_constant $_ks (Says $_cs $_np $_ni $_nested $rec $info)))
   (if (== $rec $used)
       (case $info
         (((Features $_imp $_k $_proj $_eta $_large) false)
          ($_ (== (== $info $arrow) false))))
       true))

(= (kernel:do (VisibleFamily $ps $xs) (Pair $n (Type $c (Constant $_c $ps $t) $_ks $_says)))
   (let (Instance $x ()) (kernel:instance Pi $xs $t)
     (kernel:family $n $x (kernel:do (Member $ps $xs) $c))))

(= (kernel:do (BadConstructor $np) (Constructor $_f $_g $nf $t $_claims))
   (let (Marks $_i $n $_p $lets) (kernel:marks $t)
     (if $lets (case (kernel:end $t 0) (((End $_k (Let $_binding $_body)) true) ($_ false)))
         (if (kernel:bad-use $t) true
             (if (kernel:negative-domain $np $t) true
                 (let (Opened $fields $_target) (kernel:opened $nf $n () $t)
                   (kernel:some BadDomain $fields)))))))
(= (kernel:do BadDomain $x)
   (let (Local $_n $type) (kernel:form $x) (kernel:bad-type "domain" $type)))

; A nested family has the block's sort. Its own type may mention the
; parameters alone. Requiring a type for an application of a sort, or
; taking the family itself as a function domain, is impossible.
(= (kernel:container-shape $type)
   (let* (((Marks 0 $n $_p false) (kernel:marks $type))
          ((End $ni (Sort $m)) (kernel:end $type 0)))
     (ContainerShape $n $ni $m)))
(= (kernel:do (BadContainer $np $l $features) $e)
   (let (Marks $i $_n $_u $_z) (kernel:marks $e)
     (if (== $i 0)
         (let* (((Container $c $ls $es $_np $_cs $_ks) (kernel:container $e))
                ($x (kernel:special $ls $es $c))
                ((ContainerShape $n $ni $m) (kernel:container-shape $x)))
           (if (< $np $n) true
               (if (kernel:same-level $l $m)
                   (if (kernel:container-allows $features $c $ni) (kernel:some BadParameter $es) true)
                   true)))
         true)))
; Replacing the occurrence by a local hides its parameters, including
; any use of a constructor before that constructor is installed.
(= (kernel:do BadParameter $e)
   (if (kernel:bad-use $e) true
       (case (kernel:form $e)
         (((App $f $x)
           (case (kernel:form $f)
             (((Proj $s $i) (== (collapse (kernel:forbidden-projection $s $i $x)) (cons true ())))
              ($_ (case (collapse (kernel:form (kernel:required $f)))
                    (((cons (Sort $_l) ()) true) ($_ false)))))))
          ($_ false)))))
(= (kernel:negative-domain $np $t)
   (case (kernel:form $t)
     (((Pi $a $b)
       (let (Marks $i $_n $_u $_z) (kernel:marks $a)
         (if (kernel:bad-recursion $np (if (== $i 0) (kernel:expose $a) $a)) true
             (kernel:negative-domain $np $b))))
      ($_ (kernel:bad-recursion $np $t)))))

; A recursive argument may return the family. Its domains and its
; result indices cannot depend rigidly on the family. Bound field
; variables are still indices here. Only the families are local above NP.
(= (kernel:bad-recursion $np $t)
   (case (kernel:form $t)
     (((Pi $a $b) (if (kernel:do (RigidUse $np) $a) true (kernel:bad-recursion $np $b)))
      ($_ (let (Spine $h $indices) (kernel:spine $t)
            (case (kernel:form $h)
              (((Local $n $_type) (if (< $n $np) false (kernel:some (RigidUse $np) $indices)))
               ((Const $c $_ls)
                (if (kernel:fixed-head $c) (kernel:some (RigidUse $np) $indices)
                    (== (collapse (kernel:negative-cast $np $c $indices)) (cons true ()))))
               ($_ false))))))))

; A cast along equality of an index with itself cannot hide a negative
; occurrence. Its proof can be replaced at that proposition by reflexivity.
; Require the installed equality family and its computation equation.
(= (kernel:negative-cast $np $c (cons $_proof (cons $x (cons $base (cons $_m (cons $x (cons $_a ())))))))
   (let true (kernel:equality-eliminator $c) (kernel:bad-recursion $np $base)))
(= (kernel:equality-eliminator $c)
   (let* (($eq (kernel:library Eq)) ($c (kernel:pair $eq "rec")) (true (kernel:do Installed Equality))
          ((Inductive $_n (Says (cons $eq ()) 2 1 0 $_rec $_flags) $_ctors) (kernel:inductive $eq))
          ($_rule (kernel:equation $c (kernel:only-constructor $eq))))
     true))
(= (kernel:do (RigidUse $np) $t)
   (case (kernel:form $t)
     (((Local $n $_type) (<= $np $n))
      ((Pi $a $b) (if (kernel:do (RigidUse $np) $a) true (kernel:do (RigidUse $np) $b)))
      ((App $h $_x) (kernel:do (RigidUse $np) $h))
      ($_ false))))

; The leaves of an expression must have the right declarations in the file
; prefix. This test ignores binders and sees each shared node once. Only
; successful lookups are remembered, and only for this file.
; In a uniform run the seed already mentions the same operator and
; has the same necessary type. Do not unfold the shared arguments
; into a tree when a malformed witness calls for a diagnostic.
(= (kernel:diagnostic-input $e)
   (case (collapse (kernel:at "repeat-seed" $e))
     (((cons $w ()) $w) (() $e))))

(= (kernel:bad-use $e)
   (case (collapse (kernel:at "supported" $e))
     (((cons Seen ()) false)
      (() (if (kernel:bad-node (kernel:form (kernel:diagnostic-input $e))) true
              (let $_ (add-atom &kernel:file (At "supported" $e Seen)) false))))))

(= (kernel:bad-node $form)
   (case $form
     (((Const $c $ls)
       (case (collapse (kernel:constant $c))
         ((() true) ((cons (Constant $_c $ps $_t) ()) (== (kernel:fit $ps $ls) false)))))
      ((Proj $s $i)
       (case (collapse (kernel:inductive $s))
         ((() true)
          ((cons (Inductive $_s (Says $_cs $np $_ni $_nested $_rec $info) (cons $ctor ())) ())
           (case $info
             (((Features $_imp $_k false $_eta $_large) true)
              ($_ (let* (((Constant $_c $_ps $t) (kernel:constant $ctor)) ((End $n $_) (kernel:end $t 0)))
                    (<= $n (+ $np $i)))))))
          ($_ true))))
      ((Nat $_n) (== (collapse (kernel:numbers)) ()))
      ((Bytes $_xs) (kernel:do MissingSymbol ByteArray))
      ((Str $codes)
       (if (kernel:some MissingSymbol (String.ofList List.nil Char)) true
           (== (collapse (kernel:bad-string $codes)) (cons true ()))))
      ($_ (case (kernel:parts $form)
            (((Parts $_head $_under $a $b) (if (kernel:bad-use $a) true (kernel:bad-use $b)))
             (Leaf false)))))))

(= (kernel:do MissingSymbol $name) (kernel:do Fresh (kernel:library $name)))

; The character list must be accepted at the file's actual String type.
; A constant with the familiar spelling can have a different codomain.
(= (kernel:bad-string $codes)
   (let (Constant $_c $_params $t) (kernel:constant (kernel:library String.ofList))
     (if (kernel:not-product (kernel:expose $t)) true
         (kernel:apart (kernel:expose (kernel:required (kernel:written-string $codes)))
                       (kernel:expose (kernel:meaning () String))))))

; These are necessary types under the hypothesis that the term is typable.
; No inference here can establish a typing. Stop when a product is hidden
; by conversion, or a head has no such inversion.
(= (kernel:required $e)
   (case (collapse (kernel:at "required" $e))
     (((cons $t ()) $t)
      (() (let* (($t (kernel:inversion $e)) ($_ (add-atom &kernel:file (At "required" $e $t))))
            $t)))))

(= (kernel:inversion $e)
   (case (kernel:form $e)
     (((Sort $l) (kernel:node (Sort (Succ $l))))
      ((Local $_n $a) $a)
      ((Nat $n) (let $_checked (kernel:numeral-form $n) (kernel:meaning () Nat)))
      ((Lam $a $b)
       (let* (((Marks $_i $n $_p $_z) (kernel:marks $e)) ($x (kernel:node (Local $n $a)))
              ($body (kernel:open $b (cons $x ()))) ($t (kernel:required $body)))
         (kernel:over Pi (cons $x ()) $t)))
      ((Pi $a $b)
       (let* (((Sort $l) (kernel:form (kernel:expose (kernel:required $a))))
              ((Marks $_i $n $_p $_z) (kernel:marks $e)) ($x (kernel:node (Local $n $a)))
              ($body (kernel:open $b (cons $x ())))
              ((Sort $m) (kernel:form (kernel:expose (kernel:required $body)))))
         (kernel:node (Sort (IMax $l $m)))))
      ((Const $c $ls)
       (let* (((Constant $_c $ps $t) (kernel:constant $c)) (true (kernel:fit $ps $ls)))
         (kernel:image (Levels $ps $ls) $t)))
      ((App $f $x)
       (case (kernel:form $f)
         (((Proj $s $i)
           (let (Projection $_level $domain) (kernel:projection-domain $s $i $x) $domain))
          ($_ (let (Pi $_a $b) (kernel:form (kernel:required $f)) (kernel:open $b (cons $x ()))))))))))

; Inverting a projection determines the field type under the hypothesis
; that the projection was well typed. It grants no projection permission.
; Earlier fields are substituted just as in the Field judgment.
(= (kernel:projection-domain $s $i $x)
   (let* (($owner (kernel:expose (kernel:required $x)))
          ((FamilyFields $s $l $_ni $_nf $_eta $params $p) (kernel:telescope $owner))
          ((Domain $_scope $d) (kernel:domain $s $x Unrestricted $i 0 $p $params () ())))
     (Projection $l $d)))

; A container parameter is checked even if the constructor of the
; container never uses it. Data cannot be extracted from a proof.
(= (kernel:forbidden-projection $s $i $x)
   (if (== (collapse (kernel:invalid-receiver $x)) (cons true ())) true
       (let* (($a (kernel:expose (kernel:required $x))) ((Spine $h $_args) (kernel:spine $a))
              ((Const $c $_us) (kernel:form $h)) ($_family (kernel:inductive $c)))
         (if (== $s $c) (kernel:proof-projection $s $i $x) true))))
(= (kernel:invalid-receiver $x)
   (let* (((App $f $y) (kernel:form $x)) ((Proj $s $i) (kernel:form $f)))
     (kernel:forbidden-projection $s $i $y)))
(= (kernel:proof-projection $s $i $x)
   (let* ((false (kernel:declares)) ((Projection $l $d) (kernel:projection-domain $s $i $x))
          (true (kernel:same-level $l Zero)) ((Sort $m) (kernel:form (kernel:required $d))))
     (kernel:no-higher (Succ Zero) $m)))

(= (kernel:bad-type $kind $t)
   (if (== (collapse (kernel:bad-argument $t)) (cons true ())) true
       (case (collapse (kernel:form (kernel:expose (kernel:required $t))))
         (((cons (Pi $_a $_b) ()) true)
          ((cons (Local $_n $_type) ()) true)
          ((cons (Sort $l) ()) (if (== $kind "thm") (== (kernel:same-level $l Zero) false) false))
          ($_ (case (kernel:form $t)
                (((Pi $a $b)
                  (let* (((Marks $_i $n $_p $_z) (kernel:marks $t)) ($x (kernel:node (Local $n $a))))
                    (if (kernel:bad-type "domain" $a) true
                        (kernel:bad-type "body" (kernel:open $b (cons $x ()))))))
                 ($_ false))))))))

; A single transparent head and the arguments already on its spine. In
; particular the spelling of an arithmetic constant supplies no equation.
; A recursor equation has a different left side, even at constructor zero.
(= (kernel:expose $e)
   (let (Spine $h $rev) (kernel:spine $e)
     (case (kernel:form $h)
       (((Const $c $ls)
         (case (collapse (kernel:equation $c 0))
           (((cons (Equation $_c $_k $ps $l $r $_t) ())
             (if (== (kernel:form $l) (Const $c $ps))
                 (kernel:instantiate (kernel:image (Levels $ps $ls) $r) (kernel:onto $rev ())) $e))
            ($_ $e))))
        ((Lam $_a $_b) (kernel:instantiate $h (kernel:onto $rev ())))
        ((Str $codes) (if (kernel:declares) $e (kernel:apply (kernel:written-string $codes) $rev)))
        ($_ $e)))))

(= (kernel:instantiate $f $args)
   (case $args
     ((() $f)
      ((cons $x $more)
       (case (kernel:form $f)
         (((Lam $_a $b) (kernel:instantiate (kernel:open $b (cons $x ())) $more))
          ($_ (kernel:apply $f (kernel:onto $args ())))))))))

; Observe a head redex from an admitted computation equation only when
; its instantiated left hand side matches exactly. Replacing a numeral
; by its constructor uses the same licence as in an ordinary proof.
(= (kernel:observe $e)
   (let $u (kernel:expose $e)
     (case (kernel:form $e)
       (((App $_f $u) (kernel:observe $u))
        ($_ (case (collapse (kernel:observe-head $u))
              (((cons $v ()) (kernel:expose $v)) (() $u))))))))
(= (kernel:observe-head $u)
   (let (App $f $x) (kernel:form $u)
     (case (kernel:form $f)
       (((Proj $s $i)
         (case (collapse (kernel:literal-view $s $i $x))
           (((cons $v ()) $v) (() (kernel:projected-head $s $i $x)))))
        ($_ (kernel:observe-rule $u))))))

; A constructor spine, a sequence of recursor arguments, and a
; de Bruijn telescope have the same reversal of a finite interval.
; Check membership before reversing, including the empty interval.
(= (kernel:reverse-slot $i $length)
   (let* ((true (kernel:do Natural $i)) (true (< $i $length))) (- $length (+ $i 1))))
(= (kernel:field-value $args $np $nf $i)
   (let* ((true (== (size-atom $args) (+ $np $nf))) ($slot (kernel:reverse-slot $i $nf)))
     (index-atom $args $slot)))

(= (kernel:projected-head $s $i $x)
   (let* (((Structure $ps $c $_t $np $_ni $nf $_l $_eta) (kernel:structure $s))
          ((Spine $h $args) (kernel:spine (kernel:expose $x)))
          ((Const $c $ls) (kernel:form $h)) (true (kernel:fit $ps $ls)))
     (kernel:field-value $args $np $nf $i)))

; Inspecting field zero of a literal is separate from reconstructing
; that literal. Match the actual constructor and the UTF-8 data used
; by the string representation, just as in an encoding proof.
(= (kernel:literal-view $s 0 $x)
   (case (kernel:form $x)
       (((Bytes $xs)
         (let* (($s (kernel:library ByteArray)) ($_library (kernel:byte-library))
                (true (kernel:every Byte $xs)))
           (kernel:byte-data $xs)))
        ((Str $codes)
         (let* (($s (kernel:library String)) ((ByteLibrary $ctor $bytes) (kernel:byte-library))
                ((Structure () $_k $t 0 0 $_nf $_l $_eta) (kernel:structure $s))
                ((Pi $bytes $_rest) (kernel:form $t))
                ($xs (kernel:flat (kernel:each Encode $codes)))
                ($data (kernel:projected-head $s 0 (kernel:written-string $codes)))
                ($data (kernel:packed $ctor $xs)))
           (kernel:node (Bytes $xs)))))))

(= (kernel:constructor-form $v)
   (case (kernel:form $v)
     (((Nat $n) (kernel:numeral-form $n))
      ($_ $v))))
; Inspect a chain of eliminators on a finite enumeration from
; the innermost discriminant out. Other arguments stay untouched.
(= (kernel:discriminant $c $x)
   (case (collapse (kernel:enumeration $c))
     (((cons true ()) (kernel:observe $x)) ($_ (kernel:expose $x)))))
(= (kernel:enumerated $s)
   (let (Inductive $_s (Says (cons $s ()) 0 0 0 false $_info) $ks) (kernel:inductive $s) $ks))
(= (kernel:enumeration $c)
   (let (Pair $s "rec") (kernel:name-link $c)
     (< 1 (size-atom (kernel:enumerated $s)))))

(= (kernel:observe-rule $e)
   (let* (((Spine $h (cons $major $earlier)) (kernel:spine $e))
          ((Const $c $ls) (kernel:form $h)) ($a (kernel:constructor-form (kernel:discriminant $c $major)))
          ((Spine $head $fields) (kernel:spine $a)) ((Const $k $_levels) (kernel:form $head))
          ((Equation $_c $_k $ps $l $r $_t) (kernel:equation $c $k)) (true (kernel:fit $ps $ls))
          ($args (kernel:onto $earlier (kernel:minor-fields $l (size-atom $earlier) $fields)))
          ($op (Levels $ps $ls))
          ($left (kernel:apply $h (cons $a $earlier)))
          ($left (kernel:instantiate (kernel:image $op $l) $args)))
     (kernel:instantiate (kernel:image $op $r) $args)))

; The parameters in the constructor are already supplied to the recursor.
; Read the remaining binders of its equation to find the actual fields.
(= (kernel:minor-fields $lhs $earlier $rev)
   (if (== $earlier 0)
       (case (kernel:form $lhs)
         (((Lam $_a $b) (let (cons $x $more) $rev
                          (kernel:append (kernel:minor-fields $b 0 $more) (cons $x ()))))
          ($_ ())))
       (let (Lam $_a $b) (kernel:form $lhs) (kernel:minor-fields $b (- $earlier 1) $rev))))

; Look under a lambda and its product together, opening both with the
; same fresh variable. A term cannot have two different sort levels.
(= (kernel:clash $n $v $t)
   (case (Pair (kernel:form $v) (kernel:form $t))
     (((Pair (Lam $a $b) (Pi $a $d))
       (let $x (kernel:node (Local $n $a))
         (kernel:clash (+ $n 1) (kernel:open $b (cons $x ())) (kernel:observe (kernel:open $d (cons $x ()))))))
      ((Pair (Lam $a $_b) (Pi $c $_d)) (kernel:apart $a $c))
      ((Pair (Pi $_a $_b) $_)
       (if (kernel:bad-type "product" $v) true
           (kernel:apart (kernel:required $v) (kernel:observe $t))))
      ((Pair (Lam $_a $_b) $_) (kernel:not-product $t))
      ((Pair (App $f $x) $_)
       (case (kernel:form $f)
         (((Proj $s $i) (if (== (collapse (kernel:bad-argument $x)) (cons true ())) true
                            (if (== (collapse (kernel:field-clash $s $i $x $t)) (cons true ())) true
                                (kernel:result-clash $v $t))))
          ($_ (if (== (collapse (kernel:bad-argument $v)) (cons true ())) true
                  (kernel:result-clash $v $t))))))
      ($_ (kernel:result-clash $v $t)))))

(= (kernel:result-clash $v $t)
   (if (== (collapse (kernel:unequal-literals $v $t)) (cons true ())) true
       (let* (($a (kernel:required $v)) ($b (kernel:expose $a)))
         (kernel:apart (kernel:observe $b) (kernel:observe $t)))))
(= (kernel:not-product $t)
   (let (Spine $h $_args) (kernel:spine $t)
     (case (kernel:form $h)
       (((Sort $_l) true) ((Local $_n $_t) true)
        ((Const $c $_ls) (kernel:fixed-head $c)) ($_ false)))))

(= (kernel:bad-argument $e)
   (case (collapse (kernel:at "arguments" $e))
     (((cons Seen ()) false)
      (() (if (kernel:bad-call $e) true
              (let $_ (add-atom &kernel:file (At "arguments" $e Seen)) false))))))

; A known sort for a product does not type every argument in it.
; Inspect both the domain and the body at the same fresh local as
; inversion. Keep the existing per-expression sharing for both walks.
(= (kernel:bad-call $e)
   (case (kernel:form (kernel:diagnostic-input $e))
     (((App $f $x)
       (if (== (collapse (kernel:argument-clash $e $f $x)) (cons true ())) true
           (kernel:bad-subject $f)))
      ((Pi $a $b)
       (let* (((Marks 0 $n $_p false) (kernel:marks $e)) ($x (kernel:node (Local $n $a))))
         (if (== (collapse (kernel:bad-argument $a)) (cons true ())) true
             (== (collapse (kernel:bad-argument (kernel:open $b (cons $x ())))) (cons true ()))))))))

; A lambda in function position must itself be well typed, also
; before beta reduction discards an argument or identifies variables.
(= (kernel:bad-subject $f)
   (case (kernel:form $f)
     (((Lam $a $b)
       (let* (((Marks $_i $n $_p $_z) (kernel:marks $f)) ($x (kernel:node (Local $n $a))))
         (kernel:bad-subject (kernel:open $b (cons $x ())))))
      ((App $_g $_x) (kernel:bad-argument $f))
      ($_ false))))

; Each actual application needs a function, even inside a discarded
; argument. For a hidden product require a positive obstruction before
; refusing. A value bound by a let has already been substituted here.
(= (kernel:argument-clash $e $f $x)
   (let (Marks $_i $n $_p $_z) (kernel:marks $e)
     (case (kernel:form $f)
       (((Lam $a $_body) (kernel:clash $n $x (kernel:observe $a)))
        ($_ (let $t (kernel:required $f)
              (case (kernel:form $t)
                (((Pi $d $_b) (kernel:clash $n $x (kernel:observe $d)))
                 ($_ (kernel:nonfunction $t))))))))))

(= (kernel:nonfunction $t)
   (let* (((Marks 0 $_n $_p false) (kernel:marks $t))
          ((Sort $_u) (kernel:form (kernel:required $t))))
     (if (kernel:not-product $t) true
         (let (Sort $_v) (kernel:form (kernel:local-projection $t)) true))))

; A let value or a constructor can still expose a concrete field. Only
; the actual projection of an open local is blocked in this comparison.
(= (kernel:local-projection $e)
   (let* (((App $f $x) (kernel:form $e)) ((Proj $owner $i) (kernel:form $f))
          ((Local $_k $_t) (kernel:form $x))
          ((Projection $l $a) (kernel:projection-domain $owner $i $x))
          (true (kernel:no-higher (Succ Zero) $l)))
     $a))

; Rigid types with the same inductive head can agree only at convertible
; arguments. Inspect each difference at the domain of that argument.
; In particular, proof arguments cannot be distinguished by their names.
(= (kernel:apart $a $b)
   (if (== $a $b) false
       (if (== (collapse (kernel:local-type-clash $a $b)) (cons true ())) true
           (if (== (collapse (kernel:distinct-indices $a $b)) (cons true ())) true
               (kernel:apart-heads $a $b)))))

; At the same rigid application prefix the last domain is shared,
; including any preceding parameters. Two distinct assumptions at a
; postulated data type have no defining equation or structure eta.
; For functions returning a type, compare results on one fresh local
; at the actual shared domain. An eta expansion alone gives no clash.
; The family must return a type. No information passes to admission.
(= (kernel:distinct-indices $a $b)
   (let* (((App $f $x) (kernel:form $a)) ((App $f $y) (kernel:form $b))
          ((Spine $h $_args) (kernel:spine $f))
          (true (case (kernel:form $h)
                  (((Local $_n $_t) true) ((Const $c $_levels) (kernel:rigid-family $c)))))
          ((Pi $domain $body) (kernel:form (kernel:required $f)))
          ((Sort $_u) (kernel:form $body))
          ($d (kernel:expose $domain)))
     (case (kernel:form $d)
       (((Const $carrier $_us)
         (let* ((true (kernel:postulated $carrier))
                ((Sort $l) (kernel:form (kernel:required $d)))
                (true (kernel:no-higher (Succ Zero) $l))
                ($i (kernel:observed-index $d $x)) ($j (kernel:observed-index $d $y)))
           (if (== $i $j) false (kernel:separate-heads $d $i $j))))
        ((Pi $_a $t)
         (let* (((Sort $_v) (kernel:form $t))
                ($d (kernel:required $x)) ($d (kernel:required $y)))
           (kernel:separate $d $x $y)))))))

; Use the same comparison at a type index as at an ordinary argument.
; The original and exposed expressions must be at the actual domain.
; A stuck method may still have the motive application as its type.
(= (kernel:observed-index $domain $x)
   (let* (($domain (kernel:observe (kernel:required $x)))
          ($y (kernel:observe $x)) ($t (kernel:required $y))
          ((Spine $h $_args) (kernel:spine $y))
          ($domain (case (kernel:form $h)
                     (((Local $_n $_t) $t)
                      ((Const $c $_us)
                       (if (kernel:fixed-head $c)
                           (let true (kernel:postulated $c) $t)
                           (kernel:expose $t)))))))
     $y))

; A local type family is rigid when its arguments reach a sort.
; A fully applied inductive type has a different head. The arguments
; of a single local family can still be proofs of the same proposition.
(= (kernel:local-type-clash $a $b)
   (case (collapse (kernel:local-type $a))
     (((cons $x ())
       (case (collapse (kernel:local-type $b))
         (((cons $y ()) (== (== $x $y) false))
          (() (kernel:inductive-head $b)))))
      (() (let $_right (kernel:local-type $b) (kernel:inductive-head $a))))))
(= (kernel:local-type $e)
   (let* (((Spine $h $args) (kernel:spine $e)) ((Local $n $a) (kernel:form $h))
          ((Sort $_l) (kernel:form (kernel:inside (size-atom $args) $a))))
     $n))

(= (kernel:apart-heads $a $b)
   (case (Pair (kernel:form $a) (kernel:form $b))
     (((Pair (Sort $l) (Sort $m)) (== (kernel:same-level $l $m) false))
      ((Pair (Sort $_l) (Pi $_x $_y)) true)
      ((Pair (Pi $_x $_y) (Sort $_l)) true)
      ((Pair (Sort $_l) (Local $_n $_t)) true)
      ((Pair (Local $_n $_t) (Sort $_l)) true)
      ((Pair (Sort $l) $_) (kernel:apart-sort $l $b))
      ((Pair $_ (Sort $l)) (kernel:apart-sort $l $a))
      ((Pair (Pi $d $x) (Pi $d $y))
       (case (Pair (kernel:form $x) (kernel:form $y))
         (((Pair (Sort $l) (Sort $m)) (== (kernel:same-level $l $m) false))
          ((Pair (Bound $_n) (Pi $_a $_b)) true)
          ((Pair (Pi $_a $_b) (Bound $_n)) true)
          ($_ (let* (((Marks $_i $n $_p $_z) (kernel:marks $a)) ((Marks $_j $m $_q $_w) (kernel:marks $b))
                     ($v (kernel:node (Local (kernel:larger $n $m) $d))))
                (kernel:apart (kernel:open $x (cons $v ())) (kernel:open $y (cons $v ()))))))))
      ; Two product types must agree on their domains. A separating
      ; observation there suffices. Comparing their dependent bodies
      ; still requires the common binder above.
      ((Pair (Pi $u $_x) (Pi $v $_y))
       (== (collapse (kernel:apart $u $v)) (cons true ())))
      ((Pair (Pi $_x $_y) $_) (kernel:not-product $b))
      ((Pair $_ (Pi $_x $_y)) (kernel:not-product $a))
      ($_ (let* (((Spine $f $xs) (kernel:spine $a)) ((Spine $g $ys) (kernel:spine $b))
                 ((Const $c $_ls) (kernel:form $f)) ((Const $d $_ms) (kernel:form $g))
                 (true (kernel:rigid-family $c)) (true (kernel:rigid-family $d)))
            (if (== $c $d)
                (let $_i (kernel:inductive $c) (kernel:apart-spines $f $xs $g $ys))
                true))))))

; This question compares types. A postulated family cannot reduce to a
; sort or to another rigid family. Require its actual assumption and
; exclude names with a primitive interpretation. At a shared postulate
; the separate index check still needs the actual domain and arguments.
(= (kernel:rigid-family $c)
   (case (collapse (kernel:inductive $c))
     (((cons $_family ()) true)
      (() (kernel:postulated $c)))))
(= (kernel:postulated $c)
   (kernel:fixed-head (kernel:only (collapse (match &kernel:assumptions (Assumption $c) $c)))))
(= (kernel:rigid-type $t)
   (let* (((Spine $h $_args) (kernel:spine $t)) ((Const $c $_ls) (kernel:form $h)))
     (kernel:rigid-family $c)))

; A type can wait for an argument even when its own universe is fixed
; by the product it came from. Sort l lives at successor l. Compare
; the two levels only when inversion exposes the other sort as well.
(= (kernel:apart-sort $l $t)
   (if (== (collapse (kernel:rigid-type $t)) (cons true ())) true
       (case (collapse (kernel:form (kernel:expose (kernel:required $t))))
         (((cons (Sort $m) ()) (== (kernel:same-level (Succ $l) $m) false))
          ($_ false)))))

(= (kernel:inductive-head $t)
   (let* (((Spine $h $args) (kernel:spine $t)) ((Const $c $_ls) (kernel:form $h))
          ((Inductive $_s (Says $_cs $np $ni $_nested $_rec $_flags) $_ctors) (kernel:inductive $c)))
     (== (size-atom $args) (+ $np $ni))))

(= (kernel:apart-spines $f $xs $g $ys)
   (if (== $f $g)
       (kernel:apart-args (kernel:required $f) (kernel:onto $xs ()) (kernel:onto $ys ())) false))
(= (kernel:apart-args $type $xs $ys)
   (case (Pair $xs $ys)
     (((Pair (cons $x $more) (cons $y $others))
       (let* (((Pi $a $b) (kernel:form $type)) ($next (kernel:open $b (cons $x ()))))
         (if (== (collapse (kernel:separate $a $x $y)) (cons true ())) true
             (if (== $next (kernel:open $b (cons $y ())))
                 (if (== (collapse (kernel:diagonal $next $a $x $y $more $others)) (cons true ())) true
                     (kernel:apart-args $next $more $others))
                 false))))
      ($_ false))))

; If two successive arguments coincide on one side at a common domain,
; their counterparts must agree even if the repeated argument is unknown.
(= (kernel:diagonal $next $a $x $y (cons $u $_xs) (cons $v $_ys))
   (let (Pi $a $_b) (kernel:form $next)
     (if (== $x $u) (kernel:separate $a $y $v)
         (if (== $y $v) (kernel:separate $a $x $u) false))))

; Distinct variables or inert constants can still be equal in Prop or
; by structure eta. A repeated node never witnesses a difference.
; Do this before expanding either side or descending under a binder.
(= (kernel:separate $a $x $y)
   (if (== $x $y) false (kernel:separate-at $a $x $y)))
(= (kernel:separate-at $a $x $y)
   (case (kernel:form (kernel:expose $a))
     (((Pi $domain $body)
       (let* (((Marks $_i $n $_p $_z) (kernel:marks $a)) ((Marks $_j $m $_q $_w) (kernel:marks $x))
              ((Marks $_h $k $_u $_v) (kernel:marks $y))
              ($z (kernel:node (Local (kernel:larger $n (kernel:larger $m $k)) $domain))))
         (kernel:separate (kernel:open $body (cons $z ()))
                          (kernel:expose (kernel:node (App $x $z)))
                          (kernel:expose (kernel:node (App $y $z))))))
      ($_ (kernel:separate-heads (kernel:observe $a) (kernel:observe $x) (kernel:observe $y))))))

(= (kernel:separate-heads $a $x $y)
   (case (collapse (kernel:separate-data $a $x $y))
     (((cons $v ()) $v)
      (() (if (== (collapse (kernel:proof-apart $a $x $y)) (cons true ())) true
              (if (== (collapse (kernel:elim-apart $a $x $y)) (cons true ())) true
                  (kernel:elim-apart $a $y $x)))))))

; Consider only an installed equation with one remaining constructor
; field. The part before that field must be exactly the supplied
; recursor spine, including every index. Inspect the right-hand side
; under a fresh local. No value is inferred for the proof or its field.
(= (kernel:possible-step $ni $a $e)
   (let* (((Marks 0 $n $_u false) (kernel:marks $e))
          ((Spine $h (cons $p $args)) (kernel:spine $e))
          ((Const $r $us) (kernel:form $h)) ((Pair $s "rec") (kernel:name-link $r))
          (true (case (kernel:form $p)
                  (((Local $_n $_d) true) ((Const $c $_ls) (kernel:postulated $c)))))
          ($type (kernel:required $p)) ((Spine $f $indices) (kernel:spine $type))
          ((Const $s $ls) (kernel:form $f)) ($ni (size-atom $indices))
          ((Sort $l) (kernel:form (kernel:required $type)))
          (true (kernel:proof-branch $s $ni $l)) ($k (kernel:only-constructor $s))
          ($a (kernel:expose (kernel:required $e)))
          ((Equation $_r $_k $ps $left $right $_t) (kernel:equation $r $k))
          (true (kernel:fit $ps $us)) ($op (Levels $ps $us)) ($xs (kernel:onto $args ()))
          ((Lam $d $lhs) (kernel:form (kernel:instantiate (kernel:image $op $left) $xs)))
          ((Lam $d $rhs) (kernel:form (kernel:instantiate (kernel:image $op $right) $xs)))
          ($g (kernel:node (Const $k $ls)))
          ($ctor (kernel:apply $g (cons (kernel:node (Bound 0)) $indices)))
          ($lhs (kernel:node (App (kernel:apply $h $args) $ctor)))
          ($z (kernel:node (Local $n $d))))
     (Possible $h $indices $n (kernel:expose (kernel:open $rhs (cons $z ()))))))

; The head of the result must be an assumed operation applied to
; the data index first. Keep its exact level instance and position.
; The remaining argument can depend on the unknown field.
(= (kernel:retained-index $a $v)
   (let* (((Spine $h ($_rest $i)) (kernel:spine $v))
          ((Const $c $_us) (kernel:form $h)) (true (kernel:postulated $c))
          ((Pi $u $b) (kernel:form (kernel:required $h)))
          ((Local $level $u) (kernel:form $i))
          ((Pi $_tail $a) (kernel:form (kernel:open $b (cons $i ()))))
          ((Const $d $_ls) (kernel:form $u)) (true (kernel:postulated $d))
          ((Sort $l) (kernel:form (kernel:required $u)))
          (true (kernel:no-higher (Succ Zero) $l)))
     (Retained $h $i $level)))

; For a waiting recursor, the sole method must retain its very
; index. Its counterpart may already have exposed that method.
(= (kernel:waiting-index $a $e)
   (case (kernel:form $e)
     (((Local $_i $a) Variable)
      ($_ (case (collapse (kernel:possible-step 1 $a $e))
            (((cons (Possible $r ($i) $_n $v) ())
              (let (Retained $h $i $level) (kernel:retained-index $a $v) (Indexed $r $h $level)))
             (() (let (Retained $h $_i $level) (kernel:retained-index $a $e) (Presented $h $level)))))))))

(= (kernel:proof-apart $a $x $y)
   (let* (((Const $c $_ls) (kernel:form $a)) (true (kernel:postulated $c))
          ((Sort $l) (kernel:form (kernel:required $a)))
          (true (kernel:no-higher (Succ Zero) $l)))
     (case (Pair (kernel:waiting-index $a $x) (kernel:waiting-index $a $y))
       (((Pair (Indexed $r $h $i) (Indexed $r $h $j)) (== (== $i $j) false))
        ((Pair (Indexed $_r $h $i) (Presented $h $j)) (== (== $i $j) false))
        ((Pair (Presented $h $i) (Indexed $_r $h $j)) (== (== $i $j) false))
        ((Pair Variable (Indexed $_r $_h $_i)) true)
        ((Pair (Indexed $_r $_h $_i) Variable) true)))))

(= (kernel:elim-apart $a $x $y)
   (case (kernel:form $x)
     (((Str $_codes) (kernel:data-vs-literal String $a $x $y))
      ((Bytes $_xs) (kernel:data-vs-literal ByteArray $a $x $y))
      ($_ (if (== (collapse (kernel:method-clash $a $x $y)) (cons true ())) true
              (kernel:eliminator-apart $a $x $y))))))

; For a proposition with no indices, inspect a possible branch only
; when its result is independent of the last field. Follow a projection
; or a data selector through that result using the receiving file's
; actual permissions and equations. Remaining stuck cannot give the
; opposite constructor either. These views never enter admission.
(= (kernel:independent-result $a $n $v)
   (let* (((Marks 0 $m $_u false) (kernel:marks $v)) (true (<= $m $n))
          ($a (kernel:expose (kernel:required $v))))
     $v))

(= (kernel:possible-result $a $e)
   (case (collapse (kernel:possible-step 0 $a (kernel:expose $e)))
     (((cons (Possible $_h () $n $v) ()) (kernel:independent-result $a $n $v))
      (() (let* (((App $f $x) (kernel:form $e))
                 ($t (kernel:expose (kernel:required $x))))
            (case (kernel:form $f)
              (((Proj $s $i)
                (let* (((Projection $l $a) (kernel:projection-domain $s $i $x))
                       (true (kernel:no-higher (Succ Zero) $l))
                       ((Structure $_ps $_c $_t $_np 0 $_nf $_l true) (kernel:structure $s))
                       ($y (kernel:possible-result $t $x)))
                  (kernel:projected-head $s $i $y)))
               ($_ (let* (((Cases $s $_ls $_ks) (kernel:branch-domain $t))
                          ((Spine $h $_args) (kernel:spine $f))
                          ((Const $r $_us) (kernel:form $h)) ($r (kernel:pair $s "rec"))
                          ($a (kernel:expose (kernel:required $e)))
                          ($y (kernel:possible-result $t $x)))
                     (kernel:observe-rule (kernel:node (App $f $y))))))))))))

(= (kernel:enum-member $a $e)
   (let* (((Cases $_s $ls $ks) (kernel:branch-domain $a))
          ((Const $k $ls) (kernel:form $e)) ($a (kernel:required $e))
          (true (kernel:some (Is $k) $ks)))
     $k))

(= (kernel:method-clash $a $x $y)
   (let* (($k (kernel:enum-member $a $y))
          ($j (kernel:enum-member $a (kernel:possible-result $a $x))))
     (== (== $j $k) false)))

; A literal and a constructor are distinct heads without eta.
; With eta, compare their first projections at the actual field type.
(= (kernel:data-vs-literal $name $a $x $y)
   (let* ((true (kernel:declares)) ($s (kernel:library $name))
          ((Const $s ()) (kernel:form $a))
          ((Structure () $ctor $t 0 0 $nf $l $eta) (kernel:structure $s))
          (true (kernel:no-higher (Succ Zero) $l))
          ((Spine $h $args) (kernel:spine $y)) ((Const $ctor ()) (kernel:form $h))
          (true (== $nf (size-atom $args))))
     (if $eta
         (let (Pi $field $_rest) (kernel:form $t)
           (kernel:separate $field (kernel:literal-view $s 0 $x) (kernel:projected-head $s 0 $y)))
         true)))

(= (kernel:eliminator-apart $a $x $y)
   (let (App $f $z) (kernel:form $x)
     (case (kernel:form $f)
       (((Proj $_s $_i)
         (let* (($a (kernel:local-projection $x)) ($a (kernel:required $y))
                ((Sort $m) (kernel:form (kernel:required $a)))
                (true (kernel:no-higher (Succ Zero) $m)) (true (kernel:rigid-data $a)))
           (case (kernel:form $y)
             (((Local $_n $_t) true) ((Const $postulate $_us) (kernel:postulated $postulate))))))
        ($_ (case (kernel:form $z)
              (((Bytes $_xs) (kernel:literal-elim ByteArray $f $a $y))
               ((Str $_codes) (kernel:literal-elim String $f $a $y))
               ($_ (kernel:branches $a $f $z $y)))))))))

; A literal in the newer edition supplies its projections. Turning
; it into a constructor for an eliminator additionally requires eta.
; Without it the saturated eliminator and its fields stay neutral.
(= (kernel:literal-elim $name $f $a $y)
   (let* ((true (kernel:declares)) ($s (kernel:library $name))
          ((Structure () $_k $_t 0 0 $_nf $_l false) (kernel:structure $s))
          ((Spine $h $rev) (kernel:spine $f)) ((Const $r $ls) (kernel:form $h))
          ($r (kernel:pair $s "rec")) ((Constant $_r $ps $type) (kernel:constant $r))
          (true (kernel:fit $ps $ls)) ((End $n $_) (kernel:end $type 0))
          ($n (+ 1 (size-atom $rev))))
     (kernel:visible-data $a $y)))

; The result can itself admit eta. Project until a constructor at a
; data type without eta is exposed. A proof or empty record cannot
; distinguish the result from a neutral.
(= (kernel:visible-data $a $y)
   (let* (((Sort $l) (kernel:form (kernel:required $a)))
          (true (kernel:no-higher (Succ Zero) $l)))
     (if (kernel:without-eta $a)
         (let* (((Spine $h $_es) (kernel:spine $a)) ((Const $s $ls) (kernel:form $h))
                ((Inductive $_s $_info $ks) (kernel:inductive $s))
                ((Spine $k $_args) (kernel:spine $y)) ((Const $ctor $ls) (kernel:form $k)))
           (kernel:some (Is $ctor) $ks))
         (let* (((Telescope $s $_nf $fields) (kernel:eta-fields $a))
                ((Pi $first $_rest) (kernel:form $fields))
                ($v (case (kernel:form $y)
                      (((Bytes $xs) (let (ByteLibrary $_k $a) (kernel:byte-library) (kernel:byte-data $xs)))
                       ($_ (kernel:observe-head (kernel:do (FieldOf $s $y) 0)))))))
           (kernel:visible-data $first $v)))))

; A case split on a finite enumeration with constant motive either
; remains stuck or returns one of its branches. Require a constructor
; of that same data type on the other side. Check each potential
; reduction against the equations of the admitted recursor.
(= (kernel:branch-domain $a)
   (let* (((Const $s $ls) (kernel:form $a)) ((Sort $l) (kernel:form (kernel:required $a)))
          (true (kernel:no-higher (Succ Zero) $l)) (true (kernel:without-eta $a))
          ($ks (kernel:enumerated $s)))
     (Cases $s $ls $ks)))
(= (kernel:branches $a $f $z $y)
   (let* (((Cases $s $ls $ks) (kernel:branch-domain $a))
          ((Const $k $ls) (kernel:form $y)) (true (kernel:some (Is $k) $ks))
          ($a (kernel:required $z))
          ((Spine $h $rev) (kernel:spine $f)) ((Const $r $_us) (kernel:form $h))
          ($r (kernel:pair $s "rec")) ((cons $motive $cases) (kernel:onto $rev ()))
          ((Lam $a $a) (kernel:form $motive)))
     (kernel:every (Excludes $a $ls $f $y) (kernel:pairs $ks $cases))))

(= (kernel:do (Excludes $a $ls $f $y) (Pair $k $case))
   (let* (($c (kernel:node (Const $k $ls))) ($a (kernel:required $c))
          ($case (kernel:observe-rule (kernel:node (App $f $c)))))
     (kernel:separate-data $a (kernel:observe $case) $y)))

(= (kernel:separate-data $a $x $y)
   (let (Sort $l) (kernel:form (kernel:required $a))
     (case (Triple (kernel:form $a) (kernel:form $x) (kernel:form $y))
       ; A pair of local variables at an abstract type would have to
       ; agree for every universe substitution. One data instance suffices.
       (((Triple (Local $_v $_t) (Local $i $a) (Local $j $a))
         (if (== $i $j) false (== (kernel:same-level $l Zero) false)))
        ((Triple (Sort $_u) $_x $_y) (kernel:apart $x $y))
        ((Triple $_a (Nat $n) (Nat $m))
         (let* ((true (kernel:numbers)) ($a (kernel:meaning () Nat))) (== (== $n $m) false)))
        ($_ (let* ((true (kernel:no-higher (Succ Zero) $l))
                   ((Spine $f $xs) (kernel:spine (kernel:constructor-form $x)))
                   ((Spine $g $ys) (kernel:spine (kernel:constructor-form $y)))
                   ($i (kernel:inert (kernel:form $f) $xs)) ($j (kernel:inert (kernel:form $g) $ys)))
              (if (kernel:rigid-data $a)
                  (if (== $i $j) (kernel:apart-spines $f $xs $g $ys) true)
                  (if (== (collapse (kernel:blocked-record $a $f $xs $g $ys)) (cons true ())) true
                      (kernel:observe-field $a $i $f $xs $j $g $ys)))))))))

; A case split stuck on a local of a finite enumeration retains its
; branches. For a common record result, require the same instantiated
; motive application and a field path to observable data. Inspect each
; method only at a shared domain of the actual recursor.
(= (kernel:blocked-record $a $f $xs $g $ys)
   (let* (($t (kernel:blocked-result $f $xs)) ($t (kernel:blocked-result $g $ys))
          ($a (kernel:expose $t)) (true (kernel:record-observation () $a Both)))
     (kernel:apart-spines $f $xs $g $ys)))

(= (kernel:blocked-result $f $xs)
   (let* (((Const $r $_ls) (kernel:form $f))
          (true (kernel:enumeration $r)) (true (kernel:neutral-major $r $xs)))
     (kernel:required (kernel:apply $f $xs))))

; For this comparison both heads are inert and the type is known
; to be data. If it has no inductive declaration, an actual rigid
; assumption at its head also excludes structure eta.
(= (kernel:rigid-data $a)
   (case (collapse (kernel:without-eta $a))
     (((cons $answer ()) $answer)
      (() (let* (((Spine $h $_args) (kernel:spine $a)) ((Const $c $_us) (kernel:form $h)))
            (kernel:postulated $c))))))

; Structure eta permits comparison by observation. Only a field whose
; type excludes both proof irrelevance and eta can separate neutrals.
(= (kernel:observe-field $a $i $f $xs $j $g $ys)
   (let* (((Spine $h $params) (kernel:spine $a)) ((Const $s $ls) (kernel:form $h))
          ((Structure $_ps $ctor $_t $np 0 $nf $_l true) (kernel:structure $s))
          ($a (kernel:required (kernel:apply $f $xs))) ($a (kernel:required (kernel:apply $g $ys))))
     (if (== $i $j)
         (case $i
           (((Symbol $ctor) (kernel:apart-spines $f $xs $g $ys))
            ((Variable $_v) (if (kernel:record-observation () $a Both)
                                (kernel:apart-spines $f $xs $g $ys) false))
            ($_ false)))
         (case (Pair $i $j)
           (((Pair (Variable $_n) (Variable $_m)) (kernel:record-observation () $a Both))
            ((Pair (Symbol $_c) (Variable $_n))
             (kernel:observe-constructor $a (Const $ctor $ls) $params $np $nf $f $xs))
            ((Pair (Variable $_n) (Symbol $_c))
             (kernel:observe-constructor $a (Const $ctor $ls) $params $np $nf $g $ys))
            ($_ false))))))

(= (kernel:observe-constructor $a $head $params $np $nf $f $xs)
   (let* (($head (kernel:form $f)) ($params (kernel:params-in $xs $np $nf)))
     (kernel:record-observation () $a (FieldsOf $xs))))

; A record can contain other records and functions. Find a path through
; actual projections and applications to a data type without eta. Only
; independently typed fields are considered. For a constructor against a
; neutral require an actual variable or a numeral at the field type.
(= (kernel:record-observation $seen $a $mode)
   (let* ((false (kernel:some (Is $a) $seen))
          ((Telescope $_s $nf $fields) (kernel:eta-fields $a)))
     (kernel:observe-domains (cons $a $seen) $fields $nf $mode)))

; Literal and neutral observations of records use the same instantiated
; telescope. Only parameter arguments are substituted. Fields remain bound.
(= (kernel:eta-fields $a)
   (let (FamilyFields $s $_l 0 $nf true $params $p) (kernel:telescope $a)
     (Telescope $s $nf (kernel:open $p $params))))

(= (kernel:observe-domains $seen $p $nf $mode)
   (if (== $nf 0) false
       (let (Pi $field $body) (kernel:form $p)
         (if (== (collapse (kernel:observe-domain $seen $field $nf $mode)) (cons true ())) true
             (kernel:observe-domains $seen $body (- $nf 1) $mode)))))

(= (kernel:observe-domain $seen $field $nf $mode)
   (let* (((Marks 0 $_n $_p $_lets) (kernel:marks $field))
          (true (case $mode ((Both true) ((FieldsOf $xs) (kernel:visible-field $field $xs $nf))))))
     (kernel:exposes-data $seen $field)))

(= (kernel:exposes-data $seen $field)
   (let $a (kernel:observe $field)
     (case (kernel:form $a)
       (((Sort $_u) true)
        ((Pi $domain $codomain)
         (let* (((Marks $_b $n $_p $_v) (kernel:marks $a)) ($x (kernel:node (Local $n $domain))))
           (kernel:exposes-data $seen (kernel:open $codomain (cons $x ())))))
        ($_ (let* (((Sort $m) (kernel:form (kernel:required $a)))
                   (true (kernel:no-higher (Succ Zero) $m)))
              (if (kernel:without-eta $a) true (kernel:record-observation $seen $a Both))))))))

(= (kernel:visible-field $field $xs $nf)
   (case (kernel:form (index-atom $xs (- $nf 1)))
     (((Local $_n $field) true)
      ((Nat $n) (let* (($field (kernel:meaning () Nat)) ($_nat (kernel:numeral-form $n))) true)))))

(= (kernel:without-eta $a)
   (let (Spine $h $_args) (kernel:spine $a)
     (case (kernel:form $h)
       (((Local $_n $_t) true)
        ((Const $c $_ls)
         (if (== $c (kernel:library Quot)) (kernel:do Installed Quotient)
             (let (Inductive $_c (Says $_cs $_np $ni $_nested $rec $info) $ks) (kernel:inductive $c)
               (if (== (size-atom $ks) 1)
                   (case $info
                     (((Features $_imp $_k $_proj $eta $_large) (== $eta false))
                      ($_ (== (kernel:projection $info $rec $ni) false))))
                   true))))))))

; A host may interpret a primitive on literals even at an opaque name.
; In those namespaces require actual constructor membership as well as
; the absence of an equation before using rigidity.
(= (kernel:fixed-head $c)
   (if (== (collapse (match &kernel:equations (Equation $c $_at $_ps $_l $_r $_t) Seen)) ())
       (if (== $c 0) true
           (let (Pair $parent $_part) (kernel:name-link $c)
             (if (kernel:either (== $parent (kernel:library Nat)) (== $parent (kernel:library ByteArray)))
                 (case (collapse (kernel:inductive $parent))
                   (((cons (Inductive $_p $_info $ks) ()) (kernel:some (Is $c) $ks)) ($_ false)))
                 true)))
       false))
(= (kernel:inert $head $args)
   (case $head
     (((Local $n $_a) (Variable $n))
      ((Const $c $_ls)
       (if (kernel:fixed-head $c)
           (Symbol $c)
           (if (== (collapse (kernel:blocked-cast $c $args)) (cons true ())) (Symbol $c)
               (let true (kernel:neutral-major $c $args) (Symbol $c))))))))

; A proof of equality can be opaque or obtained through an axiom.
; If the endpoints are apart, neither a constructor step nor K can
; turn the eliminator into its reflexivity case.
(= (kernel:blocked-cast $c (cons $_proof (cons $y (cons $_base (cons $_m (cons $x (cons $a ())))))))
   (let true (kernel:equality-eliminator $c)
     (kernel:separate $a $x $y)))

; A proof variable can agree with a constructor by proof irrelevance.
; Lack of projection or K alone cannot make its eliminator rigid.
; These tests identify a possible single branch for inspection.
(= (kernel:proof-branch $s $ni $l)
   (let* ((true (kernel:same-level $l Zero))
          ((Inductive $_s (Says ($s) 0 $ni 0 true $info) (cons $ctor ())) (kernel:inductive $s))
          ((Constant $_k $_ps $t) (kernel:constant $ctor))
          ((End $n $_end) (kernel:end $t 0)))
     (kernel:no-rebuild $info 0 $n)))

(= (kernel:no-rebuild $info $params $arity)
   (if (< $params $arity)
       (case $info
         (((Features $_imp $k $proj $eta $_large) (if $k false (if $proj false (== $eta false))))
          ($_ true)))
       false))

; If an inner proof elimination stays stuck, an outer data selector
; must wait too. It also waits if every possible step of the inner
; expression leaves the same data variable. Neither case makes the
; proof itself rigid.
(= (kernel:frozen-type $c $x)
   (case (kernel:form $x)
     (((Local $_n $t) $t)
      ((App $_f $_p)
       (let* (((Pair $s "rec") (kernel:name-link $c))
              ($t (kernel:expose (kernel:required $x)))
              ((Cases $s $_ls $_ks) (kernel:branch-domain $t))
              ((Local $_n $t) (kernel:form (kernel:possible-result $t $x))))
         $t)))))

; A fully applied eliminator stays neutral on this major.
(= (kernel:neutral-major $c (cons $x $more))
   (let* (($type (kernel:frozen-type $c $x)) ((Spine $h $_args) (kernel:spine $type))
          ((Const $s $_ls) (kernel:form $h)) ((Sort $l) (kernel:form (kernel:required $type)))
          (true (kernel:no-higher (Succ Zero) $l)) (true (kernel:without-eta $type))
          ((Constant $_c $_ps $t) (kernel:constant $c)) ((End $n $_end) (kernel:end $t 0))
          ($n (+ 1 (size-atom $more))))
     (if (== $s (kernel:library Quot)) (== $c (kernel:library Quot.lift))
         (== $c (kernel:pair $s "rec")))))

; A projection names the family of the major premise. On historical
; releases a projection refutation uses a receiver that is always a proof.
; A universe parameter alone does not force the field to be a proof.
; A receiver may be introduced at an alias for a proposition. Read
; the declared sort of that alias before exposing it at a projection.
; Substitution can change what a family computed to at its declaration.
(= (kernel:field-clash $s $i $x $t)
   (if (== (collapse (kernel:proof-to-data $x $t)) (cons true ())) true
       (kernel:family-clash $s $i $x $t)))

(= (kernel:proof-to-data $x $t)
   (let* ((false (kernel:declares)) ((Local $_n $a) (kernel:form $x))
          ((Sort $l) (kernel:form (kernel:required $a))) (true (kernel:same-level $l Zero))
          ((Sort $m) (kernel:form (kernel:required $t))))
     (kernel:no-higher (Succ Zero) $m)))

(= (kernel:family-clash $s $i $x $t)
   (let* (($a (kernel:required $x)) ((Spine $h $_es) (kernel:spine $a))
          ((Const $c $_us) (kernel:form $h)) ($_family (kernel:inductive $c)))
     (if (== $s $c)
         (if (kernel:declares) false
             (let (FamilyFields $_s $l $_ni $_nf $_eta $params $p) (kernel:telescope $a)
               (if (== (kernel:same-level $l Zero) false) false
                   (if (kernel:dependent-data $c $x $i 0 $p $params) true
                       (let (Sort $m) (kernel:form (kernel:required $t)) (== (kernel:same-level $m Zero) false))))))
         true)))

(= (kernel:dependent-data $c $x $i $g $p $es)
   (if (== $i $g) false
       (let* (((Pi $a $b) (kernel:form $p)) ($d (kernel:open $a $es))
              ($more (cons (kernel:do (FieldOf $c $x) $g) $es)))
         (if (if (kernel:depends $b $es)
                 (case (collapse (kernel:form (kernel:required $d)))
                   (((cons (Sort $m) ()) (== (kernel:same-level $m Zero) false)) ($_ false)))
                 false)
             true (kernel:dependent-data $c $x $i (+ $g 1) $b $more)))))

(= (kernel:ask $goal) (let $_ (change-state! &kernel:asked $goal) $goal))

(= (kernel:answer (Step $step) $policy)
   (case $policy
     (((ByRelease $_p)
       (case (collapse (kernel:operation-limit $step))
         (((cons $why ()) (Restricted $why))
          (() (kernel:admit-line $step)))))
      ($_ (kernel:admit-line $step)))))

(= (kernel:admit-line $step)
   (let* (((Proved $s $a $b $t) (kernel:derive $step)) ($i (kernel:next-line))
          ($_line (add-atom &kernel:lines (Line $i $s $a $b $t))))
     $i))

; The published 64-bit releases bound a scalar by one word and
; large naturals by whole limbs. Use the default 128 MiB limit
; before admitting a primitive power or left shift. This restriction
; does not decide the truth of the pending declaration.
(= (kernel:release-bytes $m)
   (if (== $m 0) 8 (* 8 (integer:shift-right (+ 63 (integer:bit-length $m)) 6))))

(= (kernel:operation-limit $step)
   (case $step
     (((Compute $i $ns) (kernel:count-limit $i $ns))
      ((ComputeFrom $i $operands) (kernel:count-limit $i (kernel:each Operand $operands))))))

; The count comes first in a Compute message.
(= (kernel:count-limit $i (cons $n (cons $m ())))
   (let* (((Licence $_i $name $_f $_env) (kernel:licence $i))
          (true (kernel:do Natural $n)) (true (kernel:do Natural $m)))
     (case $name
       ((pow (if (< 4294967295 $n) PowerCount
                 (let* ((true (< 1 $m)) (true (< 134217728 (* $n (kernel:release-bytes $m)))))
                   PowerSize)))
        (shiftLeft
         (let* ((false (== $m 0))
                (true (< 134217728 (+ (kernel:release-bytes $m) (+ 1 (integer:shift-right $n 3))))))
           ShiftSize))))))

(= (kernel:next-line)
   (let* (($i (get-state &kernel:line)) ($after (+ $i 1))
          ($_ (change-state! &kernel:line $after)))
     $i))

(= (kernel:answer (Types $is) $_policy) (kernel:ask (kernel:block (get-state &kernel:asked) $is)))
(= (kernel:answer (Fields $ctors $containers) $_policy)
   (kernel:ask (kernel:generated (get-state &kernel:asked) $ctors $containers)))
(= (kernel:answer End $_policy)
   (let Nothing (get-state &kernel:asked)
     (Assuming (collapse (match &kernel:assumptions (Assumption $c) $c)))))
; Check formation and the reserved statements before a policy can
; decline the axiom. An excluded name is never installed. The facts
; for an admitted standard axiom contain just its checked constant.
(= (kernel:answer (Proof $i $j $ks) $policy)
   (let* (($goal (get-state &kernel:asked)) ($facts (kernel:facts $goal $i $j $ks))
          (false (kernel:some Reserved (kernel:declared $facts))))
     (case (kernel:permission $policy $goal $facts)
       ((Allow (let* (($_facts (kernel:declare $facts))
                      ($_seal (kernel:remember-opaque (kernel:admission-policy $policy) $goal))
                      ($_ (kernel:ask Nothing))) Accepted))
        ((Barred $c) (Barred $c))
        ((Restricted $why) (Restricted $why))))))

; The caller can request a declaration-only interpretation of opaque
; operations independently of its axiom policy. This is a fact of the
; receiving file, recorded only after the actual value has been checked.
(= (kernel:admission-policy $policy)
   (case $policy (((ByRelease $p) $p) ($_ $policy))))

(= (kernel:axiom-policy $policy)
   (case (kernel:admission-policy $policy) (((OpaqueByDeclaration $p) $p) ($base $base))))

(= (kernel:remember-opaque $policy $goal)
   (case (Pair $policy $goal)
     (((Pair (OpaqueByDeclaration $_policy) (Value "opaque" (Constant $c () $type) $_value $_claims))
       (add-atom &kernel:file (At "opaque" $c $type)))
      ($_ true))))

(= (kernel:permission $policy $goal $facts)
   (case $goal
     (((Axiom (Constant $c $_ps $_t) $_claims)
       (case (kernel:axiom-policy $policy)
         (("open" Allow)
          ("sealed" (Barred $c))
          ("standard" (case $facts
                        (((cons $_constant ()) Allow)
                         ((cons $_constant (cons (Assumption $c) ())) (Barred $c))))))))
      ($_ (case (collapse (kernel:release-observation $policy $goal))
            (((cons $why ()) (Restricted $why)) (() Allow)))))))

; Inspect only a submitted reflexivity proof, after its full typed
; derivation has been checked. The historical procedure may miss a
; conversion built using congruence and proof irrelevance.
(= (kernel:release-observation (ByRelease $_policy)
     (Value $_kind (Constant $c $_params $t) $v $_claims))
   (let $raw (case (collapse (kernel:at "before-lets" $c))
               ((() $t) ((cons $r ()) $r)))
     (kernel:release-body 0 $t $v $raw)))

(= (kernel:release-body $n $t $v $raw)
   (case (kernel:form $t)
     (((Pi $domain $codomain)
       (let* (((Lam $domain $body) (kernel:form $v)) ((Pi $_a $rest) (kernel:form $raw))
              ($x (kernel:node (Local $n $domain))))
         (kernel:release-body (+ $n 1) (kernel:open $codomain (cons $x ())) (kernel:open $body (cons $x ())) $rest)))
      ($_ (let* (((Endpoints $a $x $y) (kernel:equality-claim $t $v))
                 ((Spine $_eq (cons $right (cons $left $_args))) (kernel:spine $raw)))
            (case (collapse (kernel:release-contrast $a $x $y $left $right))
              (((cons $why ()) $why)
               (() (kernel:release-contrast $a $y $x $right $left)))))))))

(= (kernel:release-contrast $a $x $y $raw $other)
   (if (== (collapse (kernel:partial-function $a $x $y)) (cons true ())) PartialConstructor
       (let* (($u (kernel:release-call $x))
              ($source (if (== $u $x) $raw (kernel:expose $raw)))
              ($v (case (collapse (kernel:direct-answer $u $y $other))
                    (((cons $result ()) $result) (() $y))))
              (true (kernel:proof-major $a $u $v $source)))
         ProofMajor)))

; At a common recursor prefix a written constructor on the other
; side can expose its answer. A shared definition wrapping the two
; calls permits comparison by congruence before either call unfolds.
(= (kernel:direct-answer $x $y $raw)
   (let* (((App $f $_major) (kernel:form $x)) ((App $f $z) (kernel:form $y))
          ((Spine $h $_args) (kernel:spine $f)) ((Const $c $_us) (kernel:form $h))
          ((Spine $head $_zs) (kernel:spine $z)) ((Const $k $_levels) (kernel:form $head))
          ((App $_f $original) (kernel:form $raw)) ((Spine $before $_es) (kernel:spine $original))
          ((Const $k $_ls) (kernel:form $before)) ($_rule (kernel:equation $c $k)))
     (kernel:expose (kernel:observe-rule $y))))

; Historical constructor eta did not compare a variable of function
; type to a partially applied constructor. Both operands must have
; precisely the same product type into the installed eta structure.
(= (kernel:partial-function $a $x $y)
   (let* ((Historical (kernel:revision)) ((Local $_n $a) (kernel:form $x))
          ((Pi $_d $r) (kernel:form $a)) ((Telescope $s $_nf $_fields) (kernel:eta-fields $r))
          ((Spine $h $_args) (kernel:spine $y)) ((Const $k $_levels) (kernel:form $h))
          ($k (kernel:only-constructor $s)))
     (== (kernel:required $y) $a)))

; A quotient equation can expose an eliminator at a proof carried
; inside the class. Follow only the admitted equation at the actual
; payload. A function ignoring its input has no such obstruction.
(= (kernel:release-call $e)
   (let* (((Spine $f $_es) (kernel:spine $e)) ((Const $c $_us) (kernel:form $f)))
     (if (== $c (kernel:library Quot.lift)) (kernel:observe-rule $e) (kernel:expose $e))))

; A nonempty constructor cannot use K. The old procedure unfolds a
; proof major but cannot rebuild a neutral record of proofs. The
; intermediate procedure uses record eta and leaves proof majors as
; written. This observation concerns direct recursor versus constructor.
(= (kernel:proof-major $a $x $y $raw)
   (let* ((true (kernel:without-eta $a)) (true (kernel:visible-data $a (kernel:constructor-form $y)))
          ((Spine $h $rev) (kernel:spine $x)) ((Const $c $_us) (kernel:form $h))
          ((Pair $s "rec") (kernel:name-link $c))
          ((Inductive $_s (Says $_cs $np $ni $_nested $rec $_info) (cons $ctor ())) (kernel:inductive $s))
          ((Constant $_ctor $_params $ct) (kernel:constant $ctor)) ((End $n $_tail) (kernel:end $ct 0))
          (true (< $np $n)) ($major (kernel:declared-major $c $rev))
          ($at (kernel:stalled-type $major)) ((Spine $family $_args) (kernel:spine $at))
          ((Const $s $_levels) (kernel:form $family)) ((Sort $l) (kernel:form (kernel:required $at)))
          (true (kernel:same-level $l Zero)) ((Spine $f $_es) (kernel:spine $major)))
     (case (kernel:revision)
       ((Historical
         (case (kernel:form $f)
           (((Const $ctor $_ls) false) ((Local $_n $_t) true) ((Const $k $_u) (kernel:fixed-head $k)))))
        (Intermediate
         (if (if $rec true (< 0 $ni))
             (case (kernel:form $f)
               (((Const $ctor $_ls) (kernel:written-let $c $raw))
                ($_ true))) false))))))

(= (kernel:written-let $c $raw)
   (let* (((Spine $h $rev) (kernel:spine $raw)) ((Const $c $_ls) (kernel:form $h))
          ((Let $_t $_body) (kernel:form (kernel:declared-major $c $rev))))
     true))

; Two distinct inductive types cannot be convertible. Require the exact
; term, its forced type and a closed equation from that type to one head,
; and a closed equation from the declared type to the other. The pending
; declaration is left untouched in both forms of refutation.
(= (kernel:answer (Apart $left $right) $_policy)
   (case (Pair $left $right)
     (((Pair (ResultType $i $j) (ClaimedType $k))
       (let* (((Value $_kind (Constant $_name $_ps $type) $v $_claims) (get-state &kernel:asked))
              ((Proved () $v $_v $u) (kernel:line $i)) ($u (kernel:required $v))
              ((Proved () $u $a $s) (kernel:line $j)) ((Sort $_l) (kernel:form $s))
              ((Proved () $type $b $p) (kernel:line $k)) ((Sort $_m) (kernel:form $p))
              ((Const $c $_ls) (kernel:form $a)) ((Const $d $_ms) (kernel:form $b))
              ($_c (kernel:inductive $c)) ($_d (kernel:inductive $d)) (false (== $c $d)))
         Refuted))
      ((Pair (Domain $vars $path $i $j) (Operand $p $q))
       (let* (((Value $_kind $_constant $v $_claims) (get-state &kernel:asked))
              ($xs (kernel:each LeftOf $vars)) ($scope (kernel:scope $xs))
              ((Outside $_n ()) (kernel:leave $xs 0 (kernel:rest $vars $scope)))
              ((Instance $body ()) (kernel:instance Lam $xs $v))
              ((App $f $x) (kernel:occurrence $body $path))
              ((Proved $s $f $_g $t) (kernel:line $i)) ((Pi $a $_b) (kernel:form $t))
              ((Proved $u $x $_y $d) (kernel:line $p))
              (true (kernel:within (kernel:join $s $u) $scope))
              ($c (kernel:family-observed $scope $a $j))
              ($e (kernel:family-observed $scope $d $q)) (false (== $c $e)))
         Refuted))
      ; Compare the domain of the returned hypothesis with the requested
      ; codomain at precisely the same typed arguments.
      ((Pair (Fiber $inputs $i) (Fiber $inputs $j))
       (let* (((Value $_kind (Constant $_name $_ps $type) $v $_claims) (get-state &kernel:asked))
              ((At $t $proof) (kernel:at-inputs $inputs $type $v))
              ((Pi $u $w) (kernel:form $t)) ((Lam $u $body) (kernel:form $proof))
              ((Bound 0) (kernel:form $body))
              ($p (kernel:observed-type () $u $i))
              ($q (kernel:observed-type () $w $j))
              (true (kernel:apart $p $q)))
         Refuted))
      ((Pair (AtInputs $inputs $i) (AtInputs $inputs $j))
       (let* (((Value $_kind (Constant $_name $_ps $type) $v $_claims) (get-state &kernel:asked))
              ((At $t $proof) (kernel:at-inputs $inputs $type $v))
              ((Endpoints $a $x $y) (kernel:equality-claim $t $proof))
              ((Proved () $x $u $a) (kernel:line $i))
              ((Proved () $y $w $a) (kernel:line $j))
              (true (kernel:observed-data $a $u $w)))
         Refuted))
      ((Pair (At $vars $i $j) (At $vars $k $l))
       (let* (((Value $_kind (Constant $_name $_ps $type) $v $_claims) (get-state &kernel:asked))
              ($xs (kernel:each LeftOf $vars)) ($scope (kernel:scope $xs))
              ((Outside $_n ()) (kernel:leave $xs 0 (kernel:rest $vars $scope)))
              ((Instance $body ()) (kernel:instance Pi $xs $type))
              ((Instance $term ()) (kernel:instance Lam $xs $v))
              ((Endpoints $a $x $y) (kernel:reflexive-claim $body $term))
              ($a (kernel:meaning () Nat))
              ((Observed $p $u) (kernel:applied-projection $scope $a $x $i $j))
              ((Observed $q $w) (kernel:applied-projection $scope $a $y $k $l))
              (true (if (== $p $q) (kernel:separate $a $u $w) true)))
         Refuted))
      ((Pair (Product $part $license $i $j $k) (Endpoint $l $m))
       (kernel:point-gap $part $m (Multiple $license $i $j $k) (Exact $l)))
      ((Pair (ExactAt $part $i) (Endpoint $other $m))
       (kernel:point-gap $part $m (Exact $i) $other))
      ($_ (kernel:apart-numbers $left $right)))))

; The argument of a theorem need not be the point of its conclusion.
; Require the closed typing of the actual proof and the result forced
; by its declaration. Both indices must be the same at precisely the
; requested family, universe and carrier.
(= (kernel:claimed-point $t $v $part)
   (case $part
     (((From $tag $i)
       (let* (((EqualityAt $_eq $_l $h $a $x $y) (kernel:equality-statement $t))
              ((Proved () $v $_v $d) (kernel:line $i)) ($d (kernel:required $v))
              ((Spine $h (cons $r (cons $r (cons $a ())))) (kernel:spine $d)))
         (ClaimedAt $tag $a $x $y $r)))
      ($_ (let* (((Reflexivity $a $x $y $r) (kernel:reflexivity $t $v))
                 (false (== $x $r)) (false (== $y $r)))
            (ClaimedAt $part $a $x $y $r))))))

; At a third reflexivity point all three terms must agree. Keep the
; unused term's typing even when only two observations separate them.
(= (kernel:point-gap $part $m $left $right)
   (let* (((Value "thm" (Constant $_name () $t) $v ()) (get-state &kernel:asked))
          (true (kernel:numbers)) ((ClaimedAt $tag $a $x $y $r) (kernel:claimed-point $t $v $part))
          ($a (kernel:meaning () Nat))
          ((Triple $p $q $other)
           (case $tag
             ((Witness (Triple $r $y $x))
              (Statement (Triple $x $y $r))
              (Other (Triple $x $r $y)))))
          ((Proved () $other $_other $a) (kernel:line $m))
          (true (kernel:number-gap $a $p $q $left $right)))
     Refuted))

; A natural product is zero or at least its first factor. The licence
; contains both multiplication and addition laws. The closed equation
; for this endpoint must actually expose the licensed product, with
; typed operands. The second operand does not need a numerical value.
(= (kernel:factor $a $term $license $i $j $k)
   (let* (((Licence $_id mul Nat.mul $_env) (kernel:licence $license))
          ((Proved () $term $product $a) (kernel:line $i))
          ((App $f $v) (kernel:form $product)) ((App $head $u) (kernel:form $f))
          ($head (kernel:meaning () Nat.mul))
          ((Measured $u $n) (kernel:measurement $a $j))
          ((Proved () $v $_v $a) (kernel:line $k)))
     $n))

; Both endpoints here have closed equations at the same type.
; An eliminator or projection stuck on a rigid data value cannot
; agree with a nullary constructor of a non-eta enumeration.
(= (kernel:observed-data $a $x $y)
   (if (== (collapse (kernel:separate-data $a $x $y)) (cons true ())) true
       (if (== (collapse (kernel:stalled-data $a $x $y)) (cons true ())) true
           (kernel:stalled-data $a $y $x))))

(= (kernel:stalled-data $a $x $y)
   (let $_checked (kernel:enum-member $a $y) (kernel:stalled $x)))

; Inspect only the designated major. The result of that observation
; may itself be applied to further arguments.
(= (kernel:declared-major $c $rev)
   (let* (((Constant $_c $_params $t) (kernel:constant $c)) ((End $n $_tail) (kernel:end $t 0))
          ($pos (kernel:reverse-slot (- $n 1) (size-atom $rev))))
     (index-atom $rev $pos)))

(= (kernel:stalled $e)
   (let (Spine $h $rev) (kernel:spine $e)
     (case (kernel:form $h)
       (((Const $c $_us)
         (let $x (kernel:declared-major $c $rev)
           (if (== $c (kernel:library Quot.lift))
               (let true (kernel:do Installed Quotient)
                 (kernel:stalled-on (kernel:library Quot) (cons (kernel:library Quot.mk) ()) $x))
               (let* (((Pair $s "rec") (kernel:name-link $c))
                      ((Inductive $_s $_info $ks) (kernel:inductive $s))
                      (true (> (size-atom $ks) 1)))
                 (kernel:stalled-on $s $ks $x)))))
        ((Proj $s $field)
         (let* (((Structure $_ps $ctor $_ct $_np $_ni $nf $_l $_eta) (kernel:structure $s))
                ($_slot (kernel:reverse-slot $field $nf))
                ($pos (kernel:reverse-slot 0 (size-atom $rev))))
           (kernel:stalled-on $s (cons $ctor ()) (index-atom $rev $pos))))))))

; A projected function may have a product hidden under its
; instantiated motive. Invert just this application of a typed term.
(= (kernel:stalled-type $e)
   (case (collapse (kernel:required $e))
     (((cons $a ()) (kernel:expose $a))
      (() (let* (((App $f $x) (kernel:form $e))
                 ((Pi $_a $b) (kernel:form (kernel:expose (kernel:required $f)))))
            (kernel:expose (kernel:open $b (cons $x ()))))))))

(= (kernel:stalled-on $s $ks $x)
   (let* (($type (kernel:stalled-type $x)) ((Spine $owner $_args) (kernel:spine $type))
          ((Const $s $_levels) (kernel:form $owner))
          ((Sort $l) (kernel:form (kernel:required $type)))
          (true (kernel:no-higher (Succ Zero) $l))
          ((Spine $head $_operands) (kernel:spine $x)))
     (case (kernel:form $head)
       (((Const $c $_us)
         (if (kernel:fixed-head $c) (== (kernel:some (Is $c) $ks) false) (kernel:stalled $x)))
        ((Proj $_owner $_field) (kernel:stalled $x))))))

; If an abstraction proved the requested product, it would do so at
; every typed input. Open the two original bodies at the same closed
; argument. The next domain may depend on all preceding arguments.
(= (kernel:at-inputs $inputs $type $v)
   (case $inputs
     ((() (At $type $v))
      ((cons $i $rest)
       (let* (((Pi $domain $codomain) (kernel:form $type))
              ((Lam $domain $body) (kernel:form $v))
              ((Proved () $x $_y $domain) (kernel:line $i)))
         (kernel:at-inputs $rest (kernel:open $codomain (cons $x ())) (kernel:open $body (cons $x ()))))))))

; Every application in the submitted term must take an argument of
; its domain. Only descend through actual applications. No reduction
; or choice of a different proof can put a call at this position.
(= (kernel:occurrence $t $path)
   (case $path
     ((() (kernel:form $t))
      ((cons Fn $more) (let (App $f $_x) (kernel:form $t) (kernel:occurrence $f $more)))
      ((cons Arg $more) (let (App $_f $x) (kernel:form $t) (kernel:occurrence $x $more))))))

; In an identity observation both equations must be closed. An open
; codomain mentioning the returned argument cannot match a closed line.
(= (kernel:observed-type $scope $t $i)
   (let* (((Proved $s $t $v $u) (kernel:line $i)) (true (kernel:within $s $scope))
          ((Sort $_l) (kernel:form $u)))
     $v))

(= (kernel:family-observed $scope $t $i)
   (let* (($v (kernel:observed-type $scope $t $i)) ((Spine $h $_args) (kernel:spine $v))
          ((Const $c $_levels) (kernel:form $h)) ($_data (kernel:inductive $c)))
     $c))

; A projection of a neutral stays neutral, also when the projected
; function is applied. Require the exact result and argument equations
; in the scope of the opened declaration. A comparison at Nat cannot
; be settled by proof irrelevance or eta.
(= (kernel:applied-projection $scope $nat $x $i $j)
   (let* (((Proved $s $x $e $nat) (kernel:line $i))
          ((App $f $arg) (kernel:form $e)) ((App $p $major) (kernel:form $f))
          ((Proj $owner $field) (kernel:form $p))
          ((Structure $_ps $_c $_t $_np $_ni $nf $_l $_eta) (kernel:structure $owner))
          ($_slot (kernel:reverse-slot $field $nf)) (true (kernel:blocked $major))
          ((Proved $u $arg $value $nat) (kernel:line $j))
          (true (kernel:within (kernel:join $s $u) $scope)))
     (Observed $p $value)))

; Peel saturated data eliminators back to an arbitrary variable.
; No K, structure eta or proof observation may open the major.
; A motive can return a function, with more arguments after the major.
(= (kernel:blocked $e)
   (case (kernel:form $e)
     (((Local $_n $_t) true)
      ((App $_f $_x)
       (let* (((Spine $h $rev) (kernel:spine $e)) ((Const $c $_us) (kernel:form $h))
              ((Pair $s "rec") (kernel:name-link $c))
              ((Inductive $_s $_info $ks) (kernel:inductive $s)) (true (< 1 (size-atom $ks)))
              ((Constant $_name $_ps $type) (kernel:constant $s)) ((End $_count (Sort $l)) (kernel:end $type 0))
              (true (kernel:no-higher (Succ Zero) $l)))
         (kernel:blocked (kernel:declared-major $c $rev)))))))

; A reflexivity term at either endpoint cannot prove equality when
; the endpoints have distinct natural observations. Check the actual
; supplied term, including a transparent abbreviation of reflexivity.
(= (kernel:apart-numbers $left $right)
   (let* (((Value $_kind (Constant $_name $_ps $type) $v $_claims) (get-state &kernel:asked))
          ((Endpoints $a $x $y) (kernel:reflexive-claim $type $v))
          (true (kernel:distinguish $a $x $y $left $right)))
     Refuted))

(= (kernel:reflexive-claim $type $v)
   (let true (kernel:numbers) (kernel:equality-claim $type $v)))

(= (kernel:equality-claim $type $v)
   (let* (((Reflexivity $a $x $y $point) (kernel:reflexivity $type $v))
          (true (kernel:either (== $point $x) (== $point $y))))
     (Endpoints $a $x $y)))

(= (kernel:equality-statement $type)
   (let* ((true (kernel:do Installed Equality))
          ($eq (kernel:library Eq))
          ((Spine $h (cons $y (cons $x (cons $a ())))) (kernel:spine $type))
          ((Const $eq (cons $l ())) (kernel:form $h)) (true (kernel:same-level $l (Succ Zero))))
     (EqualityAt $eq $l $h $a $x $y)))

; Keep the actual argument of the proof even if it is neither endpoint.
(= (kernel:reflexivity $type $v)
   (let* (((EqualityAt $eq $l $_h $a $x $y) (kernel:equality-statement $type))
          ($k (kernel:only-constructor $eq))
          ((Spine $f (cons $point (cons $a ()))) (kernel:spine (kernel:expose $v)))
          ((Const $k (cons $l ())) (kernel:form $f)))
     (Reflexivity $a $x $y $point)))

; By default a mismatch must rule out any computation supplied by the
; host for this name. In declaration-only mode a checked opaque binary
; function is neutral. Its result cannot be a visible constructor of
; the same data type without eta. No equation is supplied by a name.
(= (kernel:unequal-literals $term $claim)
   (let (Endpoints $a $x $y) (kernel:reflexive-claim $claim $term)
     (case (Pair (kernel:form $x) (kernel:form $y))
       (((Pair (App $f $b) (Nat $n)) (kernel:opaque-comparison $a $f $b $n))
        ((Pair (Nat $n) (App $f $b)) (kernel:opaque-comparison $a $f $b $n))
        ((Pair (App $f $b) (Const $k ())) (kernel:opaque-constructor $a $f $b $k))
        ((Pair (Const $k ()) (App $f $b)) (kernel:opaque-constructor $a $f $b $k))))))

; The original operator has the exact monomorphic type. Expose one
; definition at that head alone. An alias can only be used with the
; receiving file's opacity record for the target at this same type.
(= (kernel:literal-operator $out $f $b)
   (let* (((App $h $a) (kernel:form $f)) ((Const $source ()) (kernel:form $h))
          ((Nat $u) (kernel:form $a)) ((Nat $v) (kernel:form $b))
          ($nat (kernel:meaning () Nat)) ($fn (kernel:node (Pi $nat (kernel:node (Pi $nat $out)))))
          ((Constant $_source () $fn) (kernel:constant $source))
          ((Const $c ()) (kernel:form (kernel:expose $h)))
          ((Pair $parent $op) (kernel:name-link $c)) ($parent (kernel:library Nat))
          (() (collapse (match &kernel:equations (Equation $c $_at $_ps $_x $_y $_t) Seen))))
     (Binary $source $c $fn $op $u $v)))

(= (kernel:opaque-comparison $nat $f $b $n)
   (let* (($nat (kernel:meaning () Nat))
          ((Binary $source $c $fn $op $u $v) (kernel:literal-operator $nat $f $b)))
     (if (== (collapse (kernel:at "opaque" $c)) (cons $fn ()))
         (let* (((Spine $h1 $args) (kernel:spine (kernel:numeral-form $n)))
                ((Symbol $ctor) (kernel:inert (kernel:form $h1) $args)))
           (== (== $c $ctor) false))
         (let true (== $source $c) (kernel:literal-disagrees $op $u $v $n)))))

(= (kernel:opaque-constructor $a $f $b $k)
   (let* (((Binary $_source $c $fn $_op $_u $_v) (kernel:literal-operator $a $f $b))
          ($fn (kernel:only (collapse (kernel:at "opaque" $c))))
          ((Cases $_owner $_levels $ks) (kernel:branch-domain $a))
          ((Constant $_k () $a) (kernel:constant $k)))
     (kernel:some (Is $k) $ks)))

; In the reference evaluator the exponent must fit in an unsigned
; 32-bit count, including for bases zero and one. A positive shift
; can be compared using the width of the claimed result.
(= (kernel:literal-disagrees $op $u $v $n)
   (case $op
     (("add" (== (== (+ $u $v) $n) false))
      ("sub" (== (== (if (< $u $v) 0 (- $u $v)) $n) false))
      ("shiftLeft" (== (kernel:checked-offset $u $v $n) false))
      ("pow" (if (< 4294967295 $v) true
                 (if (== $v 0) (== (== $n 1) false)
                     (if (== $u 0) (== (== $n 0) false) (== $n 0))))))))

; Congruence would make the results of one function A -> Nat equal.
; Require closed lines at A and check both applications of that function.
(= (kernel:distinguish $a $x $y $left $right)
   (let $nat (kernel:meaning () Nat)
     (case (Pair $left $right)
       (((Pair (View $p $i $j) (View $p $k $l))
         (let* (((Proved () $f $_g $t) (kernel:line $p)) ((Pi $a $nat) (kernel:form $t))
                ((Proved () $x $_u $a) (kernel:line $i)) ((Proved () $y $_v $a) (kernel:line $k))
                ((Measured $lhs $m) (kernel:measurement $nat $j)) ((App $f $x) (kernel:form $lhs))
                ((Measured $rhs $n) (kernel:measurement $nat $l)) ((App $f $y) (kernel:form $rhs)))
           (kernel:disjoint $m $n)))
        ((Pair (Offset $license $i $j) (Offset $license $k $l))
         (let* (($a $nat) ((Licence $_add add Nat.add $_env) (kernel:licence $license))
                ((Plus $base $m) (kernel:offset $a $x $i $j))
                ((Plus $base $n) (kernel:offset $a $y $k $l)))
           (== (== $m $n) false)))
        ($_ (let $a $nat (kernel:number-gap $a $x $y $left $right)))))))

; A factor is a bound only against an exact, positive observation.
; Two unequal factors by themselves do not establish a difference.
(= (kernel:number-gap $a $x $y $left $right)
   (case (Pair $left $right)
     (((Pair (Multiple $law $i $j $k) (Exact $l))
       (kernel:below-factor $a $x $y $law $i $j $k $l))
      ((Pair (Exact $l) (Multiple $law $i $j $k))
       (kernel:below-factor $a $y $x $law $i $j $k $l))
      ($_ (let* (((Measured $x $m) (kernel:measure $a $left))
                 ((Measured $y $n) (kernel:measure $a $right)))
            (kernel:disjoint $m $n))))))

(= (kernel:below-factor $a $x $y $license $i $j $k $l)
   (let* (((Measured $y $n) (kernel:measurement $a $l))
          ($factor (kernel:factor $a $x $license $i $j $k))
          (true (< 0 $n)))
     (< $n $factor)))

; With the two checked addition equations, m + i and m + j can only
; agree at equal offsets. The common term m need never be evaluated.
(= (kernel:offset $nat $x $i $j)
   (let* (((Proved () $x $sum $nat) (kernel:line $i))
          ((App $f $arg) (kernel:form $sum)) ((App $op $base) (kernel:form $f))
          ($op (kernel:meaning () Nat.add)) ((Measured $arg $n) (kernel:measurement $nat $j)))
     (Plus $base $n)))

; Only closed lines of the current file, with the original expression on
; the left and a literal on the right, count as measurements.
(= (kernel:measurement $a $i)
   (let* (((Proved () $e $v $a) (kernel:line $i)) ((Nat $n) (kernel:form $v)))
     (Measured $e $n)))
(= (kernel:measure $a (Exact $i)) (kernel:measurement $a $i))

; The admitted power and shift laws imply a lower bound of 2^n for
; bases at least two and one respectively. Compare bit lengths without
; constructing that bound, even for an exponent larger than a word.
(= (kernel:measure $a (LowerBits $licence $i $j))
   (let* (((Licence $_id $family $op $_env) (kernel:licence $licence))
          ((Measured $x $m) (kernel:measurement $a $i))
          ((Measured $y $n) (kernel:measurement $a $j))
          (true (case (Pair $family $op)
                  (((Pair pow Nat.pow) (<= 2 $m)) ((Pair shiftLeft Nat.shiftLeft) (<= 1 $m)))))
          ($head (kernel:meaning () $op)))
     (Measured (kernel:apply $head (cons $y (cons $x ()))) (AtLeastTwoTo $n))))
(= (kernel:disjoint $m $n)
   (case (Pair $m $n)
     (((Pair (AtLeastTwoTo $_i) (AtLeastTwoTo $_j)) false)
      ((Pair (AtLeastTwoTo $i) $_) (<= (integer:bit-length $n) $i))
      ((Pair $_ (AtLeastTwoTo $j)) (<= (integer:bit-length $m) $j))
      ($_ (== (== $m $n) false)))))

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
                ("4.38." (kernel:build-tag $text $n ("4.38.0" "4.38.0-rc1" "4.38.0-rc2") Declared))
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
; In a family or constructor type, references to an auxiliary family
; would be confused with the compiler's nested-family symbols. Inspect
; the syntax before expansion, including both parts of a let annotation.
; Binder names, universe parameters and declaration names are not uses.
(= (kernel:block-signature $c $names $e)
   (let true (kernel:unreserved $e) (kernel:signature $c $names $e)))

; One successful check covers every occurrence of this immutable
; expression in the current file, including shared subexpressions.
(= (kernel:unreserved $e)
   (case (collapse (kernel:at "unreserved" $e))
     (((cons Seen ()) true)
      (() (let* ((true (kernel:unreserved-form (kernel:form $e)))
                 ($_saved (add-atom &kernel:file (At "unreserved" $e Seen))))
            true)))))
(= (kernel:unreserved-form $form)
   (case $form
     (((Const $c $_levels) (== (kernel:auxiliary-name $c) false))
      ((Proj $c $_index) (== (kernel:auxiliary-name $c) false))
      ($_ (case (kernel:parts $form)
            (((Parts $_kind $_under $a $b) (if (kernel:unreserved $a) (kernel:unreserved $b) false))
             (Leaf true)))))))

(= (kernel:do ReadFeatures $info)
   (let* (((Of $c $names $e $cs $ks $np $ni $nested $rec $imp $k $proj $eta $large $_safe)
           (kernel:record $info ((Key "all" (List "in")) (Key "ctors" (List "in"))
             (Key "numParams" Number) (Key "numIndices" Number) (Key "numNested" Number)
             (Key "isRec" Itself) (Key "isImpredicative" Itself) (Key "isK" Itself)
             (Key "hasProjections" Itself) (Key "hasEta" Itself)
             (Key "hasLargeElim" Itself) (Key "isUnsafe" (Only false)))))
          (true (kernel:every Boolean
                  (cons $rec (cons $imp (cons $k (cons $proj (cons $eta (cons $large ()))))))))
          ((Signature $constant $_op) (kernel:block-signature $c $names $e)))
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
; A nested declaration retains the earlier family's projection flag.
; Test it at the *new* impredicativity and index count. The same
; decision is available before proof search and at admission.
(= (kernel:container-allows $info $c $ni)
   (case $info
     (((Features $imp $k $_p $_e $_l)
       (let (Inductive $_c (Says $_cs $_np $_ni $_nested $_rec
                         (Features $_imp $prior $proj $_eta $_large)) $ks) (kernel:inductive $c)
         (if (== $prior $k) (kernel:can-project $imp $proj $ks $ni) false)))
      ($_ true))))
(= (kernel:do (ContainerFeatures $features) (Family $_h $e $ni $_l))
   (let* (((Spine $head $_args) (kernel:spine $e)) ((Const $c $_levels) (kernel:form $head)))
     (kernel:container-allows $features $c $ni)))

; Large elimination can observe a proof only if its family is empty,
; has K, or admits eta. K requires a proposition with one nullary constructor.
(= (kernel:permissions $level $families $types $others $built $rec $features)
   (case $features
     (((Features $imp $k $_proj $eta $large)
       (let* ((true (kernel:every (MemberFeatures $imp $k $large $rec) $types))
              (true (kernel:every (ContainerFeatures $features) $others))
              (true (if $k (kernel:is-single $level $families $built) true))
              (true (kernel:large-allowed $level (size-atom $families) (size-atom $built) $features)))
         (Permissions $large $k $large)))
      ($_ (Permissions (kernel:eliminates $level $families $built)
                       (kernel:is-single $level $families $built) true)))))

(= (kernel:large-allowed $level $families $ctors (Features $imp $k $_proj $eta $large))
   (if $large
       (if $imp false
           (if (kernel:no-higher (Succ Zero) $level) true
               (if (== $families 1)
                   (case $ctors ((0 true) (1 (kernel:either $k $eta)) ($_ false)))
                   false)))
       true))

; The records, each with its name and (Says ..), what it says about the block. A line shall
; prove for each type that it equals a product over the parameters, the same for all types,
; and the indices, that ends in a sort.
(= (kernel:families $info)
   (let* (((Of (JsonArray $types) (JsonArray $ctors) (JsonArray $recs))
           (kernel:family-records $info))
          ($records (kernel:each ReadConstructor $ctors)) ($_ (kernel:forget-lets))
          ($read (kernel:each (kernel:reader $types) $types))
          ($rs (kernel:each ReadRecursor $recs))
          (true (kernel:block-shape $read $records $rs)))
     (Families $read $records $rs (get-state &kernel:claims))))

; A contradiction in the records is independent of the proof supplied later.
; Each own or nested family needs one recursor and contributes one motive.
; Only the own families list constructors in the file. The proof still has
; to reconstruct the families, their permissions and the recursor equations.
(= (kernel:block-shape $types $records $recs)
   (let* (((cons (Type $_c $_constant $_ks (Says $_all $np $_ni $nested $rec $info)) $_more) $types)
          ($names (kernel:each NameOf $types)) ($nt (+ (size-atom $types) $nested))
          (true (kernel:every (BlockMember $names $np $nested $rec) $types))
          (true (kernel:fit (kernel:flat (kernel:each ConstructorNames $types)) $records))
          (true (== (size-atom $recs) $nt))
          (true (kernel:every (BlockRecursor $names $np $nt) $recs)))
     (case $info
       (((Features $imp $k $_proj $_eta $large)
         (let* ((true (kernel:every (MemberFeatures $imp $k $large $rec) $types))
                (true (if $imp (== $large false) true)))
           (if $k (if (== $nt 1) (== (size-atom $records) 1) false) true)))
        ($_ true)))))

(= (kernel:do ConstructorNames (Type $_c $_constant $ks $_says)) $ks)
(= (kernel:do (BlockMember $names $np $nested $rec)
              (Type $_c $_constant $_ks (Says $names $np $_ni $nested $rec $_info))) true)
(= (kernel:do (BlockRecursor $names $np $nt)
              (Recursor $_r $_text $_rules (Says $names $np $nt $_nm $_ni $_k))) true)

; The block has passed block-shape. The generated names, the number of fields
; before a constructor's result, and the correspondence of constructors and
; equations of each primary recursor are fixed by these records alone.
(= (kernel:block-records $types $ctors $recs)
   (let* (($cs (kernel:each NameOf $types)) ($nt (size-atom $recs))
          ($names (kernel:append $cs (kernel:each NameOf (kernel:append $ctors $recs))))
          (true (kernel:distinct $names)) (true (kernel:every Available $names))
          ($rs (kernel:each (RecursorName $cs) (kernel:count 0 $nt)))
          ((cons (Recursor $_r (Text $us $_t) $_rules (Says $_all $_p $_m $nm $_i $rk)) $_tail) $recs)
          (true (kernel:every (RecursorHeader $recs $us $nm $rk) (kernel:numbered 0 $rs)))
          ($listed (kernel:flat (kernel:each ConstructorsOf (kernel:numbered 0 $types))))
          ((cons (Type $_c $_const $_ks (Says $_cs $np $_ni $_nested $_rec $info)) $_more) $types)
          (true (kernel:every (ListedCtor $np $types $ctors) $listed)))
     (kernel:every (Primary $ctors $recs $nt $info (kernel:flat (kernel:each ConstructorNames $types))) $types)))

; The result of each recursor is its motive at its indices and major
; premise. The latter is the last binder. For records with lets the full
; reconstruction, after expansion of the lets, checks the shape.
(= (kernel:do (RecursorHeader $recs $us $nm $rk) (Pair $f $name))
   (let* (((Recursor $_r (Text $us $t) $rules (Says $_cs $np $nt $nm $ni $rk))
           (kernel:record-of $recs $name))
          ($depth (+ $np (+ $nt $nm)))
          (true (kernel:every (SharedHeader $depth $nm $t) $rules))
          ((Marks $_i $_n $_p $lets) (kernel:marks $t)))
     (if $lets true
         (let* (($n (+ $nt (+ $nm $ni))) ($count (+ (+ $np $n) 1))
                ($target (kernel:inside $count $t)) ((Spine $h $rev) (kernel:spine $target))
                ((Bound $m) (kernel:form $h)) (true (== (+ $f $m) $n))
                (true (== (size-atom $rev) (+ $ni 1))))
           (kernel:every BoundAt (kernel:numbered 0 $rev))))))
; Each equation abstracts the parameters, motives and minors of
; the same recursor, including equations for nested containers.
; The branch follows those binders and its own fields. An application
; of a global constant in that position cannot select a minor.
(= (kernel:do (SharedHeader $depth $nm $t) $rule)
   (let* (((Of $_c $nf $rhs) (kernel:rule-record $rule))
          ((Marks $_i $_n $_p $lets) (kernel:marks $rhs)))
     (if $lets true
         (let* (($body (kernel:under-lambdas (+ $depth $nf) $rhs))
                (true (kernel:selects-minor $body $nf $nm))
                ((Marks $_b $_u $_q $later) (kernel:marks $t)))
           (if $later true
               (if (kernel:shared-binders $depth $t $rhs)
                   (kernel:minor-arity $t $depth $nf $body) false))))))

(= (kernel:shared-binders $n $t $e)
   (if (== $n 0) true
       (let* (((Pi $domain $codomain) (kernel:form $t))
              ((Lam $other $body) (kernel:form $e)))
         (if (== $domain $other) (kernel:shared-binders (- $n 1) $codomain $body) false))))

(= (kernel:selects-minor $e $nf $nm)
   (let* (((Spine $h $_args) (kernel:spine $e)) ((Bound $i) (kernel:form $h)))
     (if (< $i $nf) false (< $i (+ $nf $nm)))))

; A minor takes one argument per field and one per recursive
; hypothesis. Inspect its actual domain in the common prefix. This
; count is independent of how recursion was exposed in the fields.
(= (kernel:minor-arity $t $depth $nf $body)
   (let* (((Spine $h $rev) (kernel:spine $body)) ((Bound $i) (kernel:form $h))
          ($skip (kernel:reverse-slot (- $i $nf) $depth))
          ((Pi $minor $_rest) (kernel:form (kernel:inside $skip $t)))
          ((End $n $_codomain) (kernel:end $minor 0)))
     (== $n (size-atom $rev))))

(= (kernel:do BoundAt (Pair $i $e)) (== (kernel:form $e) (Bound $i)))

(= (kernel:do (ListedCtor $np $types $ctors) (Listed $f $k $c $i))
   (let* ((false (kernel:auxiliary-name $c))
          ((Ctor $_k $_constant $e $nf (Says $c $i $np)) (kernel:record-of $ctors $k))
          ((End $n $_result) (kernel:end $e 0)) (true (== $n (+ $np $nf)))
          ((Marks $_u $_v $_p $lets) (kernel:marks $e)))
     (if $lets true
         (let* (((Type $_c (Constant $_d $ps $_t) $_ks (Says $_cs $_np $ni $_a $_b $_info))
                 (index-atom $types $f))
                ((Spine $h $rev) (kernel:spine (kernel:inside $n $e)))
                ((Const $c $ps) (kernel:form $h)) ($params (kernel:params-in $rev $np $ni)))
           (kernel:every BoundAt (kernel:numbered $nf $params))))))

; A constructor necessarily mentions the family in its result. Lean
; reserves names starting with this component for auxiliary families.
(= (kernel:auxiliary-name $c)
   (if (== $c 0) false
       (let (Pair $parent $part) (kernel:name-link $c)
         (if (== $parent 0) (== $part "_nested") (kernel:auxiliary-name $parent)))))

(= (kernel:do (Primary $ctors $recs $nt $info $order)
              (Type $c (Constant $_name $ps $t) $ks (Says $_cs $np $ni $nested $_rec $_flags)))
   (let* (((Recursor $_r (Text $us $e) $rules (Says $_all $_np $_nt $nm $ni $rk))
           (kernel:record-of $recs (kernel:pair $c "rec")))
          ($rps (if (kernel:fit $ps $us) $ps (cons (Param -1) $ps)))
          ($op (kernel:renamed $us $rps))
          (false (kernel:other-domain $np $t (kernel:image $op $e)))
          ($nc (size-atom $ctors))
          (true (if (== $nested 0) (== $nm $nc) (<= $nc $nm)))
          ($computes (case $info
                       (((Features $_imp $k $_proj $_eta $large)
                         (let* (($k $rk) ((End $_arity $end) (kernel:end $t 0))
                                (true (kernel:sort-permits $end $nt $nc $info))
                                (true (if $k (kernel:every Nullary $ctors) true))
                                (true (== (size-atom $us) (+ (size-atom $ps) (if $large 1 0)))))
                           $large))
                        ($_ (let true (kernel:historical-permissions $t $nt $ctors $rk (kernel:fit $ps $us))
                              true))))))
     (if $computes (kernel:every (RuleHeader $ctors $order $np $nt $nm (kernel:each NameOf $recs))
                                 (kernel:pairs $ks $rules))
         (== $rules ()))))

; In historical records K is determined, not optional. A recursor
; eliminating into all sorts has one more universe parameter. Defer a
; single nonempty constructor's data and index test to its proof.
(= (kernel:historical-permissions $t $nt $ctors $k $small)
   (case (kernel:end (kernel:expose $t) 0)
     (((End $_arity (Sort $level))
       (let* (($nc (size-atom $ctors)) ($single (if (== $nt 1) (== $nc 1) false))
              ($nullary (if $single (kernel:every Nullary $ctors) false))
              ($k (if $nullary (kernel:same-level $level Zero) false)))
         (if (kernel:no-higher (Succ Zero) $level) (== $small false)
             (if (== $nt 1)
                 (if (kernel:either (== $nc 0) $nullary) (== $small false)
                     (if $single
                         (if $small true
                             (== (kernel:some HiddenData $ctors) false))
                         $small))
                 $small))))
      ($_ true))))

; In a historical singleton proposition the fields that are data must
; occur as indices themselves. A computation on a field is not that field.
(= (kernel:do HiddenData (Ctor $_k $_constant $e $nf (Says $_c $_i $np)))
   (let (Marks $_b $_n $_p $lets) (kernel:marks $e)
     (if $lets false
         (let* (((Opened $xs $target) (kernel:opened (+ $np $nf) 0 () $e))
                ((Spine $_h $es) (kernel:spine $target)))
           (kernel:some (Unshown $np $es) $xs)))))
(= (kernel:do (Unshown $np $es) $x)
   (if (kernel:some (Is $x) $es) false (kernel:do (WideDomain $np Zero) $x)))

; A type can end in a defined sort. In that case the Types proof supplies it.
(= (kernel:sort-permits $end $nt $nc (Features $imp $k $proj $eta $large))
   (case $end
     (((Sort $l)
       (if (if (kernel:either $imp $k) (kernel:same-level $l Zero) true)
           (kernel:large-allowed $l $nt $nc (Features $imp $k $proj $eta $large)) false))
      ($_ true))))
(= (kernel:do Nullary (Ctor $_k $_constant $_e $nf $_says)) (== $nf 0))
(= (kernel:do (RuleHeader $ctors $order $np $nt $nm $rs) (Pair $k $rule))
   (let* (((Ctor $_k $_constant $e $nf $_says) (kernel:record-of $ctors $k))
          ((Of $k $nf $rhs) (kernel:rule-record $rule))
          ((Marks $_i $_n $_p $lets) (kernel:marks $rhs)))
     (if $lets true
         (let* (($m (kernel:at-place $order (kernel:count 0 (size-atom $order)) $k None))
                ($body (kernel:under-lambdas (+ (+ $np $nt) (+ $nm $nf)) $rhs))
                ((Spine $h $rev) (kernel:spine $body)) ((Bound $index) (kernel:form $h))
                (true (== (+ $index (+ $m 1)) (+ $nf $nm)))
                ($calls (kernel:field-prefix $nf (kernel:onto $rev ())))
                (true (kernel:every (Calls $rs) $calls)))
           (kernel:direct-calls $nf (kernel:inside $np $e) $calls $rs)))))

; In a computation rule the minor premise for this constructor is applied
; to its fields in order, then to the recursive calls. RuleFact checks the
; entire right hand side, also when a let hides its shape in the record.
(= (kernel:under-lambdas $n $e)
   (if (== $n 0) $e
       (let (Lam $_domain $b) (kernel:form $e) (kernel:under-lambdas (- $n 1) $b))))
(= (kernel:field-prefix $n $args)
   (if (== $n 0) $args
       (let* (((cons $x $more) $args) ((Bound $i) (kernel:form $x)) ($i (- $n 1)))
         (kernel:field-prefix $i $more))))
(= (kernel:do (Calls $rs) $e)
   (case (kernel:form $e)
     (((Lam $_a $b) (kernel:do (Calls $rs) $b))
      ($_ (let* (((Spine $h $_args) (kernel:spine $e)) ((Const $r $_ls) (kernel:form $h)))
            (kernel:some (Is $r) $rs))))))

; A field directly of family C entails a recursive call to C.rec on
; that very field. The remaining arguments are checked by RuleFact.
(= (kernel:direct-calls $n $t $calls $rs)
   (if (== $n 0) true
       (let* (((Pi $domain $body) (kernel:form $t)) ((Spine $h $_args) (kernel:spine $domain))
              ($i (- $n 1))
              (true (case (kernel:form $h)
                      (((Const $c $_ls)
                        (let $r (kernel:pair $c "rec")
                          (if (kernel:some (Is $r) $rs) (kernel:some (OnField $r $i) $calls) true)))
                       ($_ true)))))
         (kernel:direct-calls $i $body $calls $rs))))
(= (kernel:do (OnField $r $i) $call)
   (let (Spine $h $rev) (kernel:spine $call)
     (case (Pair (kernel:form $h) $rev)
       (((Pair (Const $r $_ls) (cons $arg $_more)) (== (kernel:form $arg) (Bound $i)))
        ($_ false)))))

(= (kernel:rule-record $rule)
   (kernel:take $rule ((Key "ctor" "in") (Key "nfields" Number) (Key "rhs" "ie"))))

(= (kernel:do ReadType $info)
   (let* (((Of $c $names $e $cs $ks $np $ni $nested $rec $reflexive $_safe)
           (kernel:record $info ((Key "all" (List "in")) (Key "ctors" (List "in"))
             (Key "numParams" Number) (Key "numIndices" Number) (Key "numNested" Number)
             (Key "isRec" Itself) (Key "isReflexive" Itself) (Key "isUnsafe" (Only false)))))
          (true (kernel:do Boolean $rec)) (true (kernel:do Boolean $reflexive))
          ((Signature $constant $_op) (kernel:block-signature $c $names $e)))
     (Type $c $constant $ks (Says $cs $np $ni $nested $rec $reflexive))))

; The type of a constructor is kept as it is written, too. Its lets are read inside the block.
(= (kernel:do ReadConstructor $info)
   (let* (((Of $k $names $e $c $i $np $nf $_safe)
           (kernel:record $info ((Key "induct" "in") (Key "cidx" Number) (Key "numParams" Number)
             (Key "numFields" Number) (Key "isUnsafe" (Only false)))))
          ((Signature $constant $op) (kernel:block-signature $k $names $e)))
     (Ctor $k $constant (kernel:image $op $e) $nf (Says $c $i $np))))

(= (kernel:do ReadRecursor $info)
   (let (Of $r $names $e $cs $np $nt $nm $ni $k (JsonArray $rules) $_safe)
        (kernel:record $info ((Key "all" (List "in")) (Key "numParams" Number)
          (Key "numMotives" Number) (Key "numMinors" Number) (Key "numIndices" Number)
          (Key "k" Itself) (Key "rules" Itself) (Key "isUnsafe" (Only false))))
     (let true (kernel:do Boolean $k)
       (Recursor $r (Text $names $e) $rules (Says $cs $np $nt $nm $ni $k)))))

(= (kernel:record-of $records $c)
   (let (cons $record $more) $records
     (if (== (index-atom $record 1) $c) $record (kernel:record-of $more $c))))

; The block when its types have the lines IS. XS are the variables of the parameters. OWN
; are its types and OTHERS the containers, each (Family H E NI L): the variable H stands for
; E, which has NI indices and lives in Sort L. The constructors are (Constructor F G NF T
; CLAIMS): G is a constructor of family number F at the parameters, with NF fields, and T
; its type there. INNER is the scope of the parameters and the own types. The levels from
; the first field position on are not used.
(= (kernel:block (Families $types $records $recs $claims) $is)
   (let* (($_lets (kernel:forget-lets))
          ((cons (Type $_c $first $_ks (Says $_cs $np $_ni $_nested $_r $_x)) $_types) $types)
          ((Constant $_first $ps $_t) $first) ((cons $i $_is) $is)
          ((Proved $_s $_a $r $_k) (kernel:line $i))
          ((Opened $xs $_end) (kernel:opened $np 0 () $r))
          ($own (kernel:each (OwnFamily $ps $xs) (kernel:numbered $np (kernel:pairs $types $is))))
          ((WrittenBlock $inner $given $found) (kernel:written-block $types $records $ps $xs $own))
          ((Specialized $others $ctors) (kernel:specialize-block $np (size-atom $own) $inner $given $found))
          ($positions (kernel:positions $np (+ (size-atom $own) (size-atom $others)) (size-atom $ctors)))
          ((cons (Family $_h $_e $_m $level) $_own) $own)
          (true (kernel:every (InSort $level) (kernel:append $own $others))))
     (Block $types $records $recs $xs $inner $level $own $others $ctors $positions
            (kernel:append $claims (get-state &kernel:claims)))))

; Parameters, family names, motives, then minor premises occupy
; consecutive intervals. The first field of each constructor can
; reuse the first position after all of them.
(= (kernel:positions $np $nt $nc)
   (let* (($motive (+ $np $nt)) ($minor (+ $motive $nt)) ($field (+ $minor $nc)))
     (Positions $motive $minor $field)))

; Both judgments discover containers from syntax, before unfolding any
; definition. Only these exact occurrences receive a family variable.
(= (kernel:written-block $types $records $ps $xs $own)
   (let* (($np (size-atom $xs))
          ($hs (kernel:each VariableOf $own)) ($put (Put -1 (kernel:each TermOf $own) $hs))
          ($inner (kernel:join (kernel:scope $hs) (kernel:scope $xs)))
          ($listed (kernel:flat (kernel:each ConstructorsOf (kernel:numbered 0 $types))))
          (true (kernel:fit $listed $records))
          ($given (kernel:each (OwnConstructor $ps $xs $put $records) $listed))
          ($found (kernel:containers $np (kernel:each TypeOf $given) ())))
     (WrittenBlock $inner $given $found)))

(= (kernel:specialize-block $np $nown $inner $given $found)
   (let* (($n (+ $np $nown))
          ($others (kernel:each (ContainerFamily $inner) (kernel:numbered $n $found)))
          ($in (Put $np $found (kernel:each VariableOf $others)))
          ($more (kernel:flat (kernel:each ContainerConstructors (kernel:numbered $nown $found))))
          ($ctors (kernel:each (Rewritten $in $inner) (kernel:append $given $more))))
     (Specialized $others $ctors)))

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
     (Block $types $records $recs $xs $inner $level $own $others $ctors
            (Positions $motive $minor $free) $claims)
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
          ($cs (kernel:each NameOf $types)) ($np (size-atom $xs))
          ((cons (Constant $_c $ps $_t) $_more) (kernel:each ConstantOf $types))
          ($rec (kernel:some Recurs $built)) ($reflexive (kernel:some Reflects $built))
          ((Permissions $large $k $computes)
           (kernel:permissions $level $families $types $others $built $rec $policy))
          ($l (if $large (Param -1) Zero))
          ($rps (if (== $l Zero) $ps (cons $l $ps))) ($sort (kernel:node (Sort $l)))
          ($ms (kernel:each (Motive $sort $free) (kernel:numbered $motive $families)))
          ($minors (kernel:each (Minor $ms) (kernel:numbered $minor $built)))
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
   (kernel:node (Const (kernel:do (RecursorName $cs) $f) $rps)))
(= (kernel:do (RecursorName $cs) $f)
   (let $i (- $f (size-atom $cs))
     (if (< $i 0) (kernel:pair (index-atom $cs $f) "rec")
         (kernel:pair (index-atom $cs 0) (str:concat "rec_" (kernel:decimal (+ $i 1)))))))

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
          ((Of $k $nf $rhs) (kernel:rule-record $rule))
          ($nf (size-atom $xs)) ($right (kernel:inner Lam $front $op $rhs)))
     (Equation $r $k $rps (kernel:closed Lam $front $left) (kernel:closed Lam $front $right)
               (kernel:closed Pi $front $t))))
