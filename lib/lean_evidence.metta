; Evidence-producing evaluation of Lean expressions. A Lam or Pi body is
; a function of its bound term. A free Local denotes a level in the current
; telescope. Only emission of Var converts the level to a relative index.
;
; Inference returns (Typed type proof). Proof references are local to one
; public question. A result becomes evidence only after independent replay.
!(import! &self json)

; A suspended term captures its lexical scope. Supply the expression
; table only at forcing time so the cached term owns no mutable space.
(= (lean:resume $db $a)
   (case $a (((Delayed $f) (lean:resume $db ($f $db))) ($_ $a))))

(= (lean:force (Job $db $_graph) $a) (lean:resume $db $a))

; Two expressions with binders can be equal even with distinct closure
; identities. Open both bodies on the same fresh neutral when needed.
(= (lean:same $job $n $a $b)
   (if (== $a $b) true
       (case (Pair (lean:force $job $a) (lean:force $job $b))
         (((Pair (Local $i) (Local $j)) (== $i $j))
          ((Pair (Sort $i) (Sort $j)) (== $i $j))
          ((Pair (Global $c $i $ls $v $a0) (Global $d $j $ms $w $b0))
           (and (== $c $d) (== $ls $ms)))
          ((Pair (Proj $r $i $p) (Proj $s $j $q))
           (and (and (== $r $s) (== $i $j)) (lean:same $job $n $p $q)))
          ((Pair (App $f $x) (App $g $y))
           (and (lean:same $job $n $f $g) (lean:same $job $n $x $y)))
          ((Pair (Lam $l $a0 $u) (Lam $r $b0 $v))
           (lean:same-binder $job $n $a0 $b0 $u $v))
          ((Pair (Pi $l $a0 $u) (Pi $r $b0 $v))
           (lean:same-binder $job $n $a0 $b0 $u $v))
          ($_ false)))))

(= (lean:same-binder $job $n $a $b $p $q)
   (and (lean:same $job $n $a $b)
        (let $x (Local $n) (lean:same $job (+ 1 $n) ($p $x) ($q $x)))))

; A synthesized body type can contain the neutral used to infer it.
; Abstract it once. Under a further binder extend the substitution with
; its argument, leaving that argument untouched even if it is open.
(= (lean:extend $env $n $x)
   (|-> ($i) (if (== $i $n) $x ($env $i))))

(= (lean:rebase $next $env $e)
   (case $e
     (((Delayed $k) (Delayed (|-> ($db) (lean:rebase $next $env ($k $db)))))
      ((Local $i) ($env $i))
      ((Proj $r $i $s) (Proj $r $i (lean:rebase $next $env $s)))
      ((App $f $x) (App (lean:rebase $next $env $f) (lean:rebase $next $env $x)))
      ((Lam $l $a $b)
       (Lam $l (lean:rebase $next $env $a) (lean:under $next $env $b)))
      ((Pi $l $a $b)
       (Pi $l (lean:rebase $next $env $a) (lean:under $next $env $b)))
      ($_ $e))))

(= (lean:under $next $env $body)
   (|-> ($x) (lean:rebase (+ $next 1) (lean:extend $env $next $x)
                           ($body (Local $next)))))

(= (lean:abstract $n $type)
   (|-> ($x) (lean:rebase (+ $n 1) (lean:extend Local $n $x) $type)))

; A graph keeps the caller's telescope with each application. Its nodes
; remember which operands are data and which are references.
(= (lean:work $g $budget)
   (let* (($_empty (collapse (match $g $item (remove-atom $g $item))))
          ($_init (add-atom $g (next graph 0)))
          ($_out (add-atom $g (next output 0))))
     (add-atom $g (remaining $budget))))

(= (lean:spend (Job $db $g))
   (let $m (match $g (remaining $k) $k)
     (if (> $m 0)
         (let* (($n (- $m 1))
                ($_ (remove-atom $g (remaining $m))))
           (add-atom $g (remaining $n)))
         (let $_ (add-atom $g exhausted) (empty)))))

(= (lean:fresh $g $which)
   (let* (($id (match $g (next $which $i) $i))
          ($n (+ $id 1))
          ($_a (remove-atom $g (next $which $id)))
          ($_b (add-atom $g (next $which $n))))
     $id))

(= (lean:save (Job $db $g) $ctx $args $refs)
   (case (collapse (match $g (node $ctx $args $refs $i) $i))
     ((($hit) $hit)
      (() (let* (($id (lean:fresh $g graph))
                 ($_ (add-atom $g (node $ctx $args $refs $id))))
            $id)))))

; Keep exactly the successful slice. Visit children in premise order.
(= (lean:visit $g $nodes $id)
   (case (collapse (match $g (visit $id $i $record) $i))
     ((($seen) $seen)
      (() (let* ((($args $refs) (index-atom $nodes $id))
                 ($parents (map-atom $refs $ref (lean:visit $g $nodes $ref)))
                 ($step (JsonArray (append $args $parents)))
                 ($address (lean:fresh $g output))
                 ($_ (add-atom $g (visit $id $address $step))))
            $address)))))

; Both counters assign consecutive natural numbers. Order by those
; numbers once per question, independently of space enumeration order.
; Only the reachable nodes get an address in the output.
(= (lean:by-address $entries) (unkey-atom (msort $entries)))

(= (lean:publish $g $root)
   (let* (($nodes (lean:by-address
                    (collapse (match $g (node $_scope $args $refs $i) ($i ($args $refs))))))
          ($_root (lean:visit $g $nodes $root))
          ($steps (collapse (match $g (visit $_node $address $step) ($address $step)))))
     (JsonArray (lean:by-address $steps))))

; Level values are kept intact in evidence. Simplification guides the
; evaluator. Replay independently validates equivalence and scope.
(= (lean:level-code $l)
   (case $l
     ((U0 (JsonArray ("zero")))
      ((UVar $i) (JsonArray ("param" $i)))
      ((US $u) (JsonArray ("succ" (lean:level-code $u))))
      ((UMax $u $v) (JsonArray ("max" (lean:level-code $u) (lean:level-code $v))))
      ((UIMax $u $v) (JsonArray ("imax" (lean:level-code $u) (lean:level-code $v)))))))

(= (lean:join $a $b)
   (if (== $a $b) $a
       (case (Pair $a $b)
         (((Pair U0 $_) $b)
          ((Pair $_ U0) $a)
          ((Pair (US $u) (US $v)) (US (lean:join $u $v)))
          ($_ (UMax $a $b))))))

; A successor anywhere in a maximum makes it positive. In an imax,
; only the right operand can guarantee this.
(= (lean:positive $u)
   (case $u
     (((US $_) true)
      ((UMax $l $r) (or (lean:positive $l) (lean:positive $r)))
      ((UIMax $_l $r) (lean:positive $r))
      ($_ false))))

; At a positive codomain, imax is max. Even if w may vanish,
; imax 1 w = w. Keep the original levels in the evidence.
(= (lean:product-level $u $w)
   (if (or (== $u $w) (or (== $u U0) (== $u (US U0))))
       $w
       (if (lean:positive $w) (lean:join $u $w) (UIMax $u $w))))

(= (lean:level-normal $l)
   (case $l
     (((US $u) (US (lean:level-normal $u)))
      ((UMax $u $v) (lean:join (lean:level-normal $u) (lean:level-normal $v)))
      ((UIMax $u $v)
       (let $w (lean:level-normal $v)
         (if (== $w U0) U0 (lean:product-level (lean:level-normal $u) $w))))
      ($_ $l))))

; A maximum is below another maximum when every summand is
; dominated. Count successors instead of expanding a distributive tree.
(= (lean:below $x $m $y $n)
   (case (Pair $x $y)
     (((Pair (US $u) $_v) (lean:below $u (+ 1 $m) $y $n))
      ((Pair $_u (US $v)) (lean:below $x $m $v (+ 1 $n)))
      ((Pair (UMax $a $b) $_v) (and (lean:below $a $m $y $n)
                                      (lean:below $b $m $y $n)))
      ((Pair $_u (UMax $a $b)) (or (lean:below $x $m $a $n)
                                     (lean:below $x $m $b $n)))
      ($_ (and (<= $m $n) (or (== $x U0) (== $x $y)))))))

(= (lean:level-eq $u $v)
   (if (== $u $v) true
       (let* (($x (lean:level-normal $u)) ($y (lean:level-normal $v)))
         (and (lean:below $x 0 $y 0) (lean:below $y 0 $x 0)))))

(= (lean:levels-code $ls)
   (JsonArray (map-atom $ls $l (lean:level-code $l))))

(= (lean:same-levels $ls $ms)
   (if (== $ls $ms) true
       (if (or (== $ls ()) (== $ms ())) false
           (and (lean:level-eq (car-atom $ls) (car-atom $ms))
                (lean:same-levels (cdr-atom $ls) (cdr-atom $ms))))))

(= (lean:global-eq $g $ctx $name $slot $ls $ms $t)
   (let true (lean:same-levels $ls $ms)
     (let $op (if (and (== $ls ()) (> $slot 0))
                  ("CitedConstant" $slot)
                  ("ConstEq" (JsonArray $name) (lean:levels-code $ls) (lean:levels-code $ms)))
       (Typed $t (lean:save $g $ctx $op ())))))

; The environment of an earlier theorem is closed. An opaque theorem
; contributes its type, never a reduction to its proof.
(= (lean:infer $g $ctx $a) (lean:compare $g $ctx $a $a))

; An expected product gives the type to use beneath the binder. This
; avoids constructing a second product and comparing the two later.
(= (lean:check $g $ctx $a $t)
   (case (lean:force $g $a)
     (((Lam $l $dom $body)
       (case (lean:force $g $t)
         (((Pi $_n $want $codomain)
           (if (lean:same $g (size-atom $ctx) $dom $want)
               (let* (((Typed (Sort $_u) $i) (lean:head $g $ctx (lean:infer $g $ctx $dom)))
                      ($x (Local (size-atom $ctx)))
                      ((Typed $_type $j) (lean:check $g (cons-atom $dom $ctx)
                                                     ($body $x) ($codomain $x))))
                 (Typed $t (lean:save $g $ctx ("Lam") ($i $j))))
               (lean:fit $g $ctx (lean:infer $g $ctx $a) $t)))
          ($_ (lean:fit $g $ctx (lean:infer $g $ctx $a) $t)))))
      ($_ (lean:fit $g $ctx (lean:infer $g $ctx $a) $t)))))

; Transport the actual typing along a proved conversion. Both endpoints
; can be different from their normal forms.
(= (lean:fit $g $ctx (Typed $a $i) $t)
   (if (lean:same $g (size-atom $ctx) $a $t)
       (Typed $t $i)
       (let (Typed (Sort $u) $q) (lean:head $g $ctx (lean:compare $g $ctx $a $t))
         (Typed $t (lean:save $g $ctx ("Conv") ($q $i))))))

; Expose a product or sort only when the caller inspects it. No descent
; under an unrelated binder is needed to expose this head.
(= (lean:head $g $ctx (Typed $value $p))
   (let $a (lean:force $g $value)
     (if (lean:redex $g $a)
         (let* (((Reduced $w $t $q) (lean:reduce $g $ctx $a))
                ((Typed (Sort $u) $r) (lean:head $g $ctx (Typed $t $q))))
           (lean:head $g $ctx (Typed $w (lean:save $g $ctx ("Conv") ($r $p)))))
         (Typed $a $p))))

; Delta selects a previously licensed equation. Its body remains delayed
; until a comparison or elimination needs the next head.
(= (lean:reduce $g $ctx $e)
   (let $_work (lean:spend $g)
     (case $e
       (((Global $c $slot $ls $t (Definition $i $v))
         (Reduced $v $t (lean:save $g $ctx ("DefEq" $i 0 (lean:levels-code $ls)) ())))
        ((Proj $tn $i $s) (lean:project-step $g $ctx $tn $i $s))
        ((App $fn $x) (lean:contract-app $g $ctx $fn $x))
        ($_ (empty))))))

(= (lean:reduce-app $g $ctx $f $x)
   (case $f
     (((Lam $l $a $b)
       (let* (((Typed $_a $j) (lean:check $g $ctx $x $a))
              ($n (size-atom $ctx))
              ((Typed $t $i) (lean:infer $g (cons-atom $a $ctx) ($b (Local $n))))
              ($family (lean:abstract $n $t)))
         (Reduced ($b $x) ($family $x) (lean:save $g $ctx ("Beta") ($i $j)))))
      ($_ (let* (((Reduced $w $t $step) (lean:reduce $g $ctx $f))
                 ((Typed (Pi $l $a $b) $i) (lean:head $g $ctx (Typed $t $step)))
                 ((Typed $_a $j) (lean:check $g $ctx $x $a)))
            (Reduced (App $w $x) ($b $x) (lean:save $g $ctx ("App") ($i $j))))))))

; Apply a proved equation between abstractions. Each argument uses one
; congruence and the two beta equations in the actual result type.
(= (lean:beta-at $g $ctx $fn $a $b $p $x)
   (let* (((Lam $_n $domain $body) (lean:force $g $fn))
          ($depth (size-atom $ctx))
          (true (lean:same $g $depth $domain $a))
          ($z (Local $depth))
          ((Typed $_t $j) (lean:check $g (cons-atom $a $ctx) ($body $z) ($b $z))))
     (Endpoint ($body $x) (lean:save $g $ctx ("Beta") ($j $p)))))

(= (lean:specialize $g $ctx (Law $l $r $t $proof) $x)
   (let* (((Pi $_label $a $b) (lean:force $g $t))
          ((Typed $_domain $arg) (lean:check $g $ctx $x $a))
          ((Endpoint $left $i) (lean:beta-at $g $ctx $l $a $b $arg $x))
          ((Endpoint $right $j) (lean:beta-at $g $ctx $r $a $b $arg $x))
          ($app (lean:save $g $ctx ("App") ($proof $arg)))
          ($sym (lean:save $g $ctx ("Symm") ($i)))
          ($start (lean:save $g $ctx ("Trans") ($sym $app))))
     (Law $left $right ($b $x) (lean:save $g $ctx ("Trans") ($start $j)))))

(= (lean:use-law $g $ctx $subject $law $args)
   (let* (((Law $a $b $t $p)
           (foldl-atom $args $law $current $arg (lean:specialize $g $ctx $current $arg)))
          (true (lean:same $g (size-atom $ctx) $subject $a)))
     (Reduced $b $t $p)))

(= (lean:split $n $xs)
   (if (== $n 0) (Split () $xs)
       (let* ((($x $rest) (decons-atom $xs))
              ((Split $front $tail) (lean:split (- $n 1) $rest)))
         (Split (cons-atom $x $front) $tail))))

(= (lean:spine $db $e $args)
   (case (lean:resume $db $e)
     (((App $f $x) (lean:spine $db $f (cons-atom $x $args)))
      ($head (Spine $head $args)))))

(= (lean:apps $f $xs)
   (foldl-atom $xs $f $op $arg (App $op $arg)))

; Specializing a constructor or recursor type needs only its own
; telescope. These products are generated with the declaration.
(= (lean:codomain $db $type $args)
   (foldl-atom $args $type $t $x (let (Pi $_n $_a $b) (lean:resume $db $t) ($b $x))))

; All three components of a computation equation have the same telescope.
; Reuse its domains from the declared right side and change just the body.
(= (lean:telescope $op $n $rhs $args $finish)
   (Delayed (|-> ($db) (lean:open-telescope $db $op $n $rhs $args $finish))))

(= (lean:open-telescope $db $op $n $rhs $args $finish)
   (if (== $n 0) ($finish $db $args)
       (let ($_binder $name $a $b) (lean:resume $db $rhs)
         ($op $name $a (|-> ($x)
           (lean:telescope $op (- $n 1) ($b $x) (append $args ($x)) $finish))))))

; A recursor is applied to parameters, motives, minor premises, indices,
; and the major premise. A constructor supplies the indices and fields.
(= (lean:iota-result $db $op $rec $ctor $np $n $args)
   (let* (((Split $fixed $fields) (lean:split $n $args))
          ((Split $params $_) (lean:split $np $fixed))
          ($cargs (append $params $fields))
          ((Global $_c $_slot $_us $cty $_body) $ctor)
          ($result (lean:codomain $db $cty $cargs))
          ((Spine $_head $all) (lean:spine $db $result ()))
          ((Split $_ps $indices) (lean:split $np $all))
          ($major (lean:apps $ctor $cargs))
          ($rargs (append (append $fixed $indices) ($major))))
     (case $op
       ((Lam (lean:apps $rec $rargs))
        (Pi (let (Global $_r $_i $_ls $t $_kind) $rec (lean:codomain $db $t $rargs)))))))

(= (lean:iota-side $op $r $c $np $n $arity $rhs)
   (lean:telescope $op $arity $rhs ()
     (|-> ($db $args) (lean:iota-result $db $op $r $c $np $n $args))))

(= (lean:contract $g $ctx $subject $rec $fixed $ctor $fields (Clause $i $count $rhs))
   (let* (((Job $db $_cache) $g)
          ((Global $name $_s $ls $_t (Recursor $block $np $n $_indices $_k)) $rec)
          ((Declared $_slot $vars $_id $_kind) (lean:get $db Earlier $name))
          (true (== (size-atom $fields) $count))
          ($arity (+ $n $count))
          ($r (lean:pending (Instance $vars $ls) () $rhs))
          ($l (lean:iota-side Lam $rec $ctor $np $n $arity $r))
          ($t (lean:iota-side Pi $rec $ctor $np $n $arity $r))
          ($law (lean:save $g $ctx ("DefEq" $block $i (lean:levels-code $ls)) ())))
     (lean:use-law $g $ctx $subject (Law $l $r $t $law) (append $fixed $fields))))

; A structure with no fields has at most one inhabitant. Instantiate
; its declared eta equation first at the parameters and then at the
; element. The two sides meet at the same constructor.
(= (lean:unit-result $mode $type $ctor $params)
   (let $a (lean:apps $type $params)
     (case $mode
       ((Left (Lam () $a (|-> ($x) $x)))
        (Right (Lam () $a (|-> ($_x) (lean:apps $ctor $params))))
        (Result (Pi () $a (|-> ($_x) $a)))))))

(= (lean:unit-side $mode $type $ctor $family $count)
   (lean:telescope (if (== $mode Result) Pi Lam) $count $family ()
     (|-> ($_db $params) (lean:unit-result $mode $type $ctor $params))))

(= (lean:unit-element $g $ctx $x $type $params $ctor $proof)
   (let* (((Global $_name $_slot $_us $family $_role) $type)
          ($n (size-atom $params))
          ($l (lean:unit-side Left $type $ctor $family $n))
          ($r (lean:unit-side Right $type $ctor $family $n))
          ($t (lean:unit-side Result $type $ctor $family $n)))
     (lean:use-law $g $ctx $x (Law $l $r $t $proof) (append $params ($x)))))

(= (lean:unit-eq $g $ctx $x $y)
   (let* (((Job $db $_cache) $g)
          ((Typed $a $_p) (lean:head $g $ctx (lean:infer $g $ctx $x)))
          ((Spine $type $params) (lean:spine $db $a ()))
          ((Global $name $_slot $ls $_family $_role) $type)
          ((EtaEntry $block $idx $c) (lean:get $db UnitLike $name))
          ($ctor (lean:instance $db $c $ls))
          ($eq (lean:save $g $ctx ("DefEq" $block $idx (lean:levels-code $ls)) ()))
          ((Reduced $_left $t $i) (lean:unit-element $g $ctx $x $type $params $ctor $eq))
          ((Reduced $_right $_u $j) (lean:unit-element $g $ctx $y $type $params $ctor $eq))
          ($back (lean:save $g $ctx ("Symm") ($j))))
     (Typed $t (lean:save $g $ctx ("Trans") ($i $back)))))

; Rule K and the nullary structure case both need a proved equality
; between the actual major argument and the proposed constructor.
(= (lean:choose-major $g $ctx $fn $x $ls $args $np (Some $name))
   (let* (((Job $db $_cache) $g)
          ((Declared $_ord $keys $_ty $_op) (lean:get $db Earlier $name))
          ((Split $_discard $us) (lean:split (- (size-atom $ls) (size-atom $keys)) $ls))
          ((Split $params $_rest) (lean:split $np $args))
          ($ctor (lean:apps (lean:instance $db $name $us) $params))
          ((Typed (Pi $_label $a $b) $i) (lean:head $g $ctx (lean:infer $g $ctx $fn)))
          ((Typed $_t $j) (lean:fit $g $ctx (lean:compare $g $ctx $x $ctor) $a)))
     (Reduced (App $fn $ctor) ($b $x) (lean:save $g $ctx ("App") ($i $j)))))

; Only the major argument needs evaluation to discover the constructor.
(= (lean:major-step $g $ctx $fn $major)
   (let* (((Typed (Pi $_label $a $b) $i) (lean:head $g $ctx (lean:infer $g $ctx $fn)))
          ((Reduced $v $t $p) (lean:reduce $g $ctx (lean:force $g $major)))
          ((Typed $_a $j) (lean:fit $g $ctx (Typed $t $p) $a)))
     (Reduced (App $fn $v) ($b $major) (lean:save $g $ctx ("App") ($i $j)))))

(= (lean:rec-step $g $ctx $fn $major $rec $args)
   (let* (((Job $db $_cache) $g)
          ((Global $name $_slot $ls $_t (Recursor $_block $p $n $i $k)) $rec)
          ((Spine $head $cargs) (lean:spine $db $major ())))
     (case (collapse (let (Global $ctor $_cs $_us $_ct $_info) $head
                       (lean:get $db Arm (At $name $ctor))))
       ((($arm)
         (let* (((Split $fixed $_indices) (lean:split $n $args))
                ((Split $_params $fields) (lean:split $p $cargs)))
           (lean:contract $g $ctx (App $fn $major) $rec $fixed $head $fields $arm)))
        (() (if (lean:redex $g (lean:resume $db $major))
                (lean:major-step $g $ctx $fn $major)
                (lean:choose-major $g $ctx $fn $major $ls $args $p $k)))))))

(= (lean:contract-app $g $ctx $f $x)
   (let* (((Job $db $_cache) $g)
          ((Spine $head $args) (lean:spine $db $f ())))
     (case $head
       (((Global $_name $_s $_us $_type (Recursor $_block $_p $n $i $_k))
         (if (== (size-atom $args) (+ $n $i))
             (lean:rec-step $g $ctx $f $x $head $args)
             (lean:reduce-app $g $ctx (lean:resume $db $f) $x)))
        ($_ (lean:reduce-app $g $ctx (lean:resume $db $f) $x))))))

; Keep the equality that exposes a product. In particular a declaration
; with a reducible field type still needs its own typing evidence.
(= (lean:product $g $ctx $term)
   (let $t (lean:force $g $term)
     (case $t
       (((Pi $_label $a $b)
         (let (Typed (Sort $u) $p) (lean:head $g $ctx (lean:infer $g $ctx $term))
           (Product $a $b $u $p)))
        ($_ (let* (((Reduced $w $type $p) (lean:reduce $g $ctx $t))
                   ((Typed (Sort $u) $i) (lean:head $g $ctx (Typed $type $p)))
                   ((Product $a $b $v $j) (lean:product $g $ctx $w))
                   ((Typed $_t $k) (lean:fit $g $ctx (Typed (Sort $v) $j) (Sort $u))))
              (Product $a $b $u (lean:save $g $ctx ("Trans") ($i $k)))))))))

; Compare two fresh openings. Agreement means the telescope does not
; depend on this field. The reader checks the actual occurrence condition.
(= (lean:field-guard $g $ctx $guard $a $b)
   (if $guard
       (let $n (size-atom $ctx)
         (if (lean:same $g (+ $n 2) ($b (Local $n)) ($b (Local (+ $n 1))))
             ()
             (let (Typed $_t $p) (lean:check $g $ctx $a (Sort U0)) ($p))))
       ()))

(= (lean:walk-fields $g $ctx $guard $t $args)
   (if (== $args ()) (Walk $t ())
       (let* (((Product $a $b $_u $p) (lean:product $g $ctx $t))
              (($x $xs) (decons-atom $args))
              ($more (lean:field-guard $g $ctx $guard $a $b))
              ((Walk $stop $steps) (lean:walk-fields $g $ctx $guard ($b $x) $xs)))
         (Walk $stop (cons-atom $p (append $more $steps))))))

(= (lean:projections $tn $s $n $rest)
   (if (== $n 0) $rest
       (let $k (- $n 1)
         (lean:projections $tn $s $k (cons-atom (Proj $tn $k $s) $rest)))))

; For a structure that might live in Prop, the field and all earlier
; fields used by the remaining type must be propositions.
(= (lean:field-eq $g $ctx $tn $i $s $comparison)
   (let* (((Job $db $_cache) $g)
          ((Structure $name $np $ni $nf $_eta) (lean:get $db Fields $tn))
          (true (< $i $nf))
          ((Typed $st $r) (lean:head $g $ctx $comparison))
          ((Spine (Global $tn $_slot $ls $_t $_op) $args) (lean:spine $db $st ()))
          (true (== (size-atom $args) (+ $np $ni)))
          ((Typed (Sort $sl) $p) (lean:head $g $ctx (lean:infer $g $ctx $st)))
          ((Split $params $_inds) (lean:split $np $args))
          ((Global $_c $_m $_us $ty $_body) (lean:instance $db $name $ls))
          ($guard (not (lean:positive $sl)))
          ((Walk $f $ps) (lean:walk-fields $g $ctx false $ty $params))
          ((Walk $final $fs) (lean:walk-fields $g $ctx $guard $f (lean:projections $tn $s $i ())))
          ((Product $a $_b $_u $last) (lean:product $g $ctx $final))
          ((Typed (Sort $fl) $q) (lean:head $g $ctx (lean:infer $g $ctx $a)))
          (true (or (not $guard) (lean:level-eq $fl U0)))
          ($refs (append ($p $r) (append $ps (append $fs ($last $q))))))
     (Typed $a (lean:save $g $ctx ("ProjEq" $i) $refs))))

(= (lean:project-step $g $ctx $tn $i $s)
   (let* (((Job $db $_cache) $g)
          ((Structure $ctor $np $_ni $nf $_eta) (lean:get $db Fields $tn))
          ((Spine $head $args) (lean:spine $db $s ())))
     (case $head
       (((Global $ctor $_slot $_us $_t $_op)
         (let* ((true (== (size-atom $args) (+ $np $nf)))
                ((Typed $t $p) (lean:infer $g $ctx (Proj $tn $i $s)))
                ($v (index-atom $args (+ $np $i)))
                ((Typed $_v $d) (lean:check $g $ctx $v $t)))
           (Reduced $v $t (lean:save $g $ctx ("ProjBeta") ($p $d)))))
        ($_ (let* (((Reduced $w $t $p) (lean:reduce $g $ctx (lean:force $g $s)))
                   ((Typed $type $id) (lean:field-eq $g $ctx $tn $i $s (Typed $t $p))))
              (Reduced (Proj $tn $i $w) $type $id)))))))

; Compare a structure with its reconstruction only when the other
; head is the structure's constructor. Its fields may still need
; conversion, for example when they are named projection functions.
(= (lean:struct-side $g $ctx $x $y)
   (let* (((Job $db $_cache) $g)
          ((Spine $ctor $args) (lean:spine $db $y ()))
          ((Global $name $_i $ls $_ct $_o) $ctor)
          ($tn (lean:get $db ConstructorOf $name))
          ((Structure $name $np 0 $nf true) (lean:get $db Fields $tn))
          (true (> $nf 0))
          (true (== (size-atom $args) (+ $np $nf)))
          ((Spine $lhs $_xs) (lean:spine $db $x ()))
          (false (== $ctor $lhs))
          ((Typed $t $i) (lean:head $g $ctx (lean:infer $g $ctx $x)))
          ((Spine (Global $tn $_s $ls $_ft $_kind) $params) (lean:spine $db $t ()))
          (true (== (size-atom $params) $np))
          ($rebuilt (lean:apps $ctor (append $params (lean:projections $tn $x $nf ()))))
          ((Typed $_ty $j) (lean:check $g $ctx $rebuilt $t))
          ($eta (lean:save $g $ctx ("StructEta") ($i $j)))
          ((Typed $_a $rest) (lean:fit $g $ctx (lean:compare $g $ctx $rebuilt $y) $t)))
     (Typed $t (lean:save $g $ctx ("Trans") ($eta $rest)))))

(= (lean:struct-eq $g $ctx $x $y)
   (lean:otherwise (|-> () (lean:struct-side $g $ctx $x $y))
     (|-> () (let (Typed $t $i) (lean:struct-side $g $ctx $y $x)
               (Typed $t (lean:save $g $ctx ("Symm") ($i)))))))

; An application only checks the argument against the domain when it
; has exposed the operator's type. The codomain is a native function.
(= (lean:app-eq $g $ctx $f $h $x $y)
   (let* (((Typed (Pi $l $a $b) $i) (lean:head $g $ctx (lean:compare $g $ctx $f $h)))
          ((Typed $_a $j) (if (== $x $y) (lean:check $g $ctx $x $a)
                              (lean:fit $g $ctx (lean:compare $g $ctx $x $y) $a))))
     (Typed ($b $x) (lean:save $g $ctx ("App") ($i $j)))))

(= (lean:binder-eq $g $ctx $kind $label $a $c $b $d)
   (let* (((Typed (Sort $u) $i) (lean:head $g $ctx (lean:compare $g $ctx $a $c)))
          ($n (size-atom $ctx))
          ($x (Local $n))
          ($more (cons-atom $a $ctx))
          ($body (lean:compare $g $more ($b $x) ($d $x))))
     (case $kind
       ((Lam (let (Typed $t $j) $body
               (Typed (Pi $label $a (lean:abstract $n $t))
                      (lean:save $g $ctx ("Lam") ($i $j)))))
        (Pi (let (Typed (Sort $v) $j) (lean:head $g $more $body)
              (Typed (Sort (UIMax $u $v))
                     (lean:save $g $ctx ("Pi") ($i $j)))))))))

(= (lean:congruent $g $ctx $a $b)
   (case (Pair $a $b)
     (((Pair (Local $i) (Local $j))
       (let* ((true (== $i $j))
              ($index (- (size-atom $ctx) (+ $i 1)))
              (true (>= $index 0)))
         (Typed (index-atom $ctx $index)
                (lean:save $g $ctx ("Var" $index) ()))))
      ((Pair (Sort $u) (Sort $v))
       (let true (lean:level-eq $u $v)
         (Typed (Sort (US $u)) (lean:save $g $ctx
           ("SortEq" (lean:level-code $u) (lean:level-code $v)) ()))))
      ((Pair (Global $c $i $ls $t $left) (Global $d $j $ms $s $right))
       (let true (== $c $d)
         (lean:global-eq $g $ctx $c $i $ls $ms $t)))
      ((Pair (Proj $tn $i $x) (Proj $tn $i $y))
       (lean:field-eq $g $ctx $tn $i $x (lean:compare $g $ctx $x $y)))
      ((Pair (App $f $x) (App $h $y))
       (lean:app-eq $g $ctx $f $h $x $y))
      ((Pair (Lam $l $A $p) (Lam $_r $C $q))
       (lean:binder-eq $g $ctx Lam $l $A $C $p $q))
      ((Pair (Pi $l $A $p) (Pi $_r $C $q))
       (lean:binder-eq $g $ctx Pi $l $A $C $p $q))
      ($_ (empty)))))

; Discharge conversion by transitivity in the common type. The two
; directions transport different operands.
(= (lean:reduce-left $g $ctx $a $b)
   (let* (((Reduced $w $t $i) (lean:reduce $g $ctx $a))
          ((Typed $_t $j) (lean:fit $g $ctx (lean:compare $g $ctx $w $b) $t)))
     (Typed $t (lean:save $g $ctx ("Trans") ($i $j)))))

(= (lean:reduce-right $g $ctx $a $b)
   (let* (((Reduced $w $t $i) (lean:reduce $g $ctx $b))
          ((Typed $u $j) (lean:compare $g $ctx $a $w))
          ((Typed $_u $k) (lean:fit $g $ctx (Typed $t $i) $u))
          ($r (lean:save $g $ctx ("Symm") ($k))))
     (Typed $u (lean:save $g $ctx ("Trans") ($j $r)))))

(= (lean:otherwise $first $next)
   (case (collapse ($first))
     ((($x) $x)
      (() ($next)))))

; Eta checks both the domain and the body at a common fresh neutral.
(= (lean:eta $g $ctx $a $b $f)
   (let* (((Typed (Pi $name $u $v) $p) (lean:head $g $ctx (lean:infer $g $ctx $f)))
          ($n (size-atom $ctx))
          (true (lean:same $g $n $a $u))
          ($x (Local $n))
          (true (lean:same $g (+ 1 $n) ($b $x) (App $f $x))))
     (Typed (Pi $name $u $v) (lean:save $g $ctx ("Eta") ($p)))))

; Equal propositions are insufficient. Prove that the common type is
; in Prop and that each of the two terms inhabits it.
(= (lean:irrelevant $g $ctx $a $b)
   (let* (((Typed $t $i) (lean:infer $g $ctx $a))
          ((Typed $_s $p) (lean:check $g $ctx $t (Sort U0)))
          ((Typed $_u $j) (lean:check $g $ctx $b $t)))
     (Typed $t (lean:save $g $ctx ("ProofIrrel") ($p $i $j)))))

(= (lean:extensional $g $ctx $a $b)
   (case (Pair $a $b)
     (((Pair (Sort $_u) $_y) (empty))
      ((Pair $_x (Sort $_v)) (empty))
      ((Pair (Pi $_n $_d $_f) $_y) (empty))
      ((Pair $_x (Pi $_m $_e $_g)) (empty))
      ($_ (lean:otherwise
            (|-> () (case (Pair $a $b)
              (((Pair (Lam $_n $A $f) $t) (lean:eta $g $ctx $A $f $t))
               ((Pair $t (Lam $_n $A $f))
                (let (Typed $type $p) (lean:eta $g $ctx $A $f $t)
                  (Typed $type (lean:save $g $ctx ("Symm") ($p)))))
               ($_ (empty)))))
            (|-> () (lean:otherwise (|-> () (lean:irrelevant $g $ctx $a $b))
                                    (|-> () (lean:otherwise (|-> () (lean:unit-eq $g $ctx $a $b))
                                                            (|-> () (lean:struct-eq $g $ctx $a $b)))))))))))

; Once a redex has to be exposed, choose a side deterministically.
; Trying every interleaving of reductions repeats the same comparisons.
; An application can saturate a recursor or supply an argument to a
; lambda. Otherwise it can step exactly when its head can, including a
; projection that returns a function.
(= (lean:redex $g $e)
   (case $e
     (((Global $_c $_slot $_us $_t (Definition $_i $_v)) true)
      ((Proj $tn $_i $s)
       (let* (((Job $db $_cache) $g)
              ((Structure $name $_np $_ni $_nf $_eta) (lean:get $db Fields $tn))
              ((Spine $head $_args) (lean:spine $db $s ())))
         (case $head
           (((Global $name $_slot $_us $_t $_kind) true)
            ($_ (lean:redex $g (lean:resume $db $s)))))))
      ((App $f $x)
       (let* (((Job $db $_cache) $g)
              ((Spine $head $args) (lean:spine $db $f ($x))))
         (case $head
           (((Lam $_l $_d $_b) true)
            ((Global $r $_s $_ls $_type (Recursor $_z $_p $n $i $choice))
             (if (> (size-atom $args) (+ $n $i))
                 (let* (($major (index-atom $args (+ $n $i)))
                        ((Spine $m $_) (lean:spine $db $major ())))
                   (case (collapse (let (Global $c $_a $_u $_d $_o) $m
                                     (lean:get $db Arm (At $r $c))))
                     ((() (or (not (== $choice None)) (lean:redex $g (lean:resume $db $major))))
                      ($_ true))))
                 false))
            ($_ (lean:redex $g $head))))))
      ($_ false))))

; A delayed application can denote the same term with a different
; environment. Compare under binders before unfolding its head. If the
; readings coincide, one reflexive derivation supplies both endpoints.
(= (lean:convert $g $ctx $a $b)
   (if (== $a $b) (lean:congruent $g $ctx $a $b)
       (if (lean:same $g (size-atom $ctx) $a $b) (lean:infer $g $ctx $a)
           (case (Pair $a $b)
             (((Pair (Global $c $i $ls $_t $_l) (Global $d $j $ms $_u $_r))
               (if (and (== $c $d) (lean:same-levels $ls $ms))
                   (lean:congruent $g $ctx $a $b)
                   (lean:expose $g $ctx $a $b)))
              ($_ (lean:expose $g $ctx $a $b)))))))

(= (lean:expose $g $ctx $a $b)
   (if (lean:redex $g $a)
       (lean:reduce-left $g $ctx $a $b)
       (if (lean:redex $g $b)
           (lean:reduce-right $g $ctx $a $b)
           (lean:otherwise (|-> () (lean:congruent $g $ctx $a $b))
                           (|-> () (lean:extensional $g $ctx $a $b))))))

; Inference compares a term with itself. Force it once and use a single
; copy as the cache key. Other comparisons keep both endpoints. The
; telescope belongs to the key in either case.
; Failed searches leave no entry, including failures at the work limit.
(= (lean:compare $g $ctx $a $b)
   (let* (((Job $_db $cache) $g)
          ($same (== $a $b))
          ($key (if $same (TypeOf $a) (Compare $a $b))))
     (case (collapse (match $cache (answer $ctx $key $result) $result))
       ((($cached) $cached)
        (() (let* (($_work (lean:spend $g))
                   ((Typed $t $i)
                    (if $same
                        (let $form (lean:force $g $a) (lean:congruent $g $ctx $form $form))
                        (lean:convert $g $ctx (lean:force $g $a) (lean:force $g $b))))
                   ($_keep (add-atom $cache (answer $ctx $key (Typed $t $i)))))
              (Typed $t $i)))))))
