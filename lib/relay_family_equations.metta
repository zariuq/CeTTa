; Compile constructor clauses in a fixed mathematical signature.
; Open a scoped cut together with its slots, in telescope order. No
; object variable is printed as a name and read back for substitution.
!(import-as! &self equations eqs)
!(import! &self pattern)
(= (tel:var $site $i)
   (scope:make $site (Bound (- (pattern:width $site) (+ $i 1)))))
; Build the enclosing scope once for all the slots. Reopening just
; this row suffices when a caller needs only fresh variables.
(= (tel:slots $w)
   (let* (($site (eqs:site $w))
          ($vars (map-atom (range-atom 0 $w) $i (tel:var $site $i))))
     (eqs:node $site Slots $vars)))
; Store the slot layout under the same binders as the expression.
; Only reopening the package allocates fresh logical variables.
(= (tel:pack $site)
   (let $slots (tel:slots (pattern:width $site))
     (eqs:node $site Packed ($slots $site))))
(= (tel:open $site) (scope:fresh (tel:pack $site)))
(= (tel:fill $package $values)
   (let (Packed $vars $body) (scope:fresh $package)
     (unify $vars $values $body Outside)))
(= (tel:inst $term $subst)
   (tel:fill (tel:pack $term) $subst))
(= (tel:cut $xs $body)
   (let $whole (scope:generalize (quote (Packed $xs $body)))
     (case (scope:view $whole)
       (((Children ($tag $slots $inside))
          (if (== (size-atom $xs) (pattern:width $whole)) $inside Escaped))
        ($bad InvalidScope)))))
(= (tel:spine $site)
   (case (scope:view $site)
      (((Children ($op $A $B))
         (if (== (scope:view $op) (Leaf Pi))
             (let (Telescope $args $end) (tel:spine $B)
                (Telescope (cons-atom $A $args) $end))
             (Telescope () $site)))
       ($other (Telescope () $site)))))

(= (tel:slice $xs $start $stop)
   (map-atom (range-atom $start $stop) $i (index-atom $xs $i)))
(= (tel:take $xs $n) (tel:slice $xs 0 $n))
(= (tel:drop $xs $n) (tel:slice $xs $n (size-atom $xs)))
(= (tel:apply $term $args)
   (if (== $args ())
       (case $term (((Contextual 0 $body) $body) ($bad InvalidScope)))
       (tel:inst $term (cons-atom Slots $args))))
(= (tel:fresh $count)
   (if (== $count 0) ()
      (cdr-atom (scope:fresh (tel:slots $count)))))
; Scope both sides together before collecting the answers. Each clause
; keeps its own slots, including repeated uses and any free right side
; variable. This is a bag. Two copies of a clause remain two copies.
(= (tel:row $sp $name $n)
   (let* (($lhs (cons-atom $name (tel:fresh $n)))
          ($row (match $sp (= $lhs $term) (quote (Clause $lhs $term)))))
     (scope:generalize $row)))
(= (tel:clauses $sp $name $n)
   (answers:values (reify (tel:row $sp $name $n))))

; Select just the single, linear case. The head must account for
; every slot, once, in telescope order.
(= (tel:clause $sp $name $n)
   (let* ((($site) (tel:clauses $sp $name $n))
          ((Contextual $width $_) $site)
          (True (== $width $n))
          ((Children ($_tag $head $body)) (scope:view $site))
          ((Children $parts) (scope:view $head))
          ((Children $slots) (scope:view (tel:slots $n)))
          (True (== (cdr-atom $slots) (cdr-atom $parts))))
     (Equation $body)))

(= (tel:discharge $prefix $cut)
   (let* (($n (pattern:width $cut)) ($p (size-atom $prefix))
          ($out (foldl-atom (range-atom $p $n) $cut $acc $i
                 (eqs:abs (eqs:site (- (+ $p $n) (+ 1 $i))) $acc))))
      (tel:apply $out $prefix)))
(= (tel:bind $vars $start $body)
   (tel:discharge (tel:take $vars $start) (tel:cut $vars $body)))

; Constructor methods quantify over exactly the fields of the declaration,
; even if some fields are unused. The caller supplies the earlier domains.
(= (tel:products $types $body)
   (let $n (size-atom $types)
     (foldl-atom (range-atom 0 $n) $body $b $k
       (let $a (index-atom $types (- $n (+ $k 1))) (eqs:node $a Pi ($a $b))))))
(= (tel:forall $types $body)
   (case (tel:products $types $body)
     (((Contextual 0 $T) $T) ($other InvalidTelescope))))
(= (tel:split $remaining $site)
   (if (== $remaining 0) (Telescope () $site)
     (case (scope:view $site)
       (((Children ($op $A $B))
          (if (== (scope:view $op) (Leaf Pi))
             (case (tel:split (- $remaining 1) $B)
               (((Telescope $args $end) (Telescope (cons-atom $A $args) $end))
                ($bad $bad)))
             ShortTelescope))
        ($bad ShortTelescope)))))
(= (tel:app $head $args) (if (== $args ()) $head (cons-atom $head $args)))
(= (tel:args $t)
    (if (== (get-metatype $t) Expression)
        (if (== $t ()) () (cdr-atom $t)) ()))
(= (tel:head $t)
    (if (== (get-metatype $t) Expression)
        (if (== $t ()) Empty (car-atom $t)) $t))

; The shared arguments precede the indices and the discriminant.
; The motive retains the entire codomain, including any later Pi.
(= (ind:context $name $F $count $params $width $sig)
   (if (<= $width $count) MissingScrutinee
     (case (tel:split $width (Contextual 0 $sig))
       (((Telescope $types $out)
          (let* (($p (- $width (+ $count 1)))
                 ($xs (tel:fresh $width))
                 ($shared (tel:take $xs $p))
                 ($indices (tel:slice $xs $p (- $width 1)))
                 ($major (index-atom $types (- $width 1)))
                 ($subject (tel:apply $major (tel:take $xs (- $width 1))))
                 ($args (tel:args $subject)))
            (if (and (== (tel:head $subject) $F) (== (size-atom $args) (+ $params $count)))
               (let* (($ps (tel:take $args $params)) ($is (tel:drop $args $params)))
                 (case (tel:cut $shared (cons-atom Params $ps))
                    (((Contextual $n $ps-body)
                       (if (== $is $indices)
                         (quote (Context $name $shared $ps $types $out $xs))
                         WrongIndices))
                     ($bad VaryingParameters))))
               WrongFamily)))
        ($bad $bad)))))

(= (ind:branch (Context $name $prefix $ps $types $out $xs) ($ctor $sig $fields))
   (let* (((Telescope $all $end) (tel:spine (Contextual 0 $sig)))
          ($n (size-atom $ps)) ($p (size-atom $prefix))
          ($fs (tel:drop $all $n)) ($k (size-atom $fs))
          ($vars (tel:fresh $k))
          ($args (eqs:append $ps $vars))
          ($slots (eqs:append $prefix $vars))
          ($ds (map-atom (range-atom 0 $k) $i
                 (let $T (tel:apply (index-atom $fs $i) (tel:take $args (+ $n $i)))
                   (tel:cut (tel:take $slots (+ $p $i)) $T))))
          ($local (eqs:append (tel:take $types $p) $ds))
          ($result (tel:apply $end $args))
          ($indices (tel:drop (tel:args $result) $n))
          ($major (tel:app $ctor $args))
          ($inputs (eqs:append $prefix (eqs:append $indices (cons-atom $major ()))))
          ($target (tel:apply $out $inputs)))
      (quote (Branch $ctor $slots $local $fields $inputs $target))))

(= (ind:fit $expected $slots $row)
   (case $row
     (((Record (= $lhs $rhs))
        (if (== (scope:generalize $expected) (scope:generalize $lhs))
           (unify $lhs $expected (tel:cut $slots $rhs) Miss)
           Miss))
      ($bad Miss))))

; Each field containing recursive positions contributes one hypothesis.
; A data component contributes none, not a dummy projection.
(= (ind:paths $p $fields)
   (let* (($ks (cdr-atom $fields))
          ($n (size-atom $ks))
          ($positions (filter-atom (range-atom 0 $n) $i
                        (not (== (index-atom $ks $i) Data)))))
     (map-atom (range-atom 0 (size-atom $positions)) $j
       (let $i (index-atom $positions $j)
         (At (+ $p $i) (+ (+ $p $n) $j) (index-atom $ks $i))))))
(= (ind:project $site $op $shape $other $ih)
   (if (== $shape Data) NotChild
       (Along $shape (if (== $other Data) $ih (eqs:node $site $op ($ih))))))

(= (ind:path $paths $site)
   (case (scope:view $site)
     (((Bound $i)
        (let $w (pattern:width $site)
          (foldl-atom $paths NotChild $old (At $field $ih $shape)
            (if (== (+ $i $field) (- $w 1))
                (Along $shape (tel:var $site $ih)) $old))))
      ((Children ($op $a $b))
        (case ((scope:view $op) (ind:path $paths $a))
          ((((Leaf App) (Along (Each $next) $ih))
              (Along $next (eqs:node $site App ($ih $b))))
           ($bad NotChild))))
      ((Children ($op $a))
        (case ((scope:view $op) (ind:path $paths $a))
          ((((Leaf Fst) (Along (Components $l $r) $ih))
              (ind:project $site Fst $l $r $ih))
           (((Leaf Snd) (Along (Components $l $r) $ih))
              (ind:project $site Snd $r $l $ih))
           ($bad NotChild))))
      ($bad NotChild))))

; A method drops the written indices when it calls its hypothesis.
; The live call evaluates them, so even a definitionally unused index
; must pass the structural descent check on all of its subterms.
(= (ind:recursive $site $p $arity $paths $args)
   (if (and (== (size-atom $args) $arity)
            (foldl-atom $args True $ok $arg
               (case $arg (((Contextual $n $body) $ok) ($bad False)))))
      (let $prefix (map-atom (range-atom 0 $p) $i (tel:var $site $i))
        (if (== $prefix (tel:take $args $p))
           (case (ind:path $paths (index-atom $args (- $arity 1)))
             (((Along Child $ih) $ih) ($bad NotChild)))
           ChangedParameters))
      WrongArity))

(= (ind:other $prior $mode $site $head $op $args $xs)
   (case (eqs:arity $prior $op)
     ((Unknown (if (== $args $xs) $site (eqs:node $site $op $xs)))
      ($arity (if (== $arity (size-atom $xs))
                (if (== $mode Live) (eqs:node $site $op $xs)
                    (eqs:node $site Ref (cons-atom $head $xs)))
                WrongArity)))))

; Pure eliminators receive syntax. Resolve calls in those operands
; to the admitted mathematical definition, not an equation dispatch.
(= (ind:held $head)
    (or (eqs:held $head)
       (case $head ((Ref True) (Ann True) (IndG True) (Unquote True) (CodeApp True) ($other False)))))

; Preserve ordinary dispatch on the live side. The statement of the
; equation refers to the compiled name. The method has no such name
; in scope: it may call only the hypotheses of recursive fields.
(= (ind:rewrite $prior $name $mode $site)
   (case (scope:view $site)
     (((Children $parts)
        (let ($head $args) (decons-atom $parts)
           (case (scope:view $head)
              (((Leaf $op)
                (if (== $op quote) Unsupported
                  (let* (($hold (ind:held $op))
                         ($inside (if (and (== $mode Live) $hold) Proof $mode))
                         ($xs (map-atom $args $child (ind:rewrite $prior $name $inside $child))))
                     (if (== $op $name)
                         (case $mode
                           ((Proof (eqs:node $site Ref (cons-atom $head $xs)))
                            (Live (eqs:node $site $op $xs))
                            ((Step $p $arity $paths) (ind:recursive $site $p $arity $paths $xs))))
                         (ind:other $prior $mode $site $head $op $args $xs)))))
               ($bad Unsupported)))))
      ((Leaf $v) (if (== $v $name) Unsupported $site))
      ((Bound $i) $site)
      ($bad Unsupported))))

(= (ind:arm $prior $name $p (Branch $ctor $vars $types $fields $inputs $T) $rhs)
   (let* (($paths (ind:paths $p $fields))
          ($all (eqs:append $vars (tel:fresh (size-atom $paths))))
          ($arity (size-atom $inputs))
          ($source (if (== $paths ()) $rhs (tel:cut $all (tel:apply $rhs $vars))))
          ($step (ind:rewrite $prior $name (Step $p $arity $paths) $source))
          ($actual (ind:rewrite $prior $name Live $rhs))
          ($stated (ind:rewrite $prior $name Proof $rhs)))
     (case ($step $actual $stated)
       ((((Contextual $a $u) (Contextual $b $v) (Contextual $c $w))
         (let* (($method (tel:discharge (tel:take $vars $p) $step))
                ($lhs (cons-atom $name $inputs))
                ($live (tel:apply $actual $vars))
                ($proof (tel:apply $stated $vars))
                ($ref (cons-atom Ref $lhs))
                ($goal (quote (Id $T $ref $proof)))
                ($claim (tel:forall $types (tel:cut $vars $goal)))
                ($refl (tel:discharge () (eqs:node $stated Refl (cons-atom $stated ())))))
           (quote (Arm (Case $ctor $method) (Record (= $lhs $live)) (Has $refl $claim)))))
        ($bad Nonstructural)))))

(= (ind:label $row)
   (case $row
     (((Record (= $lhs $rhs))
       (let $args (tel:args $lhs)
         (if (== $args ()) ()
           (let $key (tel:head (index-atom $args (- (size-atom $args) 1)))
             (if (== (get-metatype $key) Symbol) $key ())))))
      ($bad ()))))

; Sort closed label/position pairs by structural order. Sorting the
; equations would move free slots into a collection. The second sort
; restores declaration order, including multi-digit numeric positions.
(= (ind:sort $pairs) (answers:values (reify (superpose $pairs))))
(= (ind:positions $names $is)
   (ind:sort (map-atom $is $i
       (let $name (index-atom $names $i) (quote ($name $i))))))
(= (ind:order $ctors $rows)
   (let* (($is (range-atom 0 (size-atom $ctors)))
          ($names (map-atom $ctors ($op $T $fields) $op))
          ($keys (map-atom $rows $row (ind:label $row))))
     (if (== $names $keys) $rows
        (let* (($want (ind:positions $names $is)) ($given (ind:positions $keys $is))
               ($pairs (map-atom $is $i
                  (let* ((($a $j) (index-atom $want $i))
                         (($b $k) (index-atom $given $i)))
                    (if (== $a $b) (quote ($j $k)) (quote ($j Missing)))))))
           (map-atom (ind:sort $pairs) ($j $k)
              (if (== $k Missing) Missing (index-atom $rows $k)))))))

(= (ind:choose $prior $name $p $branch $row)
   (let (Branch $ctor $vars $types $fields $inputs $T) $branch
     (let $body (ind:fit (cons-atom $name $inputs) $vars $row)
       (case $body
         (((Contextual $n $t) (ind:arm $prior $name $p $branch $body))
          (Escaped ExtraVariable)
          ($bad Coverage))))))

(= (ind:abstract $F (Context $_name $prefix $ps $_types $out $xs) $methods)
   (let* (($p (size-atom $prefix)) ($last (- (size-atom $xs) 1))
          ($domain (cons-atom Params $ps))
          ($motive (tel:bind $xs $p (tel:apply $out $xs)))
          ($cases (cons-atom Cases $methods))
          ($indices (cons-atom Indices (tel:slice $xs $p $last)))
          ($x (index-atom $xs $last)))
     (tel:bind $xs 0 (quote (IndG $F $domain $motive $cases $indices $x)))))

(= (ind:build $F $sig $context $arms)
   (let* (((Context $name $_prefix $_ps $_types $_out $xs) $context)
          ($arity (size-atom $xs))
          ($methods (map-atom $arms (Arm $a $b $c) $a))
          ($value (ind:abstract $F $context $methods))
          ($rows (map-atom $arms (Arm $a $b $c) $b))
          ($laws (map-atom $arms $arm (ind:law $name $arm)))
          ($head (quote (Record (: $name $sig))))
          ($def (quote (Record (: $name (Definition $sig $value)))))
          ($group (cons-atom $head (eqs:append $rows (cons-atom $def ())))))
      (quote (Compiled (Arity $name $arity) $group $laws))))

(= (ind:finish $F $sig $context $arms)
   (let $ok (foldl-atom $arms Ready $state $arm
               (case $arm (((Arm $c $r $l) $state) ($why $why))))
     (if (== $ok Ready) (ind:build $F $sig $context $arms) $ok)))

(= (ind:group $prior $F $description $spec $rows)
   (case (ind:layout $prior $F $description $spec $rows)
     (((Layout $sig $context $ctors $ordered)
        (let (Context $name $prefix $ps $types $out $xs) $context
          (let $arms (map-atom (range-atom 0 (size-atom $ctors)) $i
                  (ind:choose $prior $name (size-atom $prefix)
                    (ind:branch $context (index-atom $ctors $i)) (index-atom $ordered $i)))
            (ind:finish $F $sig $context $arms))))
      ($why $why))))

; A law is checked in the same admission as the definition. Its body
; retains every written call and index, including those absent from an IH.
(= (ind:law $name (Arm (Case $ctor $method) $row (Has $term $T)))
   (let* (($suffix (str:concat "." (str:symbol->string $ctor)))
          ($id (str:string->symbol (str:concat (str:symbol->string $name) $suffix))))
     (quote (Record (: $id (Opaque $T $term))))))

(= (ind:layout $prior $F (Inductive $n $kind $constructors) $spec $rows)
   (case $spec
     (((Record (: $name $sig))
       (if (and (== (get-metatype $name) Symbol) (pattern:closed $sig))
         (if (str:starts-with (str:symbol->string $name) "rec.")
           (let* (($ctors (cdr-atom $constructors))
                  ((Telescope $args $sort) (tel:spine (Contextual 0 $kind)))
                  ($count (- (size-atom $args) $n)))
             (if (== (size-atom $ctors) (size-atom $rows))
               (let $width (if (== $rows ())
                      (let (Telescope $ds $out) (tel:spine (Contextual 0 $sig)) (size-atom $ds))
                      (case (car-atom $rows)
                        (((Record (= $lhs $rhs)) (size-atom (tel:args $lhs)))
                         ($other 0))))
                 (if (== (eqs:arity $prior $name) Unknown)
                   (case (eqs:link (Header $prior) (Contextual 0 $sig) True)
                     (((Contextual 0 $type)
                        (let $context (ind:context $name $F $count $n $width $type)
                          (case $context
                            (((Context $label $prefix $ps $types $out $xs)
                               (Layout $type $context $ctors (ind:order $ctors $rows)))
                             ($why $why)))))
                      ($bad BadSignature)))
                   DuplicateName))
               Coverage))
           ReservedName)
         BadSignature))
      ($bad MissingSignature))))

(= (ind:advance $base $state $item)
   (case $state
     (((Groups $prior $out)
       (case $item
         (((On $F $source)
           (case (module:query $base (quote (type:induction $F)))
             (((Answers ((Induction $id $info)))
               (if (and (== (tel:head $source) Source) (> (size-atom (tel:args $source)) 0))
                 (let ($spec $rows) (decons-atom (tel:args $source))
                    (case (ind:group $prior $F $info $spec $rows)
                      (((Compiled $arity $block $laws)
                          (Groups (cons-atom $arity $prior)
                            (cons-atom (eqs:append $block $laws) $out)))
                       ($bad (NotTranslated $bad)))))
                 (NotTranslated MissingSignature)))
              ($bad (NotTranslated UnknownFamily)))))
          ($other (NotTranslated ExpectedGroup)))))
      ($why $why))))

(= (ind:basis $base)
   (let* (((Answers ($ds)) (module:query $base (quote (type:declarations))))
          ($local (filter-atom (cdr-atom $ds) (: $x $v) (not (== $x Nat)))))
      (map-atom $local $e (quote (Record $e)))))

; Keep the mathematical basis, not arbitrary pre-existing equations.
; All requested groups become available together after one admission.
(= (ind:document $base $items)
   (if (and (== (get-metatype $items) Expression) (not (== $items ())))
     (case (foldl-atom $items (Groups () ()) $st $one (ind:advance $base $st $one))
       (((Groups $prior $out)
          (let* (($prefix (ind:basis $base))
                 ($body (foldl-atom $out () $tail $group (eqs:append $group $tail))))
            (cons-atom Source (eqs:append $prefix $body))))
        ($bad $bad)))
     (NotTranslated ExpectedGroup)))

(= (ind:library $base $items)
   (let $body (ind:document $base $items)
     (if (== (tel:head $body) Source) (module:install $body) $body)))
(= (ind:translate $base $F $source)
   (ind:document $base (quote ((On $F $source)))))
(= (ind:install $base $F $source)
   (ind:library $base (quote ((On $F $source)))))

; For a goal g(x) = x, lift every recursive hypothesis through the
; constructor. The kernel checks that g actually respects each case.
; Indices for the recursive call come from the child's own domain.
(= (ind:change $prefix $n $out $slots $types $all (At $i $j Child))
   (let* (($v (index-atom $slots $i))
          ($domain (tel:apply (index-atom $types $i) (tel:take $slots $i)))
          ($is (tel:drop (tel:args $domain) $n))
          ($args (eqs:append $prefix (eqs:append $is (cons-atom $v ()))))
          ((Id $A $from $to) (tel:apply $out $args))
          (True (== $domain $A)) (True (== $v $to))
          ($place (+ $n (- $i (size-atom $prefix))))
          ($proof (index-atom $all $j)))
     (quote (Change $place $domain $from $v $proof))))

(= (ind:replace $args $i $value)
   (eqs:append (tel:take $args $i) (cons-atom $value (tel:drop $args (+ $i 1)))))

; J changes one field at a time. No equality of the endpoints alone
; can substitute for equality of the two subterms.
(= (ind:lift $C $T $start $all (Along $args $proof) (Change $i $A $from $to $ih))
   (let* (($vars (tel:fresh 2))
          ($slot (car-atom $vars))
          ($vary (tel:app $C (ind:replace $args $i $slot)))
          ($motive (tel:bind (eqs:append $all $vars) (size-atom $all) (quote (Id $T $start $vary))))
          ($next (ind:replace $args $i $to)))
     (quote (Along $next (J $A $from $motive $proof $to $ih)))))

(= (ind:congruence-case (Context $_ $prefix $ps $_types $out $_xs)
                       (Branch $C $slots $domains $fields $inputs (Id $T $_lhs $rhs)))
   (let* (($p (size-atom $prefix))
          ($v (index-atom $inputs (- (size-atom $inputs) 1)))
          (True (== $v $rhs))
          ($paths (ind:paths $p $fields))
          ($all (eqs:append $slots (tel:fresh (size-atom $paths))))
          ($changes (map-atom $paths $path
                      (ind:change $prefix (size-atom $ps) $out $slots $domains $all $path)))
          (True (== (size-atom $changes) (size-atom $paths)))
          ($args (foldl-atom $changes (tel:args $v) $before (Change $i $_A $u $_v $_ih)
                   (ind:replace $before $i $u)))
          ($start (tel:app $C $args))
          ((Along $_after $proof) (foldl-atom $changes (quote (Along $args (Refl $start)))
              $part $change (ind:lift $C $T $start $all $part $change)))
          ($method (tel:bind $all $p $proof)))
      (quote (Case $C $method))))

(= (ind:congruence $m $T)
   (let* (((Telescope $domains $_goal) (tel:spine (Contextual 0 $T)))
          ($arity (size-atom $domains))
          (True (> $arity 0))
          ($last (index-atom $domains (- $arity 1)))
          ($F (tel:head (tel:apply $last (tel:fresh (- $arity 1)))))
          (True (== (get-metatype $F) Symbol))
          ((Answers ((Induction $_f (Inductive $n $kind $ctors))))
            (module:query $m (quote (type:induction $F))))
          ((Telescope $args $_level) (tel:spine (Contextual 0 $kind)))
          ($width (- (size-atom $args) $n))
          ($context (ind:context Proof $F $width $n $arity $T))
          ((Context $_label $_prefix $_ps $_types $_out $_xs) $context)
          ($methods (map-atom (cdr-atom $ctors) $row
                      (ind:congruence-case $context (ind:branch $context $row))))
          (True (== (size-atom (cdr-atom $ctors)) (size-atom $methods))))
     (ind:abstract $F $context $methods)))
