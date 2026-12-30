; Compile two ordinary, non-overlapping equations for primitive
; recursion on Nat. The suffix of the telescope becomes the motive,
; so the induction hypothesis can be a function. The rec. namespace
; avoids dispatch to builtins. No arbitrary Space equation becomes
; a rule of conversion.
!(import! &self pattern)
(= (eqs:root) (quote (Contextual 0 ())))
(= (eqs:deeper (Contextual $n $body))
   (let $m (+ $n 1) (quote (Contextual $m (lam $body)))))
(= (eqs:symbol $site $name) (scope:make $site (Leaf $name)))
(= (eqs:node $site $head $args)
   (scope:make $site (Children (cons-atom (eqs:symbol $site $head) $args))))
(= (eqs:abs $site $body) (eqs:node $site Lam (cons-atom $body ())))
; An empty site needs just the nested binders and their final count.
; No intermediate body is inspected while making this telescope.
(= (eqs:site $width)
   (let* (($levels (range-atom 0 $width))
          ($n (size-atom $levels))
          ($body (foldl-atom $levels () $inside $_ (quote (lam $inside)))))
     (quote (Contextual $n $body))))
(= (eqs:close $body)
   (let $n (pattern:width $body)
     (foldl-atom (range-atom 0 $n) $body $inside $i
       (eqs:abs (eqs:site (- $n (+ $i 1))) $inside))))

; The generalizer numbers slots by their first appearance in the
; complete clause, with inner binders accounted for by the signature.
(= (eqs:lhs $name $site $v)
   (case (scope:view $site)
     (((Children $parts)
        (let* (($head (car-atom $parts)) ($args (cdr-atom $parts))
               ($n (pattern:width $site)))
          (if (or (== $args ()) (not (== $head (eqs:symbol $site $name)))) BadHead
            (let* (($xs (cdr-atom $args)) ($m (size-atom $xs))
                   ($expected (map-atom (range-atom 0 $m) $j
                               (scope:make $site (Bound (- $m (+ 1 $j)))))))
              (if (== $xs $expected)
                 (case (scope:view (car-atom $args))
                   (((Leaf zero) (if (== $m $n) (Base $m $v) ExtraVariable))
                    ((Children ($succ $pred))
                       (if (and (== $succ (eqs:symbol $site succ))
                                (and (== $n (+ $m 1)) (== (scope:view $pred) (Bound $m))))
                           (Step $m $v) BadStep))
                    ($bad BadPattern)))
                 NonlinearHead)))))
      ($x BadHead))))
(= (eqs:clause $name $row)
   (let $body (scope:generalize $row)
     (case (scope:view $body)
       (((Children ($op $lhs $rhs))
           (if (== (scope:view $op) (Leaf =)) (eqs:lhs $name $lhs $rhs) NotEquation))
        ($bad NotEquation)))))

(= (eqs:allowed $symbol)
   (case $symbol ((succ True) (Pair True) (Refl True) (Fst True) (Snd True)
                  (App True) ($other (eqs:held $other)))))

; Names in the prefix denote definitions in this same module. Earlier
; equations are called at full arity; only self-calls require a smaller
; first argument. No lookup in the caller's Space is involved.
(= (eqs:arity $prior $op)
   (foldl-atom $prior Unknown $old (Arity $head $n)
     (if (== $head $op) $n $old)))
(= (eqs:invoke $site $prior $name $m $step $op $args)
   (let $form (eqs:allowed $op)
     (if (or $form (== (eqs:arity $prior $op) (size-atom $args)))
       (let $xs (map-atom $args $a (eqs:expr $prior $name $m $step $a))
         (if $form (eqs:node $site $op $xs)
           (eqs:node $site Ref (cons-atom (eqs:symbol $site $op) $xs))))
       Unsupported)))

; Insert the induction hypothesis immediately after the predecessor,
; outside every trailing parameter and every binder in the method.
(= (eqs:expr $prior $name $m $step $source)
   (let* (($site (if $step (eqs:deeper $source) $source))
          ($index (- (pattern:width $source) 1)))
     (case (scope:view $source)
       (((Bound $i)
          (if (and $step (== $i $index))
              (scope:make $site (Bound (+ $index 1)))
              (scope:make $site (Bound $i))))
        ((Leaf $v)
          (if (or (or (== $v Nat) (== $v Bool))
                  (or (== $v zero) (or (== $v True) (== $v False))))
              (eqs:symbol $site $v) Unsupported))
        ((Children $parts)
          (let* (($head (car-atom $parts)) ($args (cdr-atom $parts)))
            (case (scope:view $head)
              (((Leaf $op)
                 (if (== $op $name)
                   (eqs:call $site $prior $name $m $step $index $args)
                   (eqs:invoke $site $prior $name $m $step $op $args)))
               ($bad Unsupported)))))
        ($bad InvalidScope)))))

(= (eqs:call $site $prior $name $m $step $index $args)
   ; The outer predecessor is below every intervening object binder.
   (if (and $step (== (size-atom $args) (+ $m 1)))
     (if (== (scope:view (car-atom $args)) (Bound $index))
       (foldl-atom (cdr-atom $args) (scope:make $site (Bound $index)) $ih $arg
          (let $body (eqs:expr $prior $name $m True $arg)
              (eqs:node $site App ($ih $body))))
       NotPredecessor)
     NotStructural))

(= (eqs:generate $prior $name $sig $motive $m $z $s)
   (let* (($base (eqs:expr $prior $name $m False $z))
          ($step (eqs:expr $prior $name $m True $s)))
      (case ($base $step)
         ((((Contextual $a $b) (Contextual $c $d))
            (let* (((Contextual 0 $mot) (eqs:abs (eqs:root) $motive))
                   ((Contextual 0 $start) (eqs:close $base))
                   ((Contextual 0 $next) (eqs:close $step)))
               (let $arity (+ $m 1)
                 (quote (Compiled $arity (: $name (Definition $sig
                  (fn arg (IndG Nat (Params) $mot
                      (Cases (Case zero $start) (Case succ $next))
                      (Indices) arg)))) $z $s)))))
          ($error UnsafeBody)))))

(= (eqs:both $prior $name $sig $m $z $s)
   (case (eqs:link (Header $prior) (Contextual 0 $sig) True)
     (((Contextual 0 $type)
        (case (scope:view (Contextual 0 $type))
          (((Children ((Contextual 0 Pi) (Contextual 0 Nat) $motive))
             (eqs:generate $prior $name $type $motive $m $z $s))
           ($bad ExpectedNatFunction))))
      ($bad BadSignature))))

; Read the scoped heads once. They determine the name and arity
; even when a consumer has no interpretation of the result type.
(= (eqs:group $prior $doc)
   (case $doc
     (((Source (Record (: $name $sig)) (Record $r) (Record $s))
        (if (== (get-metatype $name) Symbol)
          (if (str:starts-with (str:symbol->string $name) "rec.")
             (if (== (eqs:arity $prior $name) Unknown)
               (let* (($x (eqs:clause $name $r)) ($y (eqs:clause $name $s)))
                 (case ($x $y)
                   ((((Base $a $b) (Step $c $d))
                      (if (== $a $c) (quote (Clauses $name $sig $a $b $d)) ArityMismatch))
                    (((Step $c $d) (Base $a $b))
                      (if (== $a $c) (quote (Clauses $name $sig $a $b $d)) ArityMismatch))
                    ($other NotCovering))))
               DuplicateName)
             ReservedName)
          BadName))
      ($bad ExpectedTwoClauses))))

(= (eqs:definition $prior $doc)
   (case (eqs:group $prior $doc)
     (((Clauses $name $type $m $z $s)
        (eqs:both $prior $name $type $m $z $s))
      ($bad $bad))))

(= (eqs:elaborate $doc)
   (case (eqs:definition () $doc)
     (((Compiled $arity $body $z $s) $body)
      ($error $error))))

(= (eqs:append $xs $tail)
   (foldl-atom (foldl-atom $xs () $out $x (cons-atom $x $out))
      $tail $out $x (cons-atom $x $out)))

; Headers, types, returned bodies and J premises are checked before evaluation.
; A header only sees the preceding declarations, never its own clauses.
; Quoted programs belong to another stage.
(= (eqs:held $head)
   (case $head ((Lam True) (Pi True) (Sigma True) (Id True) (J True) ($other False))))

(= (eqs:header $prior $site $op $children)
   (if (== (get-metatype $op) Symbol)
     (if (str:starts-with (str:symbol->string $op) "rec.")
       (if (== (eqs:arity $prior $op) (size-atom $children))
          (eqs:node $site Ref (cons-atom (eqs:symbol $site $op) $children))
          Outside)
       (eqs:node $site $op $children))
     Outside))

(= (eqs:link $mode $site $held)
   (case (scope:view $site)
     (((Children $parts)
        (let ($head $args) (decons-atom $parts)
          (case (scope:view $head)
            (((Leaf $op)
              (if (== $op quote) $site
                (let* (($inside (or $held (eqs:held $op)))
                       ($children (map-atom $args $child (eqs:link $mode $child $inside))))
                  (if (and $held (not (eqs:allowed $op)))
                     (if (== $mode Install)
                         (eqs:node $site Ref (cons-atom $head $children))
                         (case $mode
                           (((Header $prior) (eqs:header $prior $site $op $children))
                            (Recover (if (== $op Ref) (eqs:unref $site $children) Outside)))))
                     (if (== $children $args) $site (eqs:node $site $op $children))))))
             ($bad Outside)))))
       ($leaf $site))))

(= (eqs:unref $site $parts)
    (if (> (size-atom $parts) 1)
      (case (scope:view (car-atom $parts))
        (((Leaf $f)
           (if (== (get-metatype $f) Symbol)
               (if (str:starts-with (str:symbol->string $f) "rec.")
                   (scope:make $site (Children $parts)) Outside)
               Outside))
         ($bad Outside)))
      Outside))

; Reopen the entire clause together: left and right must continue to
; share every parameter, including a predecessor captured by a lambda.
(= (eqs:record $mode $record)
    (case $record
      (((Record (= $left $right))
        (let* (($site (scope:generalize (quote (= $left $right))))
               ((Children ($eq $lhs $rhs)) (scope:view $site))
               ($live (eqs:link $mode $rhs False)))
           (if (== $rhs $live) $record
             (case (scope:make $site (Children ($eq $lhs $live)))
               (((Contextual $n $body)
                  (let $new (scope:fresh (Contextual $n $body))
                     (quote (Record $new))))
                ($error Outside))))))
       ($bad Outside))))

(= (eqs:next $rows $state $i)
   (case $state
     (((Ready $prior $out)
        (let* (($j (* 3 $i))
               ($annotation (index-atom $rows $j))
               ($first (index-atom $rows (+ 1 $j)))
               ($second (index-atom $rows (+ 2 $j))))
          (case (eqs:definition $prior (quote (Source $annotation $first $second)))
            (((Compiled $arity (: $name $value) $z $s)
               (Ready (cons-atom (Arity $name $arity) $prior)
                      (cons-atom (quote (Record (: $name $value))) $out)))
             ($bad (NotTranslated $bad))))))
      ($bad $bad))))

; Admit the entire document at once. The original source order is
; observable, followed by checked definitions in dependency order.
(= (eqs:translate $doc $extra)
   (if (and (== (get-metatype $doc) Expression) (not (== $doc ())))
     (let* ((($tag $rows) (decons-atom $doc)) ($n (size-atom $rows)))
       (if (and (== $tag Source) (and (> $n 0) (== (% $n 3) 0)))
         (case (foldl-atom (range-atom 0 (// $n 3)) (Ready () ()) $state $i
                 (eqs:next $rows $state $i))
           (((Ready $prior $out)
              (let $defs (foldl-atom $out $extra $acc $row (cons-atom $row $acc))
                (cons-atom Source (eqs:append
                  (map-atom (range-atom 0 $n) $i
                    (let $item (index-atom $rows $i)
                       (if (== (% $i 3) 0)
                          (let (Record (: $name (Definition $type $body)))
                             (index-atom $defs (// $i 3))
                             (quote (Record (: $name $type))))
                          (eqs:record Install $item))))
                  $defs))))
            ($bad $bad)))
         (NotTranslated ExpectedTwoClauses)))
     (NotTranslated ExpectedTwoClauses)))

(= (eqs:extend $doc $extra)
   (let $result (eqs:translate $doc $extra)
     (if (== (car-atom $result) Source) (module:install $result) $result)))

(= (eqs:install $doc) (eqs:extend $doc ()))
(= (eqs:prove $doc $label $claim $proof)
   (eqs:extend $doc (quote ((Record (: $label (Opaque $claim $proof)))))))

; Retain the interpretation of a returned term as well as the term.
; The resulting ordinary closure reports the module's answer bag or
; fault. Passing the bare syntax instead uses the caller's signature.
(= (eqs:within $module $fn)
   (fn x (module:query $module (quote (App $fn x)))))

; Keep the live function in the evidence and its specification in the
; dependent result type. Only closed data can move under these binders.
(= (eqs:graph $module $fn $target)
   (case (scope:generalize (quote (Functions $fn $target)))
     (((Contextual 0 $closed)
        (let* (($term (quote (fn x Nat (Pair (App $fn x) (Refl (App $fn x))))))
               ($type (quote (Pi x Nat (Sigma y Nat (Id Nat y (App $target x))))))
               ($verdict (module:query $module (quote (type:check $term $type)))))
           (case $verdict
             (((Answers ((Checked $T))) (quote (Has $term $type)))
              ($other (NotWitnessed $other))))))
      ($other (NotWitnessed OpenTerms)))))
