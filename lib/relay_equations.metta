; Compile two ordinary, non-overlapping equations for primitive
; recursion on Nat. The suffix of the telescope becomes the motive,
; so the induction hypothesis can be a function. The rec. namespace
; avoids dispatch to builtins. No arbitrary Space equation becomes
; a rule of conversion.
!(import! &self relay_pattern)
(= (eqs:root) (quote (Contextual 0 ())))
(= (eqs:deeper (Contextual $n $body))
   (let $m (+ $n 1) (quote (Contextual $m (lam $body)))))
(= (eqs:symbol $site $name) (scope:make $site (Leaf $name)))
(= (eqs:node $site $head $args)
   (scope:make $site (Children (cons-atom (eqs:symbol $site $head) $args))))
(= (eqs:abs $site $body) (eqs:node $site Lam (cons-atom $body ())))
(= (eqs:site $width)
   (foldl-atom (range-atom 0 $width) (eqs:root) $site $i (eqs:deeper $site)))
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
                  (App True) (Lam True) ($other False))))

; Insert the induction hypothesis immediately after the predecessor,
; outside every trailing parameter and every binder in the method.
(= (eqs:expr $name $m $step $source)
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
                   (eqs:call $site $name $m $step $index $args)
                   (if (eqs:allowed $op)
                     (eqs:node $site $op
                        (map-atom $args $a (eqs:expr $name $m $step $a)))
                     Unsupported)))
               ($bad Unsupported)))))
        ($bad InvalidScope)))))

(= (eqs:call $site $name $m $step $index $args)
   ; The live checker does not use a self-call under an unevaluated
   ; lambda to justify its returned type. That case needs an explicit
   ; induction method rather than this equation translation.
   (if (and (and $step (== $index $m)) (== (size-atom $args) (+ $m 1)))
     (if (== (scope:view (car-atom $args)) (Bound $index))
       (foldl-atom (cdr-atom $args) (scope:make $site (Bound $index)) $ih $arg
          (let $body (eqs:expr $name $m True $arg)
              (eqs:node $site App ($ih $body))))
       NotPredecessor)
     NotStructural))

(= (eqs:generate $name $sig $motive (Base $m $z) (Step $n $s))
    (if (== $m $n)
       (let* (($base (eqs:expr $name $m False $z))
              ($step (eqs:expr $name $m True $s)))
          (case ($base $step)
             ((((Contextual $a $b) (Contextual $c $d))
                (let* (((Contextual 0 $mot) (eqs:abs (eqs:root) $motive))
                       ((Contextual 0 $start) (eqs:close $base))
                       ((Contextual 0 $next) (eqs:close $step)))
                   (quote (: $name (Definition $sig
                      (fn arg (IndG Nat (Params) $mot
                          (Cases (Case zero $start) (Case succ $next))
                          (Indices) arg)))))))
              ($error UnsafeBody))))
       ArityMismatch))
(= (eqs:both $name $sig $zero $succ)
   (case (scope:view (Contextual 0 $sig))
     (((Children ((Contextual 0 Pi) (Contextual 0 Nat) $motive))
        (eqs:generate $name $sig $motive $zero $succ))
      ($bad ExpectedNatFunction))))

(= (eqs:elaborate $doc)
   (case $doc
     (((Source (Record (: $name $sig)) (Record $r) (Record $s))
        (if (== (get-metatype $name) Symbol)
          (if (str:starts-with (str:symbol->string $name) "rec.")
             (let* (($x (eqs:clause $name $r)) ($y (eqs:clause $name $s)))
                (case ($x $y)
                   ((((Base $a $b) (Step $c $d)) (eqs:both $name $sig $x $y))
                    (((Step $c $d) (Base $a $b)) (eqs:both $name $sig $y $x))
                    ($other NotCovering))))
             ReservedName)
          BadName))
      ($bad ExpectedTwoClauses))))

; Both readings live in one immutable module. Supplying an optional
; theorem means supplying a term, checked after the translated name.
(= (eqs:extend $doc $extra)
   (case (eqs:elaborate $doc)
     (((: $name $definition)
        (let (Source $annotation $clause1 $clause2) $doc
          (let $body (quote (Record (: $name $definition)))
            (module:install (cons-atom Source (cons-atom $annotation
                (cons-atom $clause1 (cons-atom $clause2 (cons-atom $body $extra)))))))))
      ($why (NotTranslated $why)))))

(= (eqs:install $doc) (eqs:extend $doc ()))
(= (eqs:prove $doc $label $claim $proof)
   (eqs:extend $doc (quote ((Record (: $label (Opaque $claim $proof)))))))
