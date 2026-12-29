; Ordinary Relay to scoped Transform terms. The scope service resolves
; object variables before the display names are chosen. Constructor
; names travel as strings, including nullaries; binders remain binders.

(= (theory:text $name)
   (str:join "" (map-atom (theory:blocks $name) $k (theory:block $k))))
(= (theory:closed $value)
   (case (scope:generalize $value) (((Contextual 0 $term) True) ($open False))))
(= (theory:variable $i) (str:string->symbol (format-args "v{}" ($i))))
(= (theory:binder $i) (str:string->symbol (format-args "v{}." ($i))))
(= (theory:wrap $n $m $t)
   (if (== $n $m) $t
     (let* (($head (theory:binder $n)) ($body (theory:wrap (+ $n 1) $m $t)))
        (quote ($head $body)))))
(= (theory:field $profile $n $child)
   (let (Contextual $m $term) $child
      (theory:wrap $n $m (theory:term $profile $child))))
(= (theory:level $n)
   (if (== (get-metatype $n) Grounded)
      (let $bits (integer:bit-length $n)
        (if (== (get-metatype $bits) Grounded)
            (if (< $n 0) InvalidLevel
              (foldl-atom (range-atom 0 $n) ("Base") $l $i ("Up" $l)))
            InvalidLevel))
      InvalidLevel))
(= (theory:constant $x)
   (case $x
     ((zero ("Zero")) (True ("Yes")) (False ("No"))
      ($other (if (== (get-metatype $x) Symbol)
                 (cons-atom (str:symbol->string $x) ())
                 (if (== (get-type $x) (Typed String)) $x InvalidConstant))))))
(= (theory:constructor $x)
   (case $x
     ((succ "Succ") (quote "Quote")
      ($other (str:symbol->string $x)))))

; A lambda supplied to an application is a term, even if its domain
; is implicit. This is different from the binding field of J itself.
(= (theory:operand $profile $n $site)
   (case (scope:view $site)
     (((Children ($op $body))
        (if (== (scope:view $op) (Leaf Lam))
            ("BareLambda" (theory:wrap $n (+ $n 1) (theory:operand $profile (+ $n 1) $body)))
            (theory:field $profile $n $site)))
      ($other (theory:field $profile $n $site)))))

(= (theory:displayed-motive $m)
   (case (scope:view $m)
     (((Children ($outer $a $b)) (== (scope:view $outer) (Leaf Lam)))
      ((Children ($outer $inside))
          (case (scope:view $inside)
            (((Children ($inner $d $e)) (and (== (scope:view $outer) (Leaf Lam))
                                              (== (scope:view $inner) (Leaf Lam))))
             ($other False))))
      ($other False))))

; A signature may put a binder in the field itself (Pi), or
; express the binder with a lambda (a method). Consume one scope
; per Arrow; only a remaining lambda at Term is a function value.
(= (theory:at-sort $profile $n $site $sort)
   (let (Contextual $m $t) $site
     (case $sort
       (((Arrow $domain $codomain)
          (if (> $m $n)
             (theory:wrap $n (+ $n 1) (theory:at-sort $profile (+ $n 1) $site $codomain))
             (case (scope:view $site)
                (((Children ($op $body))
                  (if (== (scope:view $op) (Leaf Lam))
                      (theory:at-sort $profile $n $body $sort)
                      (theory:field $profile $n $site)))
                 ($other (theory:field $profile $n $site))))))
        ("Term" (theory:operand $profile $n $site))
        ($other (theory:field $profile $n $site))))))

(= (theory:node $profile $n $name $tail)
   (if (and (== $profile ExplicitPaths) (not (== $tail ())))
      (let $ports (theory:ports $name)
        (if (== (size-atom $ports) (size-atom $tail))
          (cons-atom $name (map-atom (range-atom 0 (size-atom $tail)) $i
            (theory:at-sort $profile $n (index-atom $tail $i) (index-atom $ports $i))))
          InvalidArity))
      (cons-atom $name (map-atom $tail $child (theory:field $profile $n $child)))))

(= (theory:head $profile $n $op $tail)
   (case (scope:view $op)
     (((Leaf Lam)
       (if (== (size-atom $tail) 1) (theory:field $profile $n (car-atom $tail))
          (theory:node $profile $n "Lam" $tail)))
      ((Leaf J)
       (case $tail
         ((($a $x $m $d $y $p)
           ; Use the sorted reader through both motive binders. This
           ; selects syntax only; the caller's rule image is unchanged.
           (if (theory:displayed-motive $m)
               (theory:node ExplicitPaths $n "WrittenJ" $tail)
               (theory:node $profile $n "J" $tail)))
          ($other InvalidElimination))))
      ((Leaf Sort)
       (case $tail
         ((($level) (case (scope:view $level)
                      (((Leaf $i) ("Sort" (theory:level $i))) ($bad InvalidLevel))))
          ($bad InvalidLevel))))
      ((Leaf Case)
       (case $tail
         ((($tag $body) (case (scope:view $tag)
            (((Leaf zero) (theory:node $profile $n "ZeroCase" (cons-atom $body ())))
             ((Leaf succ) (theory:node $profile $n "NextCase" (cons-atom $body ())))
             ($other InvalidCase))))
          ($bad InvalidCase))))
      ((Leaf $label)
       (if (== (get-metatype $label) Symbol)
           (theory:node $profile $n (theory:constructor $label) $tail)
           ; A quoted label is exact, even if its spelling also names a
           ; binder or a special form of the ordinary mathematical notation.
           (if (== (get-type $label) (Typed String))
               (theory:node $profile $n $label $tail)
               InvalidHead)))
      ($bad InvalidHead))))

(= (theory:term $profile $site)
   (let (Contextual $n $body) $site
      (case (scope:view $site)
        (((Bound $i) (theory:variable (- $n (+ $i 1))))
         ((Leaf $x) (theory:constant $x))
         ((Children ()) InvalidHead)
         ((Children $fields)
          (let ($op $tail) (decons-atom $fields) (theory:head $profile $n $op $tail)))
         ($bad InvalidTerm)))))
(= (theory:lower $t) (theory:term Plain (Contextual 0 $t)))
(= (theory:goal $claim)
   (let ($op $args) (decons-atom $claim)
     (cons-atom $op (map-atom $args $x (theory:lower $x)))))

; At a judgment boundary distinguish a Term containing a bare lambda
; from an actual function field. The declared port sort decides this
; for outputs as well as inputs, including during article replay.
(= (theory:question-for $profile $claim $mode)
   (let* ((($op $args) (decons-atom $claim))
          ; A proof can record an unannotated term inside a binding
          ; field. Use the same sorted reader for both sets of ports.
          ($syntax (case $profile
            ((ScopedEquations ExplicitPaths)
             (DependentProofs ExplicitPaths)
             (ExplicitPathsProofs ExplicitPaths)
             ($other $other)))))
     (if (== $syntax ExplicitPaths)
        (let $ports (index-atom $mode 4)
          (cons-atom $op (map-atom (range-atom 0 (size-atom $args)) $i
            (let* (($arg (index-atom $args $i)) ($site (Contextual 0 $arg)))
               (theory:at-sort $syntax 0 $site (index-atom $ports (+ $i 1)))))))
        (cons-atom $op (map-atom $args $x (theory:term $syntax (Contextual 0 $x)))))))

; A command consumes an installed image, never a caller-selected list
; of extra rules. The question is data and cannot run as an equation.
(= (theory:forms $name) (theory:records (theory:text $name)))
(= (theory:records $text)
   (let $source (source:read metta $text)
      (map-atom (cdr-atom $source) (Record $r) $r)))
(= (theory:installed $name)
   (foldl-atom (theory:names) False $ok $candidate (or $ok (== $name $candidate))))
(= (theory:budget $n)
   (if (== (get-metatype $n) Grounded)
      (let $bits (integer:bit-length $n)
         (if (== (get-metatype $bits) Grounded) (and (>= $n 0) (<= $bits 64)) False))
      False))
; The level algebra uses unary successors. Check the expansion cost
; against the caller's budget before constructing any of them.
(= (theory:level-cost $site)
   (case (scope:view $site)
     (((Children ($op $arg))
        (case (scope:view $op)
          (((Leaf Sort) (case (scope:view $arg)
              (((Leaf $n) (if (theory:budget $n) $n -1)) ($bad -1))))
           ($other (theory:field-cost ($op $arg))))))
      ((Children $fields) (theory:field-cost $fields))
      ($leaf 0))))
(= (theory:field-cost $fields)
   (foldl-atom $fields 0 $sum $child
      (let $k (theory:level-cost $child)
        (if (or (< $k 0) (< $sum 0)) -1 (+ $k $sum)))))
(= (theory:question-mode $forms $claim $infer)
   (if (and (== (get-metatype $claim) Expression) (not (== $claim ())))
     (let ($name $args) (decons-atom $claim)
       (foldl-atom $forms False $ok $r
         (if (== (car-atom $r) ports)
           (if (== $name (index-atom $r 1))
              (if (== (+ (size-atom $args) 2)
                      (+ (size-atom (index-atom $r 2)) (if $infer 1 (size-atom (index-atom $r 3)))))
                  $r False) $ok)
           $ok))) False))

(= (theory:question $forms $claim $infer)
   (not (== (theory:question-mode $forms $claim $infer) False)))

; A complete command must read back as the same single record.
(= (theory:command-text $program $command)
   (let* (($record (quote (Source (Record $command))))
          ($text (source:write metta $record)))
     (if (== (source:read metta $text) $record)
         (Command (str:concat $program $text))
         (Outside command))))

(= (theory:preflight $t $budget)
   (if (not (theory:budget $budget)) (Outside budget)
    (if (== $budget 0) (Pending budget)
     (if (not (theory:closed $t)) (Outside open)
      (let $cost (theory:level-cost (Contextual 0 $t))
        (if (< $cost 0) (Outside level)
          (if (> $cost $budget) (Pending level) Ok)))))))

(= (theory:request $name $claim $budget $action)
   (if (not (theory:installed $name)) (Outside theory)
     (case (theory:preflight $claim $budget)
       ((Ok
         (if (not (theory:closed $action)) (Outside open)
           (let* (($modes (theory:records (theory:modes $name)))
                  ($select (or (== $action Select) (== $action SelectShared)))
                  ($row (theory:question-mode $modes $claim (or $select (or (== $action Infer) (== $action Propose))))))
             (if (== $row False) (Outside judgment)
                 (let $goal (theory:question-for $name $claim $row)
                   (if (theory:member $name (theory:checkers))
                       (theory:receiver $name $claim $row $goal $action $budget)
                       (if (== $action Check)
                           (theory:decide $name $row $goal $budget)
                           (theory:source-request $name $claim $row $goal $action $select $budget))))))))
        ($bad $bad)))))

(= (theory:derive $name $claim $budget)
   (case (theory:request $name $claim $budget Discover)
      (((FoundProof $article) (quote (Derived $name $claim $article)))
       ($other $other))))
(= (theory:article $result)
    (case $result
       (((Derived $name $claim $proof) $proof)
        ($other $other))))
(= (theory:replay $name $claim $article $budget)
   (theory:request $name $claim $budget (quote (Replay $article))))
(= (theory:evidence $name $claim $article $budget)
   (theory:request $name $claim $budget (quote (Instances $article))))
(= (theory:check $name $claim $budget) (theory:request $name $claim $budget Check))
(= (theory:explain $name $claim $budget) (theory:request $name $claim $budget Explain))

; A proof and its assignments each own a table. References in one
; table have no meaning in the other, even for the same conclusion.
(= (theory:shared $name $claim $budget)
    (theory:request $name $claim $budget (Shared Explain)))
