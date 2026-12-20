; Scoped generalization of two closed syntax trees. The active binding
; signature, not a local table of constructors, determines every cut.
(= (pattern:role $old $head $i)
   (if (or (== $head quote) (== $head hold)) Syntax
     (if (== $head run) Executing $old)))

(= (pattern:ground $cut)
   (case (scope:view $cut)
      (((Leaf $x) (not (== (get-metatype $x) Variable)))
       ((Bound $i) True)
       ((Children $cs) (foldl-atom $cs True $ok $c (and $ok (pattern:ground $c))))
       ($other False))))
(= (pattern:closed $x) (pattern:ground (Contextual 0 $x)))
(= (pattern:width (Contextual $n $body)) $n)

; A slot is tracked by its distance from the outside so that a nested
; binder cannot make an unrelated local look like the same parameter.
(= (pattern:mentions $cut $outer)
   (case (scope:view $cut)
      (((Bound $i) (== $outer (- (- (pattern:width $cut) 1) $i)))
       ((Children $cs)
          (foldl-atom $cs False $yes $c (or $yes (pattern:mentions $c $outer))))
       ($other False))))
(= (pattern:support $x $y)
   (filter-atom (range-atom 0 (pattern:width $x)) $i
       (or (pattern:mentions $x $i) (pattern:mentions $y $i))))
(= (pattern:apply $cut $args $f)
   (let* (($d (pattern:width $cut))
          ($head (scope:make $cut (Leaf ctx)))
          ($var (scope:make $cut (Leaf $f)))
          ($spine (map-atom $args $i (scope:make $cut (Bound (- (- $d 1) $i))))))
      (scope:make $cut (Children (cons-atom $head (cons-atom $var $spine))))))
(= (pattern:hole $seen $role $x $y)
   (let* (($key (Site $role $x $y))
          ($found (foldl-atom $seen Missing $prior (Parameter $site $scope $f)
                     (if (== $site $key) (Hit $scope $f) $prior))))
     (case $found
       ((Missing
          (let* (($args (pattern:support $x $y)) ($fresh (copy_term $name)))
            (Common (pattern:apply $x $args $fresh)
                    (cons-atom (Parameter $key $args $fresh) $seen))))
        ((Hit $args $slot) (Common (pattern:apply $x $args $slot) $seen))))))

; A shared constructor keeps its registered field scopes. A different
; head, arity, index or leaf is a single disagreement, never an attempt
; to synthesize a replacement binder or execute the data.
(= (pattern:merge $policy $role $seen $x $y)
    (if (== $x $y) (Common $x $seen)
      (case ((scope:view $x) (scope:view $y))
        ((((Children $left) (Children $right))
           (if (and (== (size-atom $left) (size-atom $right))
                    (== (car-atom $left) (car-atom $right)))
              (pattern:fields $policy $role $seen $x $left $right)
              (pattern:hole $seen $role $x $y)))
         ($other (pattern:hole $seen $role $x $y))))))
(= (pattern:fields $policy $role $seen $cut $left $right)
   (let* (($head (car-atom $left))
          ($name (case (scope:view $head) (((Leaf $tag) $tag) ($other Dynamic))))
          ((Build $children $outputs)
            (foldl-atom (range-atom 1 (size-atom $left)) (Build () $seen) (Build $cs $known) $i
             (let (Common $child $later)
                (pattern:merge $policy ($policy $role $name $i) $known
                  (index-atom $left $i) (index-atom $right $i))
                (Build (cons-atom $child $cs) $later))))
          ($rest (foldl-atom $children () $acc $e (cons-atom $e $acc))))
      (Common (scope:make $cut (Children (cons-atom $head $rest))) $outputs)))

(= (pattern:abstract $policy $x $y)
    (if (and (pattern:closed $x) (pattern:closed $y))
        (pattern:merge $policy Run () (Contextual 0 $x) (Contextual 0 $y))
        NotClosed))

; Open a fresh instance when comparing each term. The unifier must
; solve the actual scoped holes, including repeated uses of one slot.
(= (pattern:test $prototype $example)
    (let (Common $schema $parameters) (copy_term $prototype)
      (unify $schema (Contextual 0 $example) True False)))

(= (pattern:generalize $x $y) (pattern:abstract pattern:role $x $y))

(= (pattern:interface (Common $schema $params))
   (map-atom $params (Parameter (Site $role $x $y) $scope $f) (Needs $role $scope)))
(= (pattern:fit $prototype $example)
    (if (pattern:closed $example)
      (let (Common $schema $ps) (copy_term $prototype)
        (unify $schema (Contextual 0 $example)
          (Fitted $schema
            (map-atom $ps (Parameter $site $scope $f) $f))
          Different))
      NotClosed))

(= (pattern:fits $ps $args)
    (if (== (get-metatype $args) Expression)
      (if (== (size-atom $ps) (size-atom $args))
        (foldl-atom (range-atom 0 (size-atom $ps)) True $ok $i
          (let* (((Parameter $site $scope $f) (index-atom $ps $i))
                 ($arg (index-atom $args $i)))
             (if (pattern:ground $arg)
                 (and $ok (== (pattern:width $arg) (size-atom $scope)))
                 False)))
        False)
      False))
(= (pattern:replace $prototype $actuals)
    (let (Common $schema $ps) (copy_term $prototype)
      (if (pattern:fits $ps $actuals)
         (let $formals (map-atom $ps (Parameter $site $scope $f) $f)
           (unify $formals $actuals $schema WrongArguments))
         WrongArguments)))

; Charge for a named schema including the order of its parameters.
; Drop the two training examples from each hole only after matching.
(= (pattern:abstracted (Common $shape $ps))
   (Common $shape (map-atom $ps (Parameter $site $scope $f) (Parameter Formal $scope $f))))
(= (pattern:encode $pattern $xs)
   (let $form (pattern:abstracted $pattern)
     (let $calls (map-atom $xs $x
           (case (pattern:fit $form $x)
               (((Fitted $schema $args) (Use $args))
                ($other Miss))))
       (if (foldl-atom $calls True $ok $c (and $ok (not (== $c Miss))))
          (Library $form $calls)
          DoesNotFit))))
(= (pattern:decode (Library $form $calls))
   (map-atom $calls (Use $args)
       (case (pattern:replace $form $args)
          (((Contextual 0 $term) $term)
           ($bad WrongArguments)))))
(= (pattern:bytes $x)
   (str:byte-length (source:write atoms (Source (Record $x)))))

; Price the two complete alternatives using the same canonical source
; format. An unencodable or lossy candidate cannot earn a saving.
(= (pattern:price $p $xs)
   (case (pattern:encode $p $xs)
      ((DoesNotFit DoesNotFit)
       ($packed
         (case (source:write atoms (Source (Record $packed)))
           (((Unreadable $why) NotPortable)
            ($wire
              (let (Source (Record $read)) (source:read atoms $wire)
                (if (== (pattern:decode $read) $xs)
                    (let* (($old (pattern:bytes $xs))
                           ($new (str:byte-length $wire)))
                      (if (< $new $old)
                          (Share $old $new $wire)
                          (Keep $old $new)))
                    ChangedMeaning)))))))))
(= (pattern:quote-price $p $xs)
    (case (pattern:price $p $xs)
       (((Share $raw $code $data) (Share $raw $code))
        ($other $other))))

; One induction policy: start from the first two programs, charging
; the entire supplied corpus. A mismatch is not a negative theorem.
(= (pattern:compress $terms)
   (if (== (get-metatype $terms) Expression)
      (if (< (size-atom $terms) 2) Insufficient
        (case (pattern:generalize (index-atom $terms 0) (index-atom $terms 1))
          ((NotClosed NotClosed)
           ($p (pattern:price $p $terms)))))
      NotCorpus))
