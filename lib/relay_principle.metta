; Construct an induction principle from the declaration in a frozen
; module. Its type quantifies over parameters, a motive, one method
; per constructor, indices and finally the subject. Its implementation
; uses ordinary IndG and must itself pass type:check in that module.
!(import-as! &self mathematics math)
!(import-as! &self equations eqs)
!(import! &self family-equations
   (tel:spine tel:fresh tel:cut tel:take tel:drop tel:app tel:args
    tel:apply tel:products tel:bind tel:split))

(= (principle:app $f $args)
   (foldl-atom $args $f $g $x (quote (App $g $x))))

(= (principle:domains $types $vars)
   (map-atom (range-atom 0 (size-atom $types)) $i
      (tel:apply (index-atom $types $i) (tel:take $vars $i))))

(= (principle:over $prefix $vars $types $result)
   (let* (($all (eqs:append $prefix $vars)) ($p (size-atom $prefix))
          ($ds (map-atom (range-atom 0 (size-atom $types)) $i
            (tel:cut (tel:take $all (+ $p $i)) (index-atom $types $i)))))
     (tel:apply (tel:products $ds (tel:cut $all $result)) $prefix)))

(= (principle:at $count $P $type $v)
   (let $is (tel:drop (tel:args $type) $count)
      (let $at (principle:app $P $is) (quote (App $at $v)))))

; A recursive pair contributes a product only if both sides recurse.
; Its second field depends on the first *value*, not the first proof.
(= (principle:bundle $mode $count $P $xs $shape $type $v)
   (case $shape
     ((Child (principle:at $count $P $type $v))
      ((Each $below)
        (let* (((Children ($op $dom $cod)) (scope:view (tel:cut $xs $type)))
               ($A (tel:apply $dom $xs)) ($arg (tel:fresh 1))
               ($ys (eqs:append $xs $arg)) ($x (car-atom $arg))
               ($B (tel:apply $cod $ys))
               ($body (principle:bundle $mode $count $P $ys $below $B (quote (App $v $x)))))
           (let* (($dom (tel:cut $xs $A)) ($inside (tel:cut $ys $body))
                  ($binder (if (== $mode Hypothesis) Pi Lam)))
              (tel:apply (eqs:node $dom $binder ($dom $inside)) $xs))))
      ((Components $left $right)
        (let* (((Children ($op $dom $cod)) (scope:view (tel:cut $xs $type)))
               ($fst (quote (Fst $v))) ($snd (quote (Snd $v)))
               ($l (if (== $left Data) NoChild
                    (principle:bundle $mode $count $P $xs $left (tel:apply $dom $xs) $fst)))
               ($r (if (== $right Data) NoChild
                    (principle:bundle $mode $count $P $xs $right
                      (tel:apply $cod (eqs:append $xs (cons-atom $fst ()))) $snd))))
           (if (== $left Data) $r (if (== $right Data) $l
                (if (== $mode Hypothesis) (quote (Sigma h $l $r)) (quote (Pair $l $r))))))))))

(= (principle:method $ps $P ($tag $sig $plan))
   (let* (($p (size-atom $ps)) ($fields (cdr-atom $plan))
          ($n (size-atom $fields)) ($vars (tel:fresh $n))
          ($args (eqs:append $ps $vars))
          ((Telescope $types $out) (tel:spine (Contextual 0 $sig)))
          ($ds (tel:drop (principle:domains $types $args) $p))
          ($prefix (eqs:append $ps (cons-atom $P ())))
          ($xs (eqs:append $prefix $vars))
          ($rec (filter-atom (range-atom 0 $n) $i (not (== (index-atom $fields $i) Data))))
          ($ihs (map-atom $rec $i (principle:bundle Hypothesis $p $P $xs
                   (index-atom $fields $i) (index-atom $ds $i) (index-atom $vars $i))))
          ($goal (principle:at $p $P (tel:apply $out $args) (tel:app $tag $args))))
      (principle:over $prefix (eqs:append $vars (tel:fresh (size-atom $rec)))
        (eqs:append $ds $ihs) $goal)))

(= (principle:assemble $F $level $p $kind $rows)
   (let* (((Telescope $types $sort) (tel:spine (Contextual 0 $kind)))
          ($arity (size-atom $types)) ($n (- $arity $p)) ($k (size-atom $rows))
          ($args (tel:fresh $arity)) ($ps (tel:take $args $p)) ($is (tel:drop $args $p))
          ($ds (principle:domains $types $args))
          ($vars (tel:fresh (+ $k 2))) ($P (car-atom $vars))
          ($major (index-atom $vars (+ $k 1)))
          ($methods (tel:take (cdr-atom $vars) $k))
          ($rest (eqs:append $is (cons-atom $major ())))
          ($inputs (eqs:append (tel:drop $ds $p) (cons-atom (tel:app $F $args) ())))
          ($motive (principle:over $ps $rest $inputs (quote (Sort $level))))
          ($arms (map-atom $rows $row (principle:method $ps $P $row)))
          ($xs (eqs:append $ps (eqs:append (cons-atom $P $methods) $rest)))
          ($domains (eqs:append (tel:take $ds $p)
                     (cons-atom $motive (eqs:append $arms $inputs))))
          ($T (principle:over () $xs $domains (principle:app $P $rest)))
          ($labels (map-atom $rows $row (car-atom $row)))
          ($cases (map-atom (range-atom 0 $k) $i
                    (let* (($tag (index-atom $labels $i)) ($m (index-atom $methods $i)))
                      (quote (Case $tag $m)))))
          ($params (cons-atom Params $ps)) ($indices (cons-atom Indices $is))
          ($branches (cons-atom Cases $cases))
          ($term (tel:bind $xs 0 (quote (IndG $F $params $P $branches $indices $major)))))
     (quote (Principle $F (Layout $p $labels $n $level) (Has $term $T)))))

(= (principle:derive $m $F $level)
   (principle:ordered $m $F $level Declared))

(= (principle:ordered $m $F $level $order)
   (case (module:query $m (quote (type:induction $F)))
     (((Answers ((Induction $name (Inductive $p $kind $ctors))))
       (let $rows (cdr-atom $ctors)
         (if (== $order Declared)
           (principle:checked $m $name $level $p $kind $rows)
           (let $tags (map-atom $rows $r (car-atom $r))
             (if (and (== (size-atom $order) (size-atom $tags))
                      (== (size-atom (intersection-atom $tags $order)) (size-atom $tags)))
               (principle:checked $m $name $level $p $kind
                  (map-atom $order $tag (car-atom (filter-atom $rows $e (== (car-atom $e) $tag)))))
               (Outside coverage))))))
      ($bad (Outside family)))))

(= (principle:checked $m $name $level $p $kind $rows)
   (let* (($row (principle:assemble $name $level $p $kind $rows))
          ((Principle $family $layout (Has $term $T)) $row))
     (case (math:review $m (quote (type:check $term $T)))
       (((Judged $key $q (Checked $t)) $row)
        ($bad (PrincipleRefused $bad))))))

; A single constructor equation. The shared variables are the parameters,
; motive and methods. Indices of the result come from the constructor.
; The recursive operation is a variable until it is interpreted below.
(= (principle:equation $p $k $T $i ($tag $sig $plan))
   (let* (($s (+ (+ $p $k) 1))
          ((Telescope $header $rest) (tel:split $s (Contextual 0 $T)))
          ($shared (tel:fresh $s)) ($ps (tel:take $shared $p))
          ($P (index-atom $shared $p)) ($arm (index-atom $shared (+ (+ $p 1) $i)))
          ($fields (cdr-atom $plan)) ($n (size-atom $fields))
          ($vars (tel:fresh $n)) ($args (eqs:append $ps $vars))
          ((Telescope $types $out) (tel:spine (Contextual 0 $sig)))
          ($ds (tel:drop (principle:domains $types $args) $p))
          ($target (tel:apply $out $args)) ($v (tel:app $tag $args))
          ($type (principle:at $p $P $target $v))
          ($all (eqs:append $shared $vars))
          ($domain (eqs:append (principle:domains $header $shared) $ds))
          ($goal (principle:over () $all $domain $type))
          ($self (tel:fresh 1)) ($xs (eqs:append $self $all))
          ($op (principle:app (car-atom $self) $shared))
          ($rec (filter-atom (range-atom 0 $n) $j (not (== (index-atom $fields $j) Data))))
          ($calls (map-atom $rec $j (principle:bundle Call $p $op $xs
                     (index-atom $fields $j) (index-atom $ds $j) (index-atom $vars $j))))
          ($left (principle:at $p $op $target $v))
          ($right (principle:app $arm (eqs:append $vars $calls))))
      (quote (OpenLaw $tag $goal $self $shared $vars $left $right))))

(= (principle:close-law $self $all $impl $term)
   (tel:apply (tel:cut $self (tel:bind $all 1 $term)) (cons-atom $impl ())))

; The operation and constructor spines contain indices and a repeated
; copy of the parameters. They supply no new variables to the law.
; Consume them but compare the whole left side after specialization.
(= (principle:test-law $review $impl $skip (OpenLaw $tag $goal $self $shared $vars $l $r))
   (let* (($all (eqs:append $self (eqs:append $shared $vars)))
          ($left (principle:close-law $self $all $impl $l))
          ($right (principle:close-law $self $all $impl $r))
          ($query (quote (type:equal $goal $left $right))))
     (case (App $review $query)
        (((Judged $id $ask (Equal $type))
          (let* (($slots (eqs:append $self (eqs:append $shared (eqs:append (tel:fresh $skip) $vars))))
                 ($width (size-atom $slots))
                 ($body (tel:bind $slots 0 (quote (Pair $l $r)))))
             (quote (Law $tag $width $body $query))))
         ($bad (LawRefused $tag $bad))))))

(= (principle:equations $m $F $level $order)
   (principle:slice $m $F $level $order All))

; Selection can omit computation equations, not methods. Method
; positions still count from the start of the entire declaration.
(= (principle:slice $m $F $level $order $wanted)
   (case (principle:compile $m $F $level $order $wanted)
     (((Operation $layout (Has $term $T) $rules) (quote (Equations $T $rules)))
      ($bad $bad))))

; Keep the principle which was used to admit the laws. A client
; specializing its header must check the actual operands against it.
(= (principle:compile $m $F $level $order $wanted)
   (case (principle:ordered $m $F $level $order)
     (((Principle $name (Layout $p $labels $n $l) (Has $term $T))
       (let* (((Answers ((Induction $who (Inductive $count $kind $ctors))))
                  (module:query $m (quote (type:induction $name))))
              ($review (math:reviewer $m)) ($impl (quote (Ann $T $term)))
              ($k (size-atom $labels))
              ($positions (range-atom 0 $k))
              ($needed (if (== $wanted All) $positions
                (filter-atom $positions $i
                  (foldl-atom $wanted False $hit $x (or $hit (== $x (index-atom $labels $i)))))))
              ($laws (map-atom $needed $i
                (let* (($label (index-atom $labels $i))
                       ($row (car-atom (filter-atom (cdr-atom $ctors) $r (== (car-atom $r) $label)))))
                  (principle:test-law $review $impl (+ $p $n)
                    (principle:equation $p $k $T $i $row)))))
              ($bad (filter-atom $laws $law (not (== (car-atom $law) Law)))))
         (if (== $bad ())
            (quote (Operation (Layout $p $labels $n $l) (Has $term $T) $laws))
            (car-atom $bad))))
      ($bad $bad))))
