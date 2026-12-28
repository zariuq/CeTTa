; Lift a sorted interpretation to evidence of a property of its values.
; The receiver supplies the interpretation and module. Proof methods are
; separate proposals. All operators of each reachable sort participate.
!(import! &self syntax)
!(import! &self theory)
!(import-as! &self evidence ev)
!(import! &self family-equations (tel:bind tel:cut tel:fresh tel:take tel:drop tel:slice tel:forall tel:products))
!(import! &self relay (reverse))

; Body sorts require recursive methods. Sorts introduced only as local
; parameters require carriers and motives, not constructor actions.
(= (derive:reach $ops $known)
   (let* (($chosen (filter-atom $ops (Constructor $label $s $ports) (ev:has $known $s)))
          ($next (foldl-atom $chosen $known $seen (Constructor $op $s $ports)
                  (ev:union $seen (map-atom $ports $p (index-atom $p 4))))))
     (if (== (size-atom $next) (size-atom $known))
       (let $types (foldl-atom $chosen $known $ss (Constructor $op $s $ports)
                     (foldl-atom $ports $ss $all $p (ev:union $all (index-atom $p 3))))
          (Fragment $types $chosen))
       (derive:reach $ops $next))))

(= (derive:fragment $name $cuts $root)
   (case (syntax:describe $name $cuts)
     (((Signature $n $ss $ops $header)
       (if (ev:has $ss $root) (derive:reach $ops (cons-atom $root ())) (Outside sort)))
      ($other $other))))

(= (derive:key $kind $row)
   (case (quote ($kind $row))
    (((Fibre (Fibre $s $C $l $P)) $s)
     ((Action (Action $op $term)) $op)
     ((Method (Method $op $proof)) $op)
     ($other Malformed))))

(= (derive:lookup $rows $key)
   (car-atom (filter-atom $rows $r (== (index-atom $r 1) $key))))

(= (derive:covers $kind $rows $wanted)
   (if (== (get-metatype $rows) Expression)
     (let $keys (map-atom $rows $r (derive:key $kind $r))
       (and (== (size-atom $keys) (size-atom $wanted)) (ev:subset $wanted $keys)))
     False))

(= (derive:arrows $ds $T)
   (foldl-atom (reverse $ds) $T $out $d (quote (Pi x $d $out))))

(= (derive:apply $f $args)
   (foldl-atom $args $f $out $x (quote (App $out $x))))

(= (derive:types $fs $ss)
   (map-atom $ss $s (index-atom (derive:lookup $fs $s) 2)))

(= (derive:property $fs $s $x)
   (let (Fibre $k $C $l $P) (derive:lookup $fs $s)
     (quote (App (Ann (Pi y $C (Sort $l)) $P) $x))))

(= (derive:domain $fs (Port $i $base $locals $sort $ty))
   (derive:arrows (derive:types $fs $locals) (index-atom (derive:lookup $fs $sort) 2)))

(= (derive:domains $prefix $start $types)
   (map-atom (range-atom 0 (size-atom $types)) $i
     (tel:cut (tel:take $prefix (+ $start $i)) (index-atom $types $i))))

; Supply the bound values first, then the evidence about those values.
; Form the product while the earlier arguments are still in scope.
(= (derive:hyp $fs $before $value (Port $i $base $locals $s $ty))
   (let* (($n (size-atom $locals)) ($xs (tel:fresh $n))
          ($ys (union-atom $before $xs)) ($all (union-atom $ys (tel:fresh $n)))
          ($types (derive:types $fs $locals))
          ($proofs (map-atom (range-atom 0 $n) $j
                   (derive:property $fs (index-atom $locals $j) (index-atom $xs $j))))
          ($ds (union-atom $types $proofs))
          ($domains (derive:domains $all (size-atom $before) $ds))
          ($result (derive:property $fs $s (derive:apply $value $xs))))
     (tel:products $domains (tel:cut $all $result))))

(= (derive:rule $fs $as (Constructor $label $s $ports))
   (let* (($n (size-atom $ports)) ($fields (tel:fresh $n))
          ($all (union-atom $fields (tel:fresh $n)))
          ($types (map-atom $ports $p (derive:domain $fs $p)))
          ($cod (index-atom (derive:lookup $fs $s) 2))
          ($arrow (derive:arrows $types $cod))
          ((Action $tag $op) (derive:lookup $as $label))
          ($action (quote (Ann $arrow $op)))
          ($hyps (map-atom (range-atom 0 $n) $i
                  (derive:hyp $fs (tel:take $all (+ $n $i)) (index-atom $fields $i)
                              (index-atom $ports $i))))
          ($target (derive:property $fs $s (derive:apply $action $fields)))
          ($method (tel:forall (union-atom (derive:domains $fields 0 $types) $hyps)
                               (tel:cut $all $target))))
     (quote (Rule $label $action $method))))

(= (derive:family (Fibre $s $C $level $P))
   (quote (Test (Motive $s) $P (Pi x $C (Sort $level)))))

; There is exactly one fibre per sort and one operation per constructor.
; Goals are inspectable proposals. No judgment is read from the caller.
(= (derive:goals $name $cuts $root $model)
   (if (not (theory:closed (quote ($name $cuts $root $model)))) (Outside open)
     (case (derive:fragment $name $cuts $root)
       (((Fragment $ss $ops)
         (case $model
           (((Model $fs $as)
             (let $labels (map-atom $ops (Constructor $label $s $ports) $label)
               (if (not (derive:covers Fibre $fs $ss)) (Outside fibres)
                 (if (not (derive:covers Action $as $labels)) (Outside actions)
                   (let $rules (map-atom $ops $op (derive:rule $fs $as $op))
                     (quote (Goals $fs $rules)))))))
            ($bad (Outside model)))))
        ($other $other)))))

(= (derive:verify $m (Test $label $term $T))
   (case (module:query $m (quote (type:check $term $T)))
     (((Answers ((Checked $type))) Ok)
      ((Answers ((Rejected $why $where))) (Rejected $label $why))
      ($other (Unresolved $label $other)))))

(= (derive:checks $m $tests)
   (foldl-atom $tests Ok $ok $test
     (if (== $ok Ok) (derive:verify $m $test) $ok)))

(= (derive:base $m $name $cuts $root $model)
   (case (derive:goals $name $cuts $root $model)
     (((Goals $fs $rules)
       (let* (($families (map-atom $fs $f (derive:family $f)))
              ($ops (map-atom $rules (Rule $name (Ann $ty $op) $T)
                     (quote (Test (Operation $name) $op $ty))))
              ($status (derive:checks $m (union-atom $families $ops))))
          (if (== $status Ok) (quote (Plan $fs $rules OnlyValues)) $status)))
      ($bad $bad))))

(= (derive:review $m $name $cuts $root $model $ms)
   (if (not (theory:closed $ms)) (Outside open)
     (case (derive:base $m $name $cuts $root $model)
       (((Plan $fs $rules OnlyValues)
         (let $labels (map-atom $rules (Rule $label $a $T) $label)
           (if (not (derive:covers Method $ms $labels)) (Outside methods)
             (let* (($tests (map-atom $rules (Rule $key $act $T)
                        (let (Method $label $proof) (derive:lookup $ms $key)
                          (quote (Test (Branch $key) $proof $T)))))
                    ($v (derive:checks $m $tests)))
               (if (== $v Ok) (quote (Plan $fs $rules $ms)) $v)))))
        ($other $other)))))

(= (derive:check $m $name $cuts $root $model $ms)
   (case (derive:review $m $name $cuts $root $model $ms)
     (((Plan $fs $rules $methods) (CheckedMethods (syntax:identity $name) $root (size-atom $rules)))
      ($other $other))))

; Interpret the verified syntax in an environment. A variable reads a
; value and its evidence from the very same binder. Keep the environment
; abstract until the enclosing constructor supplies the local names.
(= (derive:build (Variable $s $stage $name) ())
   (fn state (derive:variable state $name)))
(= (derive:build (Constructor $op $s $ports $names) $kids)
   (fn state (derive:node state $op $ports $names $kids)))

(= (derive:variable (At $rules $ms $env) $name)
   (let (Local $k $x $h) (derive:lookup $env $name)
     (quote (Derivation $x $h))))

(= (derive:over (At $rules $ms $env) $base $names $child)
   (let* (($old (if (== $base Reset) () $env))
          ($n (size-atom $names)) ($vars (tel:fresh $n)) ($ihs (tel:fresh $n))
          ($new (map-atom (range-atom 0 $n) $i
                  (Local (index-atom $names $i) (index-atom $vars $i) (index-atom $ihs $i))))
          ($ctx (At $rules $ms (union-atom $old $new)))
          ((Derivation $value $proof) ($child $ctx)))
     (if (== $n 0) (quote (Derivation $value $proof))
       (let* (($xs (map-atom $old $r (index-atom $r 2)))
              ($hs (map-atom $old $r (index-atom $r 3)))
              ($known (union-atom $xs $hs))
              ($args (union-atom $known (union-atom $vars $ihs)))
              ($f (tel:bind (union-atom $xs $vars) (size-atom $xs) $value))
              ($h (tel:bind $args (size-atom $known) $proof)))
         (quote (Derivation $f $h))))))

(= (derive:node $state $op $ports $names $kids)
   (let* (((At $rules $ms $env) $state)
          ((Rule $key $action $T) (derive:lookup $rules $op))
          ((Fields $done $rev)
           (foldl-atom $ports (Fields 0 ()) (Fields $offset $prev) (Port $i $base $locals $s $ty)
             (let* (($next (+ $offset (size-atom $locals)))
                    ($names-at (tel:slice $names $offset $next))
                    ($arg (derive:over $state $base $names-at (index-atom $kids $i))))
               (Fields $next (cons-atom $arg $prev)))))
          ($args (reverse $rev))
          ($values (map-atom $args $a (index-atom $a 1)))
          ($result (derive:apply $action $values)))
     (if (== $ms OnlyValues) (quote (Derivation $result NoProof))
       (let* (((Method $tag $proof) (derive:lookup $ms $op))
              ($hyps (map-atom $args $a (index-atom $a 2)))
              ($term (derive:apply (quote (Ann $T $proof)) (union-atom $values $hyps))))
         (quote (Derivation $result $term))))))

(= (derive:interpret $folder $root $term $budget (Plan $fs $rules $ms))
   (case ($folder (quote (For $term $budget)))
     (((Folded $build)
       (let* (((Derivation $v $proof) ($build (At $rules $ms ())))
              ($claim (derive:property $fs $root $v)))
         (quote (Result $v $claim $proof))))
      ($bad $bad))))

; A plan is never imported as evidence. The two sides independently
; prepare closures over their own module and their scope rulebook.
(= (derive:prepare $m $name $cuts $root $plan)
   (case $plan
     (((Plan $fs $rules $ms)
       (case (syntax:folder $name $cuts $root derive:build)
         (((Ready $folder)
           (if (== $ms OnlyValues)
             (Ready (fn request (derive:receive $m $name $root $folder $plan request)))
             (Ready (fn request (derive:submit $m $root $folder $plan request)))))
          ($bad $bad))))
      ($bad $bad))))

(= (derive:prover $m $name $cuts $root $model $ms)
   (derive:prepare $m $name $cuts $root (derive:review $m $name $cuts $root $model $ms)))
(= (derive:reader $m $name $cuts $root $model)
   (derive:prepare $m $name $cuts $root (derive:base $m $name $cuts $root $model)))

(= (derive:submit $m $root $folder $plan $request)
   (case $request
     (((For $term $budget)
       (case (derive:interpret $folder $root $term $budget $plan)
         (((Result $v $T $p)
           (let $check (derive:verify $m (quote (Test instance $p $T)))
             (if (== $check Ok) (quote (Instance $v $T $p)) $check)))
          ($bad $bad))))
      ($bad (Outside request)))))

; Reconstruct only the algebra and the term. The methods used to find
; the proof are neither required nor authoritative at this boundary.
(= (derive:receive $m $name $root $folder $plan $request)
   (if (not (theory:closed $request)) (Outside open)
     (case $request
       (((Read $term (Instance $value $claim $proof) $budget)
          (case (derive:interpret $folder $root $term $budget $plan)
            (((Result $v $T NoProof)
              (if (and (== $v $value) (== $T $claim))
                (let $check (derive:verify $m (quote (Test instance $proof $T)))
                (if (== $check Ok) (CheckedInstance (syntax:identity $name) $root) $check))
                (Rejected instance conclusion)))
             ($bad $bad))))
        ($bad (Outside instance))))))

(= (derive:prove $m $name $cuts $root $model $ms $term $budget)
   (case (derive:prover $m $name $cuts $root $model $ms)
     (((Ready $send) ($send (quote (For $term $budget))))
      ($bad $bad))))

(= (derive:replay $m $name $cuts $root $model $term $instance $budget)
   (case (derive:reader $m $name $cuts $root $model)
     (((Ready $read) ($read (quote (Read $term $instance $budget))))
      ($bad $bad))))
