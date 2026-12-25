; A domain of constructor inspections for ordinary, strict family equations.
; Use the same scoped clause, field telescope and descent check that
; produce the function. At a held site it is the mathematical reference
; that is inspected, not another call to the live equation.
!(import-as! &self family-equations ind)
!(import! &self family-equations (tel:app tel:apply tel:args tel:cut
                                  tel:forall tel:fresh tel:head tel:spine
                                  tel:take))
!(import-as! &self equations eqs)

(= (inspect:join $a $b) (str:string->symbol (str:concat (str:symbol->string $a) (str:symbol->string $b))))
(= (inspect:family $name) (inspect:join Inspections. $name))
(= (inspect:guide $name) (inspect:join rec.inspect. $name))
(= (inspect:tag $name $ctor) (inspect:join (inspect:family $name) (inspect:join (str:string->symbol ".") $ctor)))

; The operands precede the call. Keep repeated demands in order.
(= (inspect:requests $name $site)
   (case (scope:view $site)
     (((Children $parts)
        (let* ((($head $args) (decons-atom $parts))
               ((Leaf $op) (scope:view $head)))
          (if (ind:held $op) ()
             (let $last (if (== $op $name) (cons-atom $args ()) ())
               (foldl-atom (inspect:reverse $args) $last $out $arg
                 (eqs:append (inspect:requests $name $arg) $out))))))
      ($atom ()))))

(= (inspect:reverse $xs) (foldl-atom $xs () $out $x (cons-atom $x $out)))

; A readiness witness may share identical scoped requests, but its
; schedule still records each use. Never coalesce by result or index.
(= (inspect:intern (Uses $distinct $order) $request)
   (let* (($n (size-atom $distinct))
          ($found (filter-atom (range-atom 0 $n) $i
                    (== (index-atom $distinct $i) $request))))
     (case $found
       ((() (Uses (eqs:append $distinct (cons-atom $request ())) (cons-atom $n $order)))
        (($i) (Uses $distinct (cons-atom $i $order)))))))

(= (inspect:factor $mode $calls)
   (if (== $mode Occurrences)
       (Uses $calls (range-atom 0 (size-atom $calls)))
       (let (Uses $unique $rev) (foldl-atom $calls (Uses () ()) $st $r (inspect:intern $st $r))
         (Uses $unique (inspect:reverse $rev)))))

(= (inspect:premise $owner $slots $sites)
   (map-atom $sites $arg (tel:apply (ind:rewrite () $owner Proof $arg) $slots)))

(= (inspect:case $mode $name (Branch $ctor $slots $types $fields $inputs $T) $rhs)
   (let* (($family (inspect:family $name))
          ($guide (inspect:guide $name))
          ($tag (inspect:tag $name $ctor))
          ((Uses $unique $order) (inspect:factor $mode (inspect:requests $name $rhs)))
          ($premises (map-atom $unique $as
                       (inspect:premise $name $slots $as)))
          ($goal (cons-atom $family $inputs))
          ($all (foldl-atom (inspect:reverse $premises) $goal $body $args
                    (let $ty (cons-atom $family $args) (quote (Pi _ $ty $body)))))
          ($type (tel:forall $types (tel:cut $slots $all)))
          ($calls (map-atom $premises $args (cons-atom $guide $args)))
          ($lhs (cons-atom $guide $inputs))
          ($value (tel:app $tag (eqs:append $slots $calls)))
          ($paths (map-atom $premises $args
                    (tel:cut $slots (index-atom $args (- (size-atom $args) 1)))))
          ($n (size-atom $slots)) ($p (- $n (size-atom (cdr-atom $fields))))
          ($info (At $tag $ctor $n $p $paths $order)))
      (quote (Demand ($tag $type) (Record (= $lhs $value)) $info))))

(= (inspect:pair $mode $context $entry $row)
   (let* (((Context $name $prefix $ps $types $out $xs) $context)
          ($branch (ind:branch $context $entry))
          ((Branch $ctor $slots $domains $fields $inputs $T) $branch)
          ($rhs (ind:fit (cons-atom $name $inputs) $slots $row)))
     (case $rhs
       (((Contextual $n $t)
          (case (ind:arm () $name (size-atom $prefix) $branch $rhs)
             (((Arm $c $r $l)
                (let $d (inspect:case $mode $name $branch $rhs)
                   (quote (Both (Arm $c $r $l) $d))))
              ($why $why))))
        (Escaped ExtraVariable)
        ($bad Coverage)))))

(= (inspect:plan $mode $F $description $source)
   (case (decons-atom (cdr-atom $source))
     ((($spec $rows)
       (case (ind:layout () $F $description $spec $rows)
         (((Layout $sig $context $ctors $ordered)
            (let* (($pairs (map-atom (range-atom 0 (size-atom $ctors)) $i
                              (inspect:pair $mode $context (index-atom $ctors $i) (index-atom $ordered $i))))
                   ($ok (foldl-atom $pairs Ready $st $e
                          (case $e (((Both $arm $demand) $st) ($why $why))))))
              (if (== $ok Ready)
                  (quote (Plan $sig $context $pairs))
                  $ok)))
          ($why $why))))
      ($bad MissingSignature))))

(= (inspect:generate $F $description $level (Plan $sig $context $pairs))
   (let* (((Context $name $prefix $ps $types $out $xs) $context)
          ($family (inspect:family $name))
          ($guide (inspect:guide $name))
          ($kind (tel:forall $types (tel:cut $xs (Sort $level))))
          ($target (tel:forall $types (tel:cut $xs (cons-atom $family $xs))))
          ($ctors (map-atom $pairs (Both $a (Demand $d $e $i)) $d))
          ($rows (map-atom $pairs (Both $a (Demand $d $e $i)) $e))
          ($view (map-atom $pairs (Both $a (Demand $d $e $i)) $i))
          ($arms (map-atom $pairs (Both $a $b) $a))
          ($params (size-atom $prefix))
          ($constructors (cons-atom Constructors $ctors))
          ($decl (quote (Record (: $family (Inductive $params $kind $constructors)))))
          ($spec (quote (Record (: $guide $target))))
          ((Compiled $arity $block $laws) (ind:build $F $sig $context $arms)))
      (case (ind:group (cons-atom $arity ()) $F $description $spec $rows)
        (((Compiled $gt $gb $gl)
           (let* (($suffix (cons-atom $decl (eqs:append $gb $gl)))
                  ($full (eqs:append $block (eqs:append $laws $suffix))))
             (quote (Generated $name $view $full))))
         ($bad (NotTranslated $bad))))))

(= (inspect:batch $mode $base $sources)
   (if (and (== (get-metatype $sources) Expression) (not (== $sources ())))
       (let* (($items (map-atom $sources $item
                       (case $item
                         (((On $F $source) (inspect:derive $mode $base $F $source))
                          ($bad (NotTranslated ExpectedGroup))))))
              ($ok (foldl-atom $items Ready $prior $item
                     (case $item (((Generated $name $view $body) $prior) ($why $why))))))
         (if (== $ok Ready)
             (let* (($prefix (ind:basis $base))
                    ($body (foldl-atom (inspect:reverse $items) () $acc (Generated $name $view $rows)
                             (eqs:append $rows $acc)))
                    ($m (module:install (cons-atom Source (eqs:append $prefix $body)))))
               (case (module:scoped $m)
                 ((not-installed $m)
                  ($other
                    (let $plans (map-atom $items (Generated $name $view $rows)
                                  (quote (Inspection $m $name $view)))
                       (quote (Inspections $plans)))))))
             $ok))
       (NotTranslated ExpectedGroup)))

(= (inspect:one $mode $base $F $source)
   (case (inspect:batch $mode $base (quote ((On $F $source))))
      (((Inspections ($plan)) $plan) ($other $other))))

(= (inspect:install $base $F $source)
   (inspect:one Shared $base $F $source))
(= (inspect:occurrences $base $F $source)
   (inspect:one Occurrences $base $F $source))

(= (inspect:derive $mode $base $F $source)
   (if (and (== (tel:head $source) Source) (not (== (tel:args $source) ())))
     (case (module:query $base (quote (type:induction $F)))
       (((Answers ((Induction $id $shape)))
         (case (inspect:plan $mode $F $shape $source)
            (((Plan $sig $context $pairs)
              (let* (((Inductive $n $kind $ctors) $shape)
                     ((Telescope $args $result) (tel:spine (Contextual 0 $kind)))
                     ((Sort $level) (tel:apply $result (tel:fresh (size-atom $args)))))
                (inspect:generate $F $shape $level (quote (Plan $sig $context $pairs)))))
             ($why (NotTranslated $why)))))
        ($missing (NotTranslated UnknownFamily))))
     (NotTranslated MissingSignature)))

(= (inspect:module (Inspection $m $name $view)) $m)
(= (inspect:witness (Inspection $m $name $view) $args)
   (let $expression (cons-atom Ref (cons-atom (inspect:guide $name) $args))
      (module:query $m (quote (type:normal $expression)))))

; Describe a route before evaluating the child. Two projections can
; receive the same term and still be different inspection requests.
(= (inspect:route $m $p $xs $path)
   (case (scope:view $path)
     (((Bound $i) (Field (- (- (size-atom $xs) $p) (+ $i 1))))
      ((Children ($op $q))
         (let* (((Leaf $side) (scope:view $op)) ($next (inspect:route $m $p $xs $q)))
           (quote ($side $next))))
      ((Children ($op $q $arg))
         (let* (($fn (inspect:route $m $p $xs $q)) ($v (tel:apply $arg $xs)))
           (case (module:query $m (quote (type:normal $v)))
             (((Answers ((Normal $T $value))) (quote (App $fn $value)))
              ($notInferred (quote (App $fn (Written $v))))))))
      ($bad UnknownRoute))))

; The original fields belong to the index. Only the extra fields are
; evidence of inspections, and only they need constructor forms.
(= (inspect:tree $m $view $fields $term)
   (let* (($head (tel:head $term))
          ($found (filter-atom $view (At $tag $ctor $n $p $paths $order) (== $head $tag))))
     (case $found
       ((((At $tag $ctor $n $p $paths $order))
          (let* (($as (tel:args $term)) ($k (size-atom $paths)))
            (if (== (size-atom $as) (+ $n $k))
                (let* (($xs (tel:take $as $n))
                       ($label (if (== $fields (cons-atom $ctor ()))
                                   (quote (SelectedFields $ctor $xs)) $ctor))
                       ($children (map-atom (range-atom 0 $k) $i
                          (let* (($path (index-atom $paths $i))
                                 ($key (inspect:route $m $p $xs $path))
                                 ($tree (inspect:tree $m $view $fields (index-atom $as (+ $n $i)))))
                             (quote ($key $tree))))))
                  (quote (Visit $label $order $children)))
                Gap)))
        ($noConstructor Gap)))))

(= (inspect:first Gap) (AtPath ()))
(= (inspect:first (Visit $name $order $children))
   (foldl-atom $children Exposed $prior ($key $tree)
      (if (== $prior Exposed)
          (case (inspect:first $tree)
             ((Exposed Exposed)
              ((AtPath $tail) (AtPath (cons-atom $key $tail)))))
          $prior)))

(= (inspect:read $plan $args) (inspect:project $plan $args ()))

; An optional singleton list selects the constructor whose actual
; input fields should travel with each occurrence of its label.
(= (inspect:project $plan $args $fields)
   (let (Inspection $m $name $view) $plan
     (case (inspect:witness $plan $args)
       (((Answers ((Normal $T $value)))
          (let $tree (inspect:tree $m $view $fields $value)
            (case (inspect:first $tree)
              ((Exposed (quote (Exposed $tree)))
               ((AtPath $path) (quote (Obstructed $path $tree)))))))
        ($other (quote (Undetermined $other)))))))

; Neither interpretation is obtained from the inspection report.
(= (inspect:compare $plan $args)
   (let* (((Inspection $m $name $view) $plan)
          ($tree (inspect:read $plan $args))
          ($call (cons-atom $name $args))
          ($term (module:query $m (cons-atom Ref $call)))
          ($live (module:query $m $call)))
      (quote (Compared $tree $term $live))))

; Fold the stored children once. The schedule, not the number of
; fields, determines how many entries the unfolded inspection has.
(= (inspect:entries (Visit $name $order $children))
   (let $counts (map-atom $children ($key $tree) (inspect:entries $tree))
     (foldl-atom $order 1 $total $i (+ $total (index-atom $counts $i)))))

(= (inspect:count $report)
   (case $report
      (((Exposed $tree) (Entries (inspect:entries $tree)))
       ((Obstructed $path $tree) (Obstructed $path))
       ($other $other))))

; Explicit occurrence observer. Do not unfold to decide readiness.
(= (inspect:unroll Gap) Gap)
(= (inspect:unroll (Visit $name $order $children))
   (let* (($items (map-atom $children ($key $tree)
                    (let $more (inspect:unroll $tree) (quote ($key $more)))))
          ($edges (map-atom $order $i (index-atom $items $i))))
     (quote (Node $name $edges))))
(= (inspect:unfold $report)
   (case $report
      (((Exposed $tree) (inspect:unroll $tree))
       ((Obstructed $path $tree) (inspect:unroll $tree))
       ($other $other))))
