; Scope changes use a single traversal. A product binds in its result,
; and an explicit substitution binds in its body.
(= (gslt:edit-index $edit $depth $i)
   (case $edit
     (((CheckRule $types)
       (if (and (>= $i 0) (< $i $depth)) (bvar $i)
           (gslt:bad "a rule index is outside its binder" ($i $depth))))
      ((CheckNotation $formals $items)
       (if (and (>= $i 0) (< $i $depth)) (bvar $i) (gslt:bad "a notation index is outside its binder" $i)))
      ($other (if (< $i $depth) (bvar $i)
       (case $edit
         (((ShiftIndices $k)
           (case (ast:shift-index $depth $k $i)
             (((AST:Fault $why $where) (gslt:bad $why $where))
              ($index $index))))
          ((SubstituteIndex $value)
           (if (== $i $depth) (gslt:lift-pattern 0 $depth $value) (bvar (- $i 1))))
          ((SubstituteScope $arguments)
           (case (gslt:nth $arguments (- $i $depth))
             (((some $argument) (gslt:lift-pattern 0 $depth $argument))
              (none (bvar (- $i (gslt:length $arguments)))))))
          ($operation (bvar $i)))))))))
(= (gslt:edit-name $edit $depth $name)
   (case $edit
     (((InstantiateFormals $names $args)
       (case (gslt:lookup-arg $name $names $args)
         (((some $value) (gslt:lift-pattern 0 $depth $value)) (none (fvar $name)))))
      ((CheckNotation $formals $items)
       (if (gslt:member $name $formals) (fvar $name) (gslt:bad "a notation name needs a formal" $name)))
      ($other (fvar $name)))))
; One interpretation object carries sort, operator, judgment, rule, equation,
; and unordered-collection images across elaboration, transport, and search.
(= (gslt:interp-empty) (Interpretation LNil LNil LNil LNil LNil LNil))
(= (gslt:interp-syntax $sorts $ops $judgments) (Interpretation $sorts $ops $judgments LNil LNil LNil))
(= (gslt:interp-stage $sorts $ops $rules $equations $collections)
   (Interpretation $sorts $ops LNil $rules $equations $collections))
(= (gslt:interp-replace $old $new $mapping)
   (Interpretation LNil (LCons ($old (Ctor $new $mapping)) LNil) LNil LNil LNil LNil))
(= (gslt:interp-sorts (Interpretation $sorts $_ $_2 $_3 $_4 $_5)) $sorts)
(= (gslt:interp-ops (Interpretation $_ $ops $_2 $_3 $_4 $_5)) $ops)
(= (gslt:interp-judgments (Interpretation $_ $_2 $judgments $_3 $_4 $_5)) $judgments)
(= (gslt:interp-rules (Interpretation $_ $_2 $_3 $rules $_4 $_5)) $rules)
(= (gslt:interp-equations (Interpretation $_ $_2 $_3 $_4 $equations $_5)) $equations)
(= (gslt:interp-collections (Interpretation $_ $_2 $_3 $_4 $_5 $collections)) $collections)
(= (gslt:interp-with-judgments (Interpretation $s $o $_ $r $e $c) $judgments)
   (Interpretation $s $o $judgments $r $e $c))
(= (gslt:interp-identity (Interpretation $_ $_2 $_3 $_4 $_5 $collections))
   (Interpretation LNil LNil LNil LNil LNil $collections))
(= (gslt:edit-interpretation-op $ops $label $arguments)
   (case (if (== (get-type $label) String) (gslt:lookup-type $ops $label) none)
     ((none (apply $label $arguments))
      ((some (Ctor $new $mapping))
       (if (gslt:fits-arguments $mapping $arguments)
           (apply $new (gslt:map-arguments $mapping $arguments))
           (gslt:bad "a replaced constructor has the wrong number of operands" ($label $arguments))))
      ((some (OpTemplate $formals $body $_))
       (if (== (gslt:length $formals) (gslt:length $arguments))
           (gslt:instantiate-data $formals $arguments $body)
           (gslt:bad "a notation call has the wrong number of arguments" $label)))
      ((some $_2) (apply $label $arguments)))))
(= (gslt:edit-sort-name $edit $sort)
   (case $edit
     (((RenameSort $old $new $family $bound) (if (== $sort $old) $new $sort))
      ((Interpretation $sorts $_ $_2 $_3 $_4 $_5) (gslt:get-or (gslt:lookup-type $sorts $sort) $sort))
      ($other $sort))))
(= (gslt:edit-application $edit $label $arguments)
   (case $edit
     (((SortScope $declared)
       (let $head (case $arguments
                   (((LCons $_ LNil)
                     (if (gslt:member $label $declared) $label
                         (case $label (("Vec" Vec) ("HashBag" HashBag) ("HashSet" HashSet) ($_2 $label)))))
                    ($_3 $label)))
         (apply $head $arguments)))
      ((RenameSort $old $new $family $bound)
       (apply (if (== $family none) $label (gslt:rename-name $old $new $label)) $arguments))
      ((Interpretation $_4 $ops $_5 $_6 $_7 $_8) (gslt:edit-interpretation-op $ops $label $arguments))
      (OpenApplications
       (if (or (== $label invoke) (== $label open-body))
           (case $arguments
             (((LCons $function $operands) (gslt:explicit-application $function $operands))
              (LNil (apply $label LNil))))
           (apply $label $arguments)))
      ((ReadNotation $definitions) (gslt:expand-notation $definitions $label $arguments))
      ((CheckRule $types)
       (case ($label $arguments)
         (((invoke (LCons (fvar $name) (LCons $value $rest)))
           (case (gslt:lookup-type $types $name)
             (((some (tbase $sort)) (gslt:bad "application needs a function type" ($name $sort)))
              ($other (apply $label $arguments)))))
          ($other (apply $label $arguments)))))
      ((CheckNotation $formals $items)
       (if (or (or (== $label invoke) (== $label open-body)) (gslt:has-label $items (lbl term $label)))
           (apply $label $arguments)
           (gslt:bad "a notation head needs a declaration or an earlier notation" $label)))
      ($other (apply $label $arguments)))))
; The AST fold supplies the scoped children. Keep constructor images
; and typed application arguments specific to the source language.
(= (gslt:edit-pattern $edit $depth $p)
   (case (ast:fold-extended gslt:edit-node gslt:enter gslt:edit-extension (Editing $edit $depth) $p)
     (((AST:Fault $why $where) (gslt:bad $why $where))
      ($value $value))))
(= (gslt:enter (Editing $edit $depth) $kind $hint)
   (Editing $edit (ast:depth-push $depth $kind $hint)))

(= (gslt:edit-node (Editing $edit $depth) $p)
   (case $p
     (((bvar $i) (gslt:edit-index $edit $depth $i))
      ((fvar $name) (gslt:edit-name $edit $depth $name))
      ((apply (instantiated $l $types) $args)
       (case (gslt:edit-application $edit $l $args)
         (((apply $head $fields) (apply (instantiated $head (gslt:edit-types $edit $depth $types)) $fields))
          ($other $other))))
      ((apply $l $args) (gslt:edit-application $edit $l $args))
      ((lambda $_hint $b) (if (== $edit EraseHints) (lambda none $b) $p))
      ((mlambda $n $_hints $b) (if (== $edit EraseHints) (mlambda $n LNil $b) $p))
      ; A formal stands for a term. The collection matcher owns tail
      ; bindings and splices them at the receiving collection.
      ((coll $kind $elems $rest)
       (case $edit
         (((CheckNotation $formals $items)
           (if (== $rest none) $p (gslt:bad "a notation body uses terms for collection members" $rest)))
          ($other $p))))
      ($other $other))))

(= (gslt:edit-extension (Editing $edit $depth) $p)
   (case $p
     (((LVar $id $level)
       (case $edit
         (((WalkLogic $bindings)
           (case (logic:lookup-var $id $bindings)
             (((some $term) (gslt:edit-pattern $edit $depth $term))
              (none $p))))
          ($other $p))))
      ((Eigen $id $level) $p)
      ((sort-arrow $domain $result)
       (gslt:edit-product $edit $depth arrow $domain $result))
      ((sort-pi $name $domain $result)
       (gslt:edit-product $edit $depth (pi $name) $domain $result))
      ; Rigid indices and other opaque data carry their own identity.
      ($other (if (== (get-type $other) String) (gslt:edit-sort-name $edit $other) $other)))))

(= (gslt:edit-product $edit $depth $kind $domain $result)
   (let* (($slot (Editing $edit $depth))
          ((Editing $next $inner) (case $kind
              ((arrow $slot)
               ((pi $n) (gslt:enter $slot single (some $n))))))
          ($before (gslt:edit-pattern $edit $depth $domain))
          ($after (gslt:edit-pattern $next $inner $result)))
     (case ($before $after)
       ((((gslt:bad $s $d) $_b) (gslt:bad $s $d))
        (($_a (gslt:bad $s $d)) (gslt:bad $s $d))
        (($a $b) (case $kind
                   ((arrow (sort-arrow $a $b))
                    ((pi $n) (sort-pi (if (== $edit EraseHints) none $n) $a $b)))))))))

; A term that binds a name, or several.
(= (gslt:is-abstraction $term)
   (case $term (((lambda $_ $_2) True) ((mlambda $_ $_2 $_3) True) ($_4 False))))

(= (gslt:edit-patterns $edit $depth LNil) LNil)
(= (gslt:edit-patterns $edit $depth (LCons $p $ps))
   (LCons (gslt:edit-pattern $edit $depth $p) (gslt:edit-patterns $edit $depth $ps)))
; Only lowering can cross into bound slots. Return a failure for the
; whole expression even when the offending index occurs under a product.
(= (gslt:shifted $k $term)
   (if (>= $k 0) $term
       (case (gslt:bad-in $term) (((some $bad) $bad) (none $term)))))
(= (gslt:lift-pattern $cut $k $p)
   (if (== $k 0) $p (gslt:shifted $k (gslt:edit-pattern (ShiftIndices $k) $cut $p))))
; A dependent family head is in sort position. A bare sort
; renaming acts there too, leaving indices in term position.
(= (gslt:edit-family $edit $depth $sort)
   (case (Pair $edit $sort)
     (((Pair (Interpretation $sorts $ops $_ $_2 $_3 $_4) (apply $head $indices))
       (case (gslt:lookup-type $ops $head)
         ((none (apply (gslt:edit-sort-name $edit $head) (gslt:edit-patterns $edit $depth $indices)))
          ($some (gslt:edit-pattern $edit $depth $sort)))))
      ($other (gslt:edit-pattern $edit $depth $sort)))))

(= (gslt:edit-type $edit $depth (tbase $sort))
   (let $ordinary (gslt:indexed-type (gslt:pattern-sort (gslt:edit-family $edit $depth $sort)))
     (case $edit
       (((RenameSort $old $new $family $bound)
         ; Within a scheme, a bare name refers to the nearest parameter.
         ; An export into that scope must still name the global family.
         (if (gslt:member $sort $bound) (tbase $sort)
             (if (and (== $sort $old) (gslt:member $new $bound)) (tfamily $new LNil) $ordinary)))
        ($other $ordinary)))))
(= (gslt:edit-type $edit $depth (tfamily $head $args))
   (tfamily (gslt:edit-sort-name $edit $head) (gslt:edit-types $edit $depth $args)))
(= (gslt:edit-types $edit $depth LNil) LNil)
(= (gslt:edit-types $edit $depth (LCons $t $ts))
   (LCons (gslt:edit-type $edit $depth $t) (gslt:edit-types $edit $depth $ts)))
(= (gslt:edit-type $edit $depth (tarrow $domain $result))
   (tarrow (gslt:edit-type $edit $depth $domain) (gslt:edit-type $edit $depth $result)))
(= (gslt:edit-type $edit $depth (tpi $name $domain $result))
   (tpi $name (gslt:edit-type $edit $depth $domain) (gslt:edit-type $edit (+ $depth 1) $result)))
(= (gslt:edit-type $edit $depth (tcoll $kind $element)) (tcoll $kind (gslt:edit-type $edit $depth $element)))
(= (gslt:edit-type $edit $depth (tmulti $type)) (tmulti (gslt:edit-type $edit $depth $type)))
(= (gslt:lift-type $cut $k $type)
   (gslt:shifted $k (gslt:edit-type (ShiftIndices $k) $cut $type)))
(= (gslt:open-type $type $value) (gslt:edit-type (SubstituteIndex $value) 0 $type))
(= (gslt:instantiate-type $type $arguments) (gslt:edit-type (SubstituteScope $arguments) 0 $type))
; Stored binder names are print hints. Compare their scoped domains and
; codomains using the bound indices of the type.
(= (gslt:same-type $a $b)
   (if (== $a $b) True
       (case (Pair $a $b)
         (((Pair (tpi $name $domain $codomain) (tpi $other $before $after))
           (and (gslt:same-type $domain $before) (gslt:same-type $codomain $after)))
          ((Pair (tarrow $domain $codomain) (tarrow $before $after))
           (and (gslt:same-type $domain $before) (gslt:same-type $codomain $after)))
          ((Pair (tcoll $kind $left) (tcoll $kind $right)) (gslt:same-type $left $right))
          ((Pair (tmulti $left) (tmulti $right)) (gslt:same-type $left $right))
          ((Pair (tbase $left) (tbase $right)) (== (gslt:erase $left) (gslt:erase $right)))
          ($other False)))))
; A homogeneous group introduces its arguments from left to right.
; Each domain is stored where that argument is introduced. An outer
; variable is therefore one place farther away at the next argument.
(= (gslt:extend-domains $arity $domain $bound)
   (if (== $arity 0) $bound
       (let $one (LCons $domain $bound)
         (if (== $arity 1) $one
             (gslt:extend-domains (- $arity 1) (gslt:lift-type 0 1 $domain) $one)))))

; A product already contains a body in the extended context. The
; result of an arrow belongs to the outer context and must be lifted
; by the number of binders opened by this occurrence.
(= (gslt:open-abstraction-sort $bound $mode $type)
   (case ($mode $type)
     (((single (tpi $_ $d $c)) (Opened (LCons $d $bound) $c))
      ((single (tarrow (tmulti $_2) $_3)) none)
      ((single (tarrow $d $c)) (Opened (LCons $d $bound) (gslt:lift-type 0 1 $c)))
      (((multi $k) (tarrow (tmulti $d) $c))
       (Opened (gslt:extend-domains $k $d $bound) (gslt:lift-type 0 $k $c)))
      ($_4 none))))

(= (gslt:bound-has-type $bound $index $expected)
   (case (gslt:bound-type $bound $index)
     (((some $actual) (gslt:same-type $actual $expected)) (none False))))

(= (gslt:bound-type $bound $index)
   (case (gslt:nth $bound $index)
     (((some $type) (some (gslt:lift-type 0 (+ $index 1) $type)))
      (none none))))
(= (gslt:drop-first LNil) LNil)
(= (gslt:drop-first (LCons $x $xs)) $xs)
; A syntactic lambda application denotes the corresponding explicit substitution.
(= (gslt:application-subst $f $a)
   (case $f
     (((lambda $o $body) (some (subst $body $a)))
      ((mlambda $k $ns $body)
       (if (== $k 1) (some (subst $body $a))
           (if (> $k 1) (some (subst (mlambda (- $k 1) (gslt:drop-first $ns) $body) $a)) none)))
      ((subst $fn $r) (case (gslt:application-subst $fn (gslt:lift-pattern 0 1 $a)) (((some $s) (some (subst $s $r))) (none none))))
      ($other none))))
(= (gslt:explicit-application $function LNil) $function)
(= (gslt:explicit-application $function (LCons $argument $rest))
   (case (gslt:application-subst $function $argument)
     (((some $body) (gslt:explicit-application $body $rest))
      (none (apply invoke (LCons $function (LCons $argument $rest)))))))
(= (gslt:explicit-subst $p) (gslt:edit-pattern OpenApplications 0 $p))

; each collection literal at the kind of the position it fills, read top-down from the sort the
; position expects (CollectionLiteralKinds.rekind)
(= (gslt:rekind $mode $terms $expected $p)
   (case $p
     ; what the expected sort says about a function with its arguments
     (((apply invoke (LCons $function $args))
       (apply invoke (LCons (gslt:rekind $mode $terms (gslt:function-sort $args $expected) $function)
                       (gslt:rekind-args $mode $terms $args LNil))))
      ((apply $label $args) (apply $label (gslt:rekind-args $mode $terms $args (gslt:params-of $label $terms))))
      ((lambda $o $body) (lambda $o (gslt:rekind $mode $terms (gslt:codomain $expected) $body)))
      ((mlambda $k $ns $body)
       (let $depth (case $expected (((some $type) (gslt:telescope-depth $type)) (none 0)))
         (if (gslt:multi-opens $k $ns $depth)
             (gslt:rekind $mode $terms $expected (gslt:expand-binders $k $ns $body))
             (let $result (case $expected
                     (((some (tarrow (tmulti $_) $c)) (some (gslt:lift-type 0 $k $c)))
                      ($_2 (gslt:codomain $expected))))
               (mlambda $k $ns (gslt:rekind $mode $terms $result $body))))))
      ((subst $body $value) (subst (gslt:rekind $mode $terms $expected $body) (gslt:rekind $mode $terms none $value)))
      ((coll $k $elems $rest)
       (let* (($kind (case $expected (((some (tcoll $actual $element)) $actual) ($else $k))))
              ($role (gslt:collection-role $mode $terms $kind $expected))
              ($items (gslt:rekind-list $mode $terms (gslt:role-element $role) $elems)))
         (gslt:at-role $role (coll $kind $items $rest))))
      ($other $other))))
(= (gslt:function-sort LNil $expected) $expected)
(= (gslt:function-sort (LCons $_ $args) $expected)
   (case (gslt:function-sort $args $expected)
     (((some $sort) (some (tarrow unsorted $sort))) (none none))))
(= (gslt:codomain $expected)
   (case $expected
     (((some (tarrow $d $c)) (some (gslt:lift-type 0 1 $c)))
      ((some (tpi $name $d $c)) (some $c))
      ($other none))))
(= (gslt:rekind-list $mode $terms $e LNil) LNil)
(= (gslt:rekind-list $mode $terms $e (LCons $p $ps)) (LCons (gslt:rekind $mode $terms $e $p) (gslt:rekind-list $mode $terms $e $ps)))
; arguments at their parameters' sorts, those beyond the parameters at no sort
(= (gslt:rekind-args $mode $terms LNil $params) LNil)
(= (gslt:rekind-args $mode $terms (LCons $a $as) LNil) (LCons (gslt:rekind $mode $terms none $a) (gslt:rekind-args $mode $terms $as LNil)))
(= (gslt:rekind-args $mode $terms (LCons $a $as) (LCons $param $params))
   (LCons (gslt:rekind $mode $terms (gslt:parameter-type $param) $a) (gslt:rekind-args $mode $terms $as $params)))
; the sort an argument of a parameter has (WellSorted.parameterType?)
(= (gslt:parameter-type $p)
   (case $p
     (((psimple $n $t) (some $t))
      ((pabs $o $n (tarrow $d $c)) (some (tarrow $d $c)))
      ((pabs $o $n (tpi $name $d $c)) (some (tpi $name $d $c)))
      ((pabs $o $n (tbase $b)) (some (tarrow (tbase $b) (tbase $b))))
      ((pabs $o $n (tfamily $f $as)) (some (tarrow (tfamily $f $as) (tfamily $f $as))))
      ((pmulti $ns $n (tarrow (tmulti $d) $c)) (some (tarrow (tmulti $d) $c)))
      ((pmulti $ns $n (tbase $b)) (some (tarrow (tmulti (tbase $b)) (tbase $b))))
      ($other none))))
; A written constructor fixes the carrier of its argument. Only the
; renderer spreads collection elements into the selected constructor.
(= (gslt:represent-term $terms $p) (gslt:rekind notation $terms none (gslt:explicit-subst $p)))
