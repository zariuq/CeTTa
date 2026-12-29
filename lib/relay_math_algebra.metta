; Checked equational algebra over authored GSLT .module presentations.
;
; Theories are parsed and assembled at runtime through CeTTa's module-core
; reader; no theory laws or signatures are hardcoded here. Theory maps carry
; explicit Birkhoff equational proofs for every source equation, theorem
; transport compiles proofs structurally and independently re-checks the
; result in the target theory. A finite check produces a table. The
; dependent checker judges closed equations in a development, not the
; live execution of a function. A sample test establishes neither.

!(import-as! &self lib_module module)
!(import! &self langdef)
!(import! &self relay (reverse))

; ============================================================================
; 1. Tuple, association-list, and LCons utilities
; ============================================================================

(= (algebra:expr? $t)
   (if (== (get-metatype $t) Expression) (not (== $t ())) False))

(= (algebra:one $x) (cons-atom $x ()))

(= (algebra:lcons->tuple LNil) ())
(= (algebra:lcons->tuple (LCons $h $t))
   (cons-atom $h (algebra:lcons->tuple $t)))

(= (algebra:mem? $x $xs)
   (foldl-atom $xs False $acc $y (or $acc (== $x $y))))

(= (algebra:distinct? $xs)
   (car-atom
     (foldl-atom $xs (True ()) $st $x
       (let ($ok $seen) $st
         (if (not $ok) (False $seen)
           (if (algebra:mem? $x $seen) (False $seen)
             (True (cons-atom $x $seen))))))))

(= (algebra:lookup $key $pairs)
   (foldl-atom $pairs None $found $pair
     (if (== $found None)
       (if (algebra:expr? $pair)
         (let ($k $v) $pair (if (== $k $key) (Found $v) None))
         None)
       $found)))

(= (algebra:zip $xs $ys)
   (if (or (== $xs ()) (== $ys ())) ()
     (cons-atom ((car-atom $xs) (car-atom $ys))
                (algebra:zip (cdr-atom $xs) (cdr-atom $ys)))))

(= (algebra:concat-map $xs $fn)
   (foldl-atom $xs () $acc $x (union-atom $acc ($fn $x))))

; ============================================================================
; 2. Reading and extracting authored GSLT .module presentations
; ============================================================================

(= (algebra:parse-module $id $source-text)
   (let* (($reader (langdef:load-baked-parser "module-core-reader"))
          ($parsed (module:read-text $reader $id $source-text))
          ($_ (langdef:close-parser $reader)))
     (if (and (algebra:expr? $parsed) (== (car-atom $parsed) ModuleValueV1))
       (ModuleParsed $id $parsed)
       (ModuleRejected $id $parsed))))

(= (algebra:extract-sorts $types)
   (map-atom (algebra:lcons->tuple $types) $td
     (case $td
       (((TypeDecl $name $carrier) $name)
        ($other (BadType $other))))))

; A projection to simple equational algebra is partial. Keep the
; original application at every boundary if a field, scope or premise
; cannot be represented. Never issue an ordinary Theory with missing
; hypotheses or a suspended expression in a sort slot.
(= (algebra:pending-field $value)
   (case $value
     (((algebra:extract-param-sort $_) True)
      ((algebra:extract-term $_) True)
      ((algebra:extract-binding $_) True)
      ($other False))))
(= (algebra:pending-fields $values)
   (foldl-atom $values False $waiting $v
      (if $waiting True (algebra:pending-field $v))))

(= (algebra:extract-param-sort $p)
   (case $p
     (((TermSimple $name (TBase $sort)) $sort)
      ($other (quote (algebra:extract-param-sort $p))))))

(= (algebra:operation $label $cat $params)
   (let $args (map-atom (algebra:lcons->tuple $params) $p (algebra:extract-param-sort $p))
     (if (algebra:pending-fields $args) None (Op $label $args $cat))))

(= (algebra:extract-ops $terms)
   (let $ops (map-atom (algebra:lcons->tuple $terms) $gr
           (case $gr
             (((GrammarRule $label $cat $params $syntax $eval)
               (algebra:operation $label $cat $params))
              ((GrammarRuleV2 $label $cat $params $syntax $eval $alg)
               (algebra:operation $label $cat $params))
              ($other (BadRule $other)))))
     (if (algebra:mem? None $ops) (quote (algebra:extract-ops $terms)) $ops)))

(= (algebra:extract-term $pat)
   (case $pat
     (((FVar $v) (Var $v))
      ((PApp $op $args)
       (let $fields (map-atom (algebra:lcons->tuple $args) $a (algebra:extract-term $a))
         (if (algebra:pending-fields $fields)
             (quote (algebra:extract-term $pat)) (App $op $fields))))
      ($other (quote (algebra:extract-term $pat))))))

(= (algebra:extract-binding $b)
   (case $b
     (((TypeBinding $v (TBase $s)) ($v $s))
      ($other (quote (algebra:extract-binding $b))))))

(= (algebra:law $name $ctx $lhs $rhs)
   (let* (($fields (map-atom (algebra:lcons->tuple $ctx) $b (algebra:extract-binding $b)))
          ($left (algebra:extract-term $lhs)) ($right (algebra:extract-term $rhs)))
     (if (or (algebra:pending-fields $fields)
             (or (algebra:pending-field $left) (algebra:pending-field $right)))
         None (Eq $name $fields $left $right))))

(= (algebra:extract-eqs $eqs)
   (let $laws (map-atom (algebra:lcons->tuple $eqs) $eq
           (case $eq
             (((Equation $name $ctx LNil $lhs $rhs) (algebra:law $name $ctx $lhs $rhs))
              ((ScopedEquationV1 $name $ctx LNil $lhs $rhs RuleBindingNone)
               (algebra:law $name $ctx $lhs $rhs))
              ((Equation $_ $_1 $_2 $_3 $_4) None)
              ((ScopedEquationV1 $_ $_1 $_2 $_3 $_4 $_5) None)
              ($other (BadEquation $other)))))
     (if (algebra:mem? None $laws) (quote (algebra:extract-eqs $eqs)) $laws)))

(= (algebra:first-bad $items $ok-head)
   (foldl-atom $items None $bad $it
     (if (== $bad None)
       (if (and (algebra:expr? $it) (== (car-atom $it) $ok-head)) None (Found $it))
       $bad)))

(= (algebra:projection $result $call)
   (case $result
     (((Theory $_ $_1 $_2 $_3) $result)
      ((TheoryRefused $_ $_1) $result)
      ($held $call))))

(= (algebra:extract-core $theory-name $core)
   (let $result (case $core
           (((GSLTLanguageDefWireV1 $name $types $terms $eqs $rews)
             (algebra:finish-theory $name $types $terms $eqs))
            ((LanguageDefV2 $name $types $terms $eqs $rews)
             (algebra:finish-theory $name $types $terms $eqs))
            ($err (TheoryRefused $theory-name $err))))
     (algebra:projection $result (quote (algebra:extract-core $theory-name $core)))))

(= (algebra:finish-theory $name $types $terms $eqs)
   (let* (($sorts (algebra:extract-sorts $types))
          ($ops (algebra:extract-ops $terms))
          ($equations (algebra:extract-eqs $eqs)))
     (case (filter-atom $sorts $sort (case $sort (((BadType $_) True) ($valid False))))
       ((()
         (case ($ops $equations)
           ((((algebra:extract-ops $_) $_1) (quote (algebra:finish-theory $name $types $terms $eqs)))
            (($_ (algebra:extract-eqs $_1)) (quote (algebra:finish-theory $name $types $terms $eqs)))
            ($projected
             (case (algebra:first-bad $ops Op)
               (((Found $b) (TheoryRefused $name $b))
                (None
                 (case (algebra:first-bad $equations Eq)
                   (((Found $b2) (TheoryRefused $name $b2))
                    (None (Theory $name $sorts $ops $equations)))))))))))
        ($bad (TheoryRefused $name (car-atom $bad)))))))

(= (algebra:theory $parsed $theory-name)
   (algebra:projection (algebra:assemble $parsed $theory-name $theory-name)
                       (quote (algebra:theory $parsed $theory-name))))

; Scope equation names by the invocation that introduced them. A let
; reuses those names. Two distinct calls receive distinct names.
(= (algebra:instance-theory $parsed $theory-name)
   (algebra:projection (algebra:assemble $parsed $theory-name (EquationScopeV1 $theory-name))
                       (quote (algebra:instance-theory $parsed $theory-name))))

(= (algebra:assemble $parsed $theory-name $instance)
   (case $parsed
     (((ModuleParsed $id $mod)
       (let $assembled (module:assemble $mod $theory-name LNil LNil OriginViewV1 $instance)
         (if (and (algebra:expr? $assembled) (== (car-atom $assembled) ModulePresentationV1))
           (algebra:projection (algebra:extract-core $theory-name (module:core $assembled $theory-name))
                               (quote (algebra:assemble $parsed $theory-name $instance)))
           (TheoryRefused $theory-name $assembled))))
      ($other (TheoryRefused $theory-name $other)))))

(= (algebra:pending-theory $value)
   (case $value
     (((algebra:theory $_ $_1) True)
      ((algebra:instance-theory $_ $_1) True)
      ((algebra:assemble $_ $_1 $_2) True)
      ((algebra:extract-core $_ $_1) True)
      ((algebra:finish-theory $_ $_1 $_2 $_3) True)
      ($other False))))

(= (algebra:theory-name (Theory $name $sorts $ops $eqs)) $name)
(= (algebra:theory-sorts (Theory $name $sorts $ops $eqs)) $sorts)
(= (algebra:theory-ops (Theory $name $sorts $ops $eqs)) $ops)
(= (algebra:theory-eqs (Theory $name $sorts $ops $eqs)) $eqs)

(= (algebra:find-op (Theory $name $sorts $ops $eqs) $op-name)
   (foldl-atom $ops None $found $op
     (if (== $found None)
       (let (Op $n $args $res) $op (if (== $n $op-name) (Found $op) None))
       $found)))

(= (algebra:find-eq (Theory $name $sorts $ops $eqs) $eq-name)
   (foldl-atom $eqs None $found $eq
     (if (== $found None)
       (let (Eq $n $vars $l $r) $eq (if (== $n $eq-name) (Found $eq) None))
       $found)))

; ============================================================================
; 3. Well-sorted terms and simultaneous substitution
; ============================================================================

(= (algebra:check-ctx (Theory $name $sorts $ops $eqs) $ctx)
   (if (not (algebra:distinct? (map-atom $ctx $b (car-atom $b))))
     (CtxError DuplicateVariable)
     (foldl-atom $ctx Ok $st $b
       (if (== $st Ok)
         (if (and (algebra:expr? $b) (== (size-atom $b) 2))
           (let ($v $s) $b
             (if (algebra:mem? $s $sorts) Ok (CtxError (UnknownSort $s))))
           (CtxError (MalformedBinding $b)))
         $st))))

(= (algebra:term-sort $T $ctx $term)
 (if (algebra:pending-theory $T) (quote (algebra:term-sort $T $ctx $term))
   (case $term
     (((Var $v)
       (case (algebra:lookup $v $ctx)
         (((Found $s) (Sort $s))
          (None (TermError (UnboundVar $v))))))
      ((App $op $args)
       (case (algebra:find-op $T $op)
         ((None (TermError (UnknownOp $op)))
          ((Found (Op $n $arg-sorts $res-sort))
           (if (not (== (size-atom $args) (size-atom $arg-sorts)))
             (TermError (ArityMismatch $op (size-atom $arg-sorts) (size-atom $args)))
             (let $arg-check
               (foldl-atom (algebra:zip $args $arg-sorts) Ok $st $pair
                 (if (== $st Ok)
                   (let ($a $want) $pair
                     (case (algebra:term-sort $T $ctx $a)
                       (((Sort $got) (if (== $got $want) Ok (TermError (SortMismatch $op $want $got))))
                        ($err $err))))
                   $st))
               (if (== $arg-check Ok) (Sort $res-sort) $arg-check)))))))
      ($bad (TermError (MalformedTerm $bad)))))))

(= (algebra:subst-term $subst $term)
   (case $term
     (((Var $v)
       (case (algebra:lookup $v $subst)
         (((Found $img) $img)
          (None (Var $v)))))
      ((App $op $args)
       (App $op (map-atom $args $a (algebra:subst-term $subst $a))))
      ($other $other))))

(= (algebra:check-subst $T $dst-ctx $src-vars $subst)
 (if (algebra:pending-theory $T) (quote (algebra:check-subst $T $dst-ctx $src-vars $subst))
   (if (not (algebra:distinct? (map-atom $subst $p (car-atom $p))))
     (ProofError DuplicateSubstVar)
     (foldl-atom $src-vars Ok $st $vs
       (if (== $st Ok)
         (let ($v $want) $vs
           (case (algebra:lookup $v $subst)
             ((None (ProofError (MissingSubstVar $v)))
              ((Found $img)
               (case (algebra:term-sort $T $dst-ctx $img)
                 (((Sort $got)
                   (if (== $got $want) Ok (ProofError (SubstSortMismatch $v $want $got))))
                  ($err (ProofError $err))))))))
         $st)))))

; ============================================================================
; 4. Equational proof checker
; ============================================================================

(= (algebra:chain $proofs)
   (if (== $proofs ()) (ProofError EmptyChain)
     (let ($first $rest) (decons-atom $proofs)
       (if (== $rest ()) $first
         (Trans $first (algebra:chain $rest))))))

(= (algebra:proof-nodes $proof)
   (case $proof
     (((Refl $t) 1)
      ((Axiom $name $subst) 1)
      ((Sym $p) (+ 1 (algebra:proof-nodes $p)))
      ((Trans $p1 $p2) (+ 1 (+ (algebra:proof-nodes $p1) (algebra:proof-nodes $p2))))
      ((Cong $op $ps) (foldl-atom $ps 1 $acc $p (+ $acc (algebra:proof-nodes $p))))
      ($bad 0))))

(= (algebra:infer-proof $T $ctx $proof)
 (if (algebra:pending-theory $T) (quote (algebra:infer-proof $T $ctx $proof))
   (case $proof
     (((Refl $t)
       (case (algebra:term-sort $T $ctx $t)
         (((Sort $s) (Proved $s $t $t 1))
          ($err (ProofError $err)))))
      ((Axiom $eq-name $subst)
       (case (algebra:find-eq $T $eq-name)
         ((None (ProofError (UnknownAxiom $eq-name)))
          ((Found (Eq $n $vars $lhs $rhs))
           (case (algebra:check-subst $T $ctx $vars $subst)
             ((Ok
               (let* (($l (algebra:subst-term $subst $lhs))
                      ($r (algebra:subst-term $subst $rhs)))
                 (case (algebra:term-sort $T $ctx $l)
                   (((Sort $sl)
                     (case (algebra:term-sort $T $ctx $r)
                       (((Sort $sr)
                         (if (== $sl $sr)
                           (Proved $sl $l $r 1)
                           (ProofError (AxiomSortMismatch $eq-name $sl $sr))))
                        ($err (ProofError $err)))))
                    ($err (ProofError $err))))))
              ($err $err)))))))
      ((Sym $p)
       (case (algebra:infer-proof $T $ctx $p)
         (((Proved $s $l $r $n) (Proved $s $r $l (+ $n 1)))
          ($err $err))))
      ((Trans $p1 $p2)
       (case (algebra:infer-proof $T $ctx $p1)
         (((Proved $s1 $a $b $n1)
           (case (algebra:infer-proof $T $ctx $p2)
             (((Proved $s2 $b2 $c $n2)
               (if (and (== $s1 $s2) (== $b $b2))
                 (Proved $s1 $a $c (+ 1 (+ $n1 $n2)))
                 (ProofError (TransMismatch $b $b2))))
              ($err $err))))
          ($err $err))))
      ((Cong $op $ps)
       (case (algebra:find-op $T $op)
         ((None (ProofError (UnknownOp $op)))
          ((Found (Op $n $arg-sorts $res-sort))
           (if (not (== (size-atom $ps) (size-atom $arg-sorts)))
             (ProofError (CongArityMismatch $op (size-atom $arg-sorts) (size-atom $ps)))
             (let $step
               (foldl-atom (algebra:zip $ps $arg-sorts) (CongAcc () () 1) $acc $pair
                 (case $acc
                   (((CongAcc $ls $rs $cnt)
                     (let ($p $want) $pair
                       (case (algebra:infer-proof $T $ctx $p)
                         (((Proved $got $l $r $k)
                           (if (== $got $want)
                             (CongAcc (union-atom $ls (algebra:one $l))
                                      (union-atom $rs (algebra:one $r))
                                      (+ $cnt $k))
                             (ProofError (CongSortMismatch $op $want $got))))
                          ($err $err)))))
                    ($err $err))))
               (case $step
                 (((CongAcc $ls $rs $cnt) (Proved $res-sort (App $op $ls) (App $op $rs) $cnt))
                  ($err $err)))))))))
      ($bad (ProofError (MalformedProof $bad)))))))

(= (algebra:check-proof $T $ctx $lhs $rhs $proof)
 (if (algebra:pending-theory $T) (quote (algebra:check-proof $T $ctx $lhs $rhs $proof))
   (case (algebra:check-ctx $T $ctx)
     ((Ok
       (case (algebra:term-sort $T $ctx $lhs)
         (((Sort $sl)
           (case (algebra:term-sort $T $ctx $rhs)
             (((Sort $sr)
               (if (not (== $sl $sr))
                 (ProofError (GoalSortMismatch $sl $sr))
                 (case (algebra:infer-proof $T $ctx $proof)
                   (((Proved $sp $gl $gr $nodes)
                     (if (and (== $sp $sl) (and (== $gl $lhs) (== $gr $rhs)))
                       (CheckedProof $T $ctx $lhs $rhs $proof $nodes)
                       (ProofError (GoalMismatch ($lhs $rhs) ($gl $gr)))))
                    ($err $err)))))
              ($err (ProofError $err)))))
          ($err (ProofError $err)))))
      ($err (ProofError $err))))))

(= (algebra:prove $T $thm-name $ctx $lhs $rhs $proof)
 (if (algebra:pending-theory $T) (quote (algebra:prove $T $thm-name $ctx $lhs $rhs $proof))
   (case (algebra:check-proof $T $ctx $lhs $rhs $proof)
     (((CheckedProof $t $c $l $r $p $nodes) (Theorem $thm-name $t $c $l $r $p $nodes))
      ($err $err)))))

(= (algebra:theorem-name (Theorem $n $t $c $l $r $p $k)) $n)
(= (algebra:theorem-name (TransportedTheorem $n $m $t $c $l $r $p $cost)) $n)
(= (algebra:theorem-theory (Theorem $n $t $c $l $r $p $k)) $t)
(= (algebra:theorem-theory (TransportedTheorem $n $m $t $c $l $r $p $cost)) $t)
(= (algebra:theorem-ctx (Theorem $n $t $c $l $r $p $k)) $c)
(= (algebra:theorem-ctx (TransportedTheorem $n $m $t $c $l $r $p $cost)) $c)
(= (algebra:theorem-lhs (Theorem $n $t $c $l $r $p $k)) $l)
(= (algebra:theorem-lhs (TransportedTheorem $n $m $t $c $l $r $p $cost)) $l)
(= (algebra:theorem-rhs (Theorem $n $t $c $l $r $p $k)) $r)
(= (algebra:theorem-rhs (TransportedTheorem $n $m $t $c $l $r $p $cost)) $r)
(= (algebra:theorem-proof (Theorem $n $t $c $l $r $p $k)) $p)
(= (algebra:theorem-proof (TransportedTheorem $n $m $t $c $l $r $p $cost)) $p)
(= (algebra:theorem-nodes (Theorem $n $t $c $l $r $p $k)) $k)
(= (algebra:theorem-nodes (TransportedTheorem $n $m $t $c $l $r $p (TransportCost $s $d))) $d)
(= (algebra:transport-cost (TransportedTheorem $n $m $t $c $l $r $p $cost)) $cost)
(= (algebra:model-stats (CheckedFiniteModel $t $c $stats)) $stats)
(= (algebra:model-stats (CheckedLaws $t $c $ty $ts $ops $proofs $k)) (ModelStats $k $k))

; ============================================================================
; 5. Checked theory maps, proof transport, and map composition
; ============================================================================

(= (algebra:find-op-image $op-map $op-name)
   (foldl-atom $op-map None $found $img
     (if (== $found None)
       (case $img
         (((OpImage $n $params $body) (if (== $n $op-name) (Found $img) None))
          ($other None)))
       $found)))

(= (algebra:find-obligation $obls $eq-name)
   (foldl-atom $obls None $found $obl
     (if (== $found None)
       (case $obl
         (((Obligation $n $proof) (if (== $n $eq-name) (Found $proof) None))
          ($other None)))
       $found)))

(= (algebra:map-sort $sort-map $s)
   (case (algebra:lookup $s $sort-map)
     (((Found $t) $t)
      (None (UnmappedSort $s)))))

(= (algebra:map-ctx $sort-map $ctx)
   (map-atom $ctx $vs
     (let ($v $s) $vs ($v (algebra:map-sort $sort-map $s)))))

(= (algebra:map-term $op-map $term)
   (case $term
     (((Var $v) (Var $v))
      ((App $op $args)
       (let $mapped-args (map-atom $args $a (algebra:map-term $op-map $a))
         (case (algebra:find-op-image $op-map $op)
           (((Found (OpImage $n $params $body))
             (algebra:subst-term (algebra:zip $params $mapped-args) $body))
            (None (UnmappedOp $op))))))
      ($other $other))))

(= (algebra:rename-map $name $sort-map $op-renamings $obligations)
   (MapSpec $name $sort-map
     (map-atom $op-renamings $r
       (case $r
         ((($src $dst $params)
           (OpImage $src $params (App $dst (map-atom $params $p (Var $p)))))
          (($src $dst $params $order)
           (OpImage $src $params (App $dst (map-atom $order $p (Var $p))))))))
     $obligations))

(= (algebra:check-sort-map $src-sorts $dst-sorts $sort-map)
   (if (not (algebra:distinct? (map-atom $sort-map $p (car-atom $p))))
     (MapError DuplicateSortImage)
     (foldl-atom $src-sorts Ok $st $s
       (if (== $st Ok)
         (case (algebra:lookup $s $sort-map)
           ((None (MapError (MissingSortImage $s)))
            ((Found $t)
             (if (algebra:mem? $t $dst-sorts) Ok (MapError (UnknownTargetSort $s $t))))))
         $st))))

(= (algebra:check-op-map $src-ops $dst-T $sort-map $op-map)
   (if (not (algebra:distinct? (map-atom $op-map $img (index-atom $img 1))))
     (MapError DuplicateOpImage)
     (foldl-atom $src-ops Ok $st $op
       (if (== $st Ok)
         (let (Op $name $arg-sorts $res-sort) $op
           (case (algebra:find-op-image $op-map $name)
             ((None (MapError (MissingOpImage $name)))
              ((Found (OpImage $n $params $body))
               (if (not (== (size-atom $params) (size-atom $arg-sorts)))
                 (MapError (OpImageArityMismatch $name (size-atom $arg-sorts) (size-atom $params)))
                 (if (not (algebra:distinct? $params))
                   (MapError (DuplicateOpParam $name))
                   (let* (($mapped-args (map-atom $arg-sorts $s (algebra:map-sort $sort-map $s)))
                          ($want-res (algebra:map-sort $sort-map $res-sort))
                          ($pctx (algebra:zip $params $mapped-args)))
                     (case (algebra:term-sort $dst-T $pctx $body)
                       (((Sort $got)
                         (if (== $got $want-res) Ok
                           (MapError (OpImageSortMismatch $name $want-res $got))))
                        ($err (MapError (OpImageTermError $name $err))))))))))))
         $st))))

(= (algebra:check-obligations $src-eqs $dst-T $sort-map $op-map $obls)
   (foldl-atom $src-eqs (OblAcc () 0) $st $eq
     (case $st
       (((OblAcc $checked $nodes)
         (let (Eq $eq-name $vars $lhs $rhs) $eq
           (case (algebra:find-obligation $obls $eq-name)
             ((None (MapError (MissingObligation $eq-name)))
              ((Found $proof)
               (let* (($dctx (algebra:map-ctx $sort-map $vars))
                      ($dlhs (algebra:map-term $op-map $lhs))
                      ($drhs (algebra:map-term $op-map $rhs)))
                 (case (algebra:check-proof $dst-T $dctx $dlhs $drhs $proof)
                   (((CheckedProof $t $c $l $r $p $k)
                     (OblAcc (union-atom $checked (algebra:one (Obligation $eq-name $p)))
                             (+ $nodes $k)))
                    ($err (MapError (ObligationFailed $eq-name $err)))))))))))
        ($err $err)))))

(= (algebra:check-map $src-T $dst-T $spec)
 (if (or (algebra:pending-theory $src-T) (algebra:pending-theory $dst-T)) (quote (algebra:check-map $src-T $dst-T $spec))
   (case $spec
     (((MapSpec $name $sort-map $op-map $obls)
       (let* (((Theory $sn $ss $so $se) $src-T)
              ((Theory $dn $ds $do $de) $dst-T))
         (case (algebra:check-sort-map $ss $ds $sort-map)
           ((Ok
             (case (algebra:check-op-map $so $dst-T $sort-map $op-map)
               ((Ok
                 (case (algebra:check-obligations $se $dst-T $sort-map $op-map $obls)
                   (((OblAcc $checked $obl-nodes)
                     (CheckedMap $name $src-T $dst-T $sort-map $op-map $checked
                       (MapStats (size-atom $so) (size-atom $se) $obl-nodes)))
                    ($err $err))))
                ($err $err))))
            ($err $err)))))
      ($bad (MapError (MalformedMapSpec $bad)))))))

(= (algebra:map-stats (CheckedMap $n $s $d $sm $om $obls $stats)) $stats)

; Structural substitution into a Birkhoff proof object.
(= (algebra:subst-proof $subst $proof)
   (case $proof
     (((Refl $t) (Refl (algebra:subst-term $subst $t)))
      ((Axiom $ax $asubst)
       (Axiom $ax (map-atom $asubst $pair
                    (let ($v $t) $pair ($v (algebra:subst-term $subst $t))))))
      ((Sym $p) (Sym (algebra:subst-proof $subst $p)))
      ((Trans $p1 $p2) (Trans (algebra:subst-proof $subst $p1)
                              (algebra:subst-proof $subst $p2)))
      ((Cong $op $ps) (Cong $op (map-atom $ps $p (algebra:subst-proof $subst $p))))
      ($other $other))))

; General template congruence: lifts argument proofs through any target term template
; (renaming, argument permutation, repeated variables, or derived compound terms).
(= (algebra:cong-template $template $param-proofs)
   (case $template
     (((Var $v)
       (case (algebra:lookup $v $param-proofs)
         (((Found $p) $p)
          (None (Refl (Var $v))))))
      ((App $op $args)
       (if (== $args ())
         (Refl (App $op ()))
         (Cong $op (map-atom $args $a (algebra:cong-template $a $param-proofs)))))
      ($other (Refl $other)))))

; Compile a source Birkhoff proof into a target Birkhoff proof along (op-map, obls).
(= (algebra:compile-proof $op-map $obls $proof)
   (case $proof
     (((Refl $t) (Refl (algebra:map-term $op-map $t)))
      ((Sym $p) (Sym (algebra:compile-proof $op-map $obls $p)))
      ((Trans $p1 $p2)
       (Trans (algebra:compile-proof $op-map $obls $p1)
              (algebra:compile-proof $op-map $obls $p2)))
      ((Cong $op $ps)
       (let $compiled-ps (map-atom $ps $p (algebra:compile-proof $op-map $obls $p))
         (case (algebra:find-op-image $op-map $op)
           (((Found (OpImage $n $params $body))
             (algebra:cong-template $body (algebra:zip $params $compiled-ps)))
            (None (ProofError (UnmappedOp $op)))))))
      ((Axiom $ax $subst)
       (case (algebra:find-obligation $obls $ax)
         (((Found $obl-proof)
           (let $mapped-subst
             (map-atom $subst $pair
               (let ($v $t) $pair ($v (algebra:map-term $op-map $t))))
             (algebra:subst-proof $mapped-subst $obl-proof)))
          (None (ProofError (MissingObligation $ax))))))
      ($bad (ProofError (MalformedProof $bad))))))

; Theorem transport re-checks the map (every sort,
; operation template, and axiom obligation), re-checks the source theorem,
; compiles the proof structurally, and independently checks the compiled proof
; in the target theory.
(= (algebra:transport $checked-map $theorem)
   (case $checked-map
     (((CheckedMap $mname $src-T $dst-T $sort-map $op-map $obls $stats)
       (case (algebra:check-map $src-T $dst-T (MapSpec $mname $sort-map $op-map $obls))
         (((CheckedMap $cmn $csT $cdT $csm $com $cobls $cstats)
           (let* (($tname (algebra:theorem-name $theorem))
                  ($tT (algebra:theorem-theory $theorem))
                  ($tctx (algebra:theorem-ctx $theorem))
                  ($tlhs (algebra:theorem-lhs $theorem))
                  ($trhs (algebra:theorem-rhs $theorem))
                  ($tproof (algebra:theorem-proof $theorem)))
             (if (not (== $tT $src-T))
               (TransportError (TheoryMismatch (algebra:theory-name $src-T) (algebra:theory-name $tT)))
               (case (algebra:check-proof $src-T $tctx $tlhs $trhs $tproof)
                 (((CheckedProof $st $sc $sl $sr $sp $src-nodes)
                   (let* (($dctx (algebra:map-ctx $sort-map $tctx))
                          ($dlhs (algebra:map-term $op-map $tlhs))
                          ($drhs (algebra:map-term $op-map $trhs))
                          ($dproof (algebra:compile-proof $op-map $obls $tproof)))
                     (case (algebra:check-proof $dst-T $dctx $dlhs $drhs $dproof)
                       (((CheckedProof $dt $dc $dl $dr $dp $dst-nodes)
                         (TransportedTheorem $tname $mname $dst-T $dc $dl $dr $dp
                           (TransportCost $src-nodes $dst-nodes)))
                        ($err (TransportError (TargetCheckFailed $err)))))))
                  ($err (TransportError (SourceCheckFailed $err))))))))
          ($err (TransportError (MapRecheckFailed $err))))))
      ($bad (TransportError (NotACheckedMap $bad))))))

; Compose two checked theory maps M1 : T1 -> T2 and M2 : T2 -> T3 and
; independently check both input maps and the composed map T1 -> T3.
(= (algebra:compose-maps $name $map1 $map2)
   (case ($map1 $map2)
     ((((CheckedMap $n1 $t1 $t2 $sm1 $om1 $ob1 $st1)
        (CheckedMap $n2 $t2b $t3 $sm2 $om2 $ob2 $st2))
       (if (not (== $t2 $t2b))
         (MapError (CompositionBoundaryMismatch (algebra:theory-name $t2) (algebra:theory-name $t2b)))
         (case (algebra:check-map $t1 $t2 (MapSpec $n1 $sm1 $om1 $ob1))
           (((CheckedMap $cn1 $ct1 $ct2 $csm1 $com1 $cob1 $cst1)
             (case (algebra:check-map $t2 $t3 (MapSpec $n2 $sm2 $om2 $ob2))
               (((CheckedMap $cn2 $ct2b $ct3 $csm2 $com2 $cob2 $cst2)
                 (let* (($sm12 (map-atom $sm1 $pair
                                 (let ($s $mid) $pair ($s (algebra:map-sort $sm2 $mid)))))
                        ($om12 (map-atom $om1 $img
                                 (let (OpImage $op $params $body) $img
                                   (OpImage $op $params (algebra:map-term $om2 $body)))))
                        ($ob12 (map-atom $ob1 $obl
                                 (let (Obligation $eq-name $p1) $obl
                                   (Obligation $eq-name (algebra:compile-proof $om2 $ob2 $p1))))))
                   (algebra:check-map $t1 $t3 (MapSpec $name $sm12 $om12 $ob12))))
                ($err (MapError (SecondMapInvalid $err))))))
            ($err (MapError (FirstMapInvalid $err)))))))
      ($bad (MapError (MalformedComposition $bad))))))

; ============================================================================
; 6. Executable concrete carriers, checked models, and counterexamples
; ============================================================================

; Evaluate a GSLT term on a concrete Carrier (Carrier $name $space $op-fns).
; Variables and evaluated arguments stay data.
(= (algebra:eval-args $carrier $env $args)
   (foldl-atom $args (EvalOk ()) $st $a
     (case $st
       (((EvalOk $vals)
         (let $v (algebra:eval $carrier $env $a)
           (if (and (algebra:expr? $v) (== (car-atom $v) EvalError))
             $v
             (EvalOk (union-atom $vals (algebra:one $v))))))
        ($err $err)))))

(= (algebra:mk2 $a $b) (cons-atom $a (cons-atom $b ())))
(= (algebra:mk3 $a $b $c) (cons-atom $a (cons-atom $b (cons-atom $c ()))))
(= (algebra:mk4 $a $b $c $d) (cons-atom $a (cons-atom $b (cons-atom $c (cons-atom $d ())))))

; A constant is a value. Positive arities call the named operation
; with data arguments. A single-valued call must have exactly one
; answer, even when two branches would compute the same value.
; Signature checking separately requires each declared operation.
(= (algebra:apply (Carrier $cname $sp $op-fns) $op $vals)
   (case (algebra:lookup $op $op-fns)
     ((None (quote (algebra:apply (Carrier $cname $sp $op-fns) $op $vals)))
      ((Found $fn)
       (if (== $vals ()) $fn
         (let* (($quoted (map-atom $vals $v (algebra:mk2 quote $v)))
                ($call (cons-atom $fn $quoted))
                ($outputs (answers:values (reify (in $sp (run $call))))))
           (if (== (size-atom $outputs) 1) (car-atom $outputs)
             (EvalError (NotSingleValued $op $vals $outputs)))))))))

(= (algebra:apply (Table $cname $domain $rows) $op $vals)
   (case (algebra:lookup (algebra:mk2 $op $vals) $rows)
     (((Found $v) $v)
      (None (EvalError (OutsideTable $op $vals))))))

(= (algebra:eval $carrier $env $term)
   (case $term
     (((Var $v)
       (case (algebra:lookup $v $env)
         (((Found $val) $val)
          (None (EvalError (UnboundVar $v))))))
      ((App $op $args)
       (case (algebra:eval-args $carrier $env $args)
         (((EvalOk $vals) (algebra:apply $carrier $op $vals))
          ($err $err))))
      ($bad (EvalError (MalformedTerm $bad))))))

(= (algebra:eval-through $checked-map $carrier $env $src-term)
   (case $checked-map
     (((CheckedMap $mname $src-T $dst-T $sm $om $obls $stats)
       (case (algebra:check-map $src-T $dst-T (MapSpec $mname $sm $om $obls))
         (((CheckedMap $cmn $csT $cdT $csm $com $cobls $cstats)
           (algebra:eval $carrier $env (algebra:map-term $om $src-term)))
          ($err (EvalError (MapRecheckFailed $err))))))
      ($bad (EvalError (NotACheckedMap $bad))))))

(= (algebra:check-carrier-ops $ops $op-fns)
   (foldl-atom $ops Ok $st $op
     (if (== $st Ok)
       (let (Op $n $as $r) $op
         (case (algebra:lookup $n $op-fns)
           (((Found $fn) Ok)
            (None (ModelError (MissingCarrierOp $n))))))
       $st)))

; Carrier checks use a single sort. Reject ambiguous lookups and
; ill-formed law contexts even if there are no assignments to visit.
(= (algebra:check-signature (Theory $name $sorts $ops $eqs) $op-fns)
   (let* (($T (Theory $name $sorts $ops $eqs))
          ($unique (and (algebra:distinct? (map-atom $ops $o (index-atom $o 1)))
                        (and (algebra:distinct? (map-atom $eqs $e (index-atom $e 1)))
                             (algebra:distinct? (map-atom $op-fns $o (car-atom $o))))))
          ($one (and (== (size-atom $sorts) 1)
                  (foldl-atom $ops True $valid $op
                    (let (Op $n $inputs $res) $op
                      (and $valid (foldl-atom (cons-atom $res $inputs) True $ok $sort
                                      (and $ok (algebra:mem? $sort $sorts)))))))))
     (if (not (and $unique $one)) (ModelError InvalidSignature)
       (foldl-atom $eqs (algebra:check-carrier-ops $ops $op-fns) $st $e
         (if (== $st Ok)
           (let* (((Eq $n $ctx $l $r) $e)
                  ($sort (Sort (car-atom $sorts))))
             (if (and (== (algebra:check-ctx $T $ctx) Ok)
                      (and (== (algebra:term-sort $T $ctx $l) $sort)
                           (== (algebra:term-sort $T $ctx $r) $sort)))
               Ok (ModelError (InvalidLaw $n))))
           $st)))))

; Generate all assignments of $vars over $domain (Cartesian product).
(= (algebra:assignments $vars $domain)
   (if (== $vars ()) (algebra:one ())
     (let* ((($v $s) (car-atom $vars))
            ($rest (algebra:assignments (cdr-atom $vars) $domain)))
       (foldl-atom $domain () $acc $val
         (union-atom $acc
           (map-atom $rest $env (cons-atom ($v $val) $env)))))))

(= (algebra:eval-error? $v)
   (and (algebra:expr? $v) (== (car-atom $v) EvalError)))

; Generate all k-tuples over $domain (for finite carrier closure checks).
(= (algebra:tuples $k $domain)
   (if (== $k 0) (algebra:one ())
     (let $rest (algebra:tuples (- $k 1) $domain)
       (foldl-atom $domain () $acc $val
         (union-atom $acc (map-atom $rest $t (cons-atom $val $t)))))))

; Verify every declared operation of $T is closed on $domain (lands inside $domain
; without EvalError). For theories with constants, this also rejects an empty domain.
(= (algebra:check-finite-closure $tname $carrier $ops $domain)
   (let (Carrier $cname $sp $op-fns) $carrier
     (foldl-atom $ops (ClosureOk ()) $st $op
       (case $st
         (((ClosureOk $rows)
           (let (Op $name $sorts $sort) $op
             (foldl-atom (algebra:tuples (size-atom $sorts) $domain) $st $acc $args
               (case $acc
                 (((ClosureOk $seen)
                   (let $v (algebra:apply $carrier $name $args)
                     (if (algebra:eval-error? $v)
                       (ModelClosureError $tname $cname $name $args $v)
                       (if (algebra:mem? $v $domain)
                         (ClosureOk (cons-atom (algebra:mk2 (algebra:mk2 $name $args) $v) $seen))
                         (ModelNotClosed $tname $cname $name $args $v)))))
                  ($fail $fail))))))
          ($fail $fail))))))

; Exhaustive finite model check for every equation of $T over $domain.
(= (algebra:check-finite-eq $carrier $domain (Eq $eq-name $vars $lhs $rhs))
   (let $envs (algebra:assignments $vars $domain)
     (foldl-atom $envs (EqOk 0) $st $env
       (case $st
         (((EqOk $k)
           (let* (($lv (algebra:eval $carrier $env $lhs))
                  ($rv (algebra:eval $carrier $env $rhs)))
             (if (or (algebra:eval-error? $lv) (algebra:eval-error? $rv))
               (EqEvalError $eq-name $env $lv $rv)
               (if (== $lv $rv)
                 (EqOk (+ $k 1))
                 (EqFail $eq-name $env $lv $rv)))))
          ($fail $fail))))))

; Number one frozen table. Closure enumerates arguments in lexicographic
; order (first coordinate most significant), then prepends each row.
; No live operation is called when inspecting a law.
(= (algebra:columns $ops $numbers $rows)
   (let $ordered (reverse $rows)
     (map-atom $ops (Op $name $inputs $sort)
       (let* (($part (filter-atom $ordered (($op $args) $out) (== $op $name)))
              ($digits (map-atom $part ($k $out)
                         (let (Found $d) (algebra:lookup $out $numbers) $d))))
         (algebra:mk2 $name $digits)))))

; A column is the value of one subterm at every assignment. Turn a
; column of k-tuples into addresses by appending one digit at a time.
(= (algebra:column $n $tables $env $xs (Var $x))
   (let (Found $col) (algebra:lookup $x $env) $col))
(= (algebra:column $n $tables $env $xs (App $op $args))
   (let* (((Found $table) (algebra:lookup $op $tables))
          ($addresses
           (foldl-atom $args () $old $arg
             (let $next (algebra:column $n $tables $env $xs $arg)
               (if (== $old ()) $next
                 (map-atom $xs $i (+ (* $n (index-atom $old $i)) (index-atom $next $i))))))))
     (if (== $args ()) (map-atom $xs $i (car-atom $table))
       (map-atom $addresses $at (index-atom $table $at)))))

(= (algebra:places $n $ctx)
   (foldl-atom (reverse $ctx) (Places 1 ()) $st ($x $s)
     (let (Places $k $rest) $st
       (Places (* $k $n) (cons-atom (algebra:mk2 $x $k) $rest)))))

(= (algebra:first-mismatch $xs $l $r)
   (foldl-atom $xs -1 $at $i
     (if (== $at -1) (if (== (index-atom $l $i) (index-atom $r $i)) -1 $i) $at)))

; Ignore only coordinates that neither side reads. Restrict in
; declaration order, not occurrence order. The first failing assignment
; extends the first failing restriction by the first domain element.
(= (algebra:reads (Var $x)) (algebra:one $x))
(= (algebra:reads (App $op $args))
   (foldl-atom $args () $names $a (union-atom $names (algebra:reads $a))))

(= (algebra:restore $domain $ctx $places $i)
   (map-atom $ctx ($x $s)
     (let $j (case (algebra:lookup $x $places)
               ((None 0)
                ((Found $stride) (% (// $i $stride) (size-atom $domain)))))
       (algebra:mk2 $x (index-atom $domain $j)))))

(= (algebra:check-columns $tables $domain $codes (Eq $name $ctx $lhs $rhs))
   (let* (($n (size-atom $domain))
          ($used (union-atom (algebra:reads $lhs) (algebra:reads $rhs)))
          ($active (filter-atom $ctx ($x $s) (algebra:mem? $x $used)))
          ((Places $k $places) (algebra:places $n $active))
          ($covered (foldl-atom $ctx 1 $count $entry (* $count $n)))
          ($xs (range-atom 0 $k))
          ($env (map-atom $places ($x $stride)
                  (algebra:mk2 $x (map-atom $xs $i (index-atom $codes (% (// $i $stride) $n))))))
          ($l (algebra:column $n $tables $env $xs $lhs))
          ($r (algebra:column $n $tables $env $xs $rhs)))
     (if (== $l $r) (EqOk $covered)
       (let* (($i (algebra:first-mismatch $xs $l $r))
              ($binding (algebra:restore $domain $ctx $places $i)))
         (EqFail $name $binding (index-atom $domain (index-atom $l $i))
                                (index-atom $domain (index-atom $r $i)))))))

(= (algebra:finite-input $T $domain $name $operations)
 (if (algebra:pending-theory $T) (quote (algebra:finite-input $T $domain $name $operations))
   (case (scope:generalize (quote ($T $domain $name $operations)))
     (((Contextual 0 $closed)
       (if (== (get-metatype $domain) Expression)
         (algebra:check-signature $T $operations) (ModelError InvalidDomain)))
      ($other (ModelError ExpectedClosedData))))))

(= (algebra:check-finite-model $T $carrier $domain)
 (if (algebra:pending-theory $T) (quote (algebra:check-finite-model $T $carrier $domain))
   (let* (((Theory $tname $sorts $ops $eqs) $T)
          ((Carrier $cname $sp $op-fns) $carrier))
     (case (algebra:finite-input $T $domain $cname $op-fns)
       ((Ok
         (case (algebra:check-finite-closure $tname $carrier $ops $domain)
           (((ClosureOk $rows)
             (let* (($table (Table $cname $domain $rows))
                    ; Keep every assignment position. For equality and application
                    ; use one digit per value: the last occurrence, just as
                    ; the public Table looks up the most recently prepended row.
                    ($numbers (reverse (algebra:zip $domain (range-atom 0 (size-atom $domain)))))
                    ($codes (map-atom $domain $x (let (Found $d) (algebra:lookup $x $numbers) $d)))
                    ($tables (algebra:columns $ops $numbers $rows))
                    ($res
               (foldl-atom $eqs (ModelAcc 0 (size-atom $rows)) $st $eq
                 (case $st
                   (((ModelAcc $ec $ev)
                     (case (algebra:check-columns $tables $domain $codes $eq)
                       (((EqOk $k) (ModelAcc (+ $ec 1) (+ $ev $k)))
                        ((EqEvalError $en $env $lv $rv) (ModelEvalError $tname $cname $en $env $lv $rv))
                        ((EqFail $en $env $lv $rv) (ModelRefuted $tname $cname $en $env $lv $rv)))))
                    ($fail $fail))))))
               (case $res
                 (((ModelAcc $ec $ev) (CheckedFiniteModel $T $table (ModelStats $ec $ev)))
                  ($fail $fail)))))
            ($cerr $cerr))))
        ($err $err))))))

; Counterexample search on concrete samples (for both finite and infinite carriers).
(= (algebra:refute-model $T $carrier $samples)
 (if (algebra:pending-theory $T) (quote (algebra:refute-model $T $carrier $samples))
   (let* (((Theory $tname $sorts $ops $eqs) $T)
          ((Carrier $cname $sp $op-fns) $carrier))
     (case (algebra:check-signature $T $op-fns)
       ((Ok
         (foldl-atom $eqs NoCounterexample $st $eq
           (if (== $st NoCounterexample)
             (case (algebra:check-finite-eq $carrier $samples $eq)
               (((EqOk $k) NoCounterexample)
                ((EqEvalError $en $env $lv $rv) (ModelEvalError $tname $cname $en $env $lv $rv))
                ((EqFail $en $env $lv $rv) (Refuted $tname $cname $en $env $lv $rv))))
             $st)))
        ($err $err))))))

; One operation list supplies both readings. In this interpretation a
; constant is a constructor; an operation of positive arity is a Ref.
; The type parameters come first, in telescope order. String variables
; in equations are distinct from symbols in the type parameter list.
(= (algebra:lower-term-to-type $param-names $ops $term)
   (case $term
     (((Var $v) (LawVariable $v))
      ((App $op $args)
       (case (algebra:lookup $op $ops)
         (((Found $fn)
           (if (== $args ())
             (if (== $param-names ()) $fn (cons-atom $fn $param-names))
             (let $terms (map-atom $args $a (algebra:lower-term-to-type $param-names $ops $a))
               (cons-atom Ref (cons-atom $fn (union-atom $param-names $terms))))))
          (None (MissingOperation $op)))))
      ($bad (BadLowerTerm $bad)))))

(= (algebra:cut-depth $d)
   (if (== $d 0) (Contextual 0 zero)
     (let* (((Contextual $n $body) (algebra:cut-depth (- $d 1)))
            ($n1 (+ $n 1))
            ($lam (algebra:mk2 lam $body)))
       (cons-atom Contextual (algebra:mk2 $n1 $lam)))))

(= (algebra:index-of $sym $xs $idx)
   (if (== $xs ()) None
     (if (== (car-atom $xs) $sym) (Found $idx)
       (algebra:index-of $sym (cdr-atom $xs) (+ $idx 1)))))

; Build a Relay ABT-certified (Contextual $depth ...) term via scope:make
; with $binders listed innermost-first.
(= (algebra:scope-expr $depth $binders $expr)
   (if (or (== (get-metatype $expr) Symbol) (and (algebra:expr? $expr) (== (car-atom $expr) LawVariable)))
     (case (algebra:index-of $expr $binders 0)
       (((Found $i) (scope:make (algebra:cut-depth $depth) (algebra:mk2 Bound $i)))
        (None (scope:make (algebra:cut-depth $depth) (algebra:mk2 Leaf $expr)))))
     (if (algebra:expr? $expr)
       (let $children (map-atom $expr $u (algebra:scope-expr $depth $binders $u))
         (scope:make (algebra:cut-depth $depth) (algebra:mk2 Children $children)))
       (scope:make (algebra:cut-depth $depth) (algebra:mk2 Leaf $expr)))))

(= (algebra:wrap-scoped-pi $depth $binders $rem $body-expr)
   (if (== $rem ())
     (algebra:scope-expr $depth $binders $body-expr)
     (let* ((($x $dom) (car-atom $rem))
            ($rest (cdr-atom $rem))
            ($pi-head (scope:make (algebra:cut-depth $depth) (algebra:mk2 Leaf Pi)))
            ($sdom (algebra:scope-expr $depth $binders $dom))
            ($sbody (algebra:wrap-scoped-pi (+ $depth 1) (cons-atom $x $binders) $rest $body-expr)))
       (scope:make (algebra:cut-depth $depth) (algebra:mk2 Children (algebra:mk3 $pi-head $sdom $sbody))))))

; Check the law as a closed telescope, not an expression evaluated
; in a space containing equations with the same spelling.
(= (algebra:eq-goal-type $type-params $carrier-type $ops (Eq $eq-name $vars $lhs $rhs))
   (let* (($var-binders (map-atom $vars $vs
                          (let ($v $s) $vs (algebra:mk2 (LawVariable $v) $carrier-type))))
          ($params (map-atom $type-params $p (car-atom $p)))
          ($all-binders (union-atom $type-params $var-binders))
          ($l (algebra:lower-term-to-type $params $ops $lhs))
          ($r (algebra:lower-term-to-type $params $ops $rhs))
          ($id-ty (algebra:mk4 Id $carrier-type $l $r)))
     (case (algebra:wrap-scoped-pi 0 () $all-binders $id-ty)
       (((Contextual 0 $closed-ty) (ScopedGoal $closed-ty))
        ($bad (ScopedGoalError $bad))))))

; A typed verdict concerns the displayed declaration names and the
; witnesses in this space at check time. It does not certify an arbitrary
; executable equation of the same name or any later revision.
(= (algebra:check-laws $T $carrier $type-params $carrier-type $witnesses)
 (if (algebra:pending-theory $T) (quote (algebra:check-laws $T $carrier $type-params $carrier-type $witnesses))
   (let* (((Theory $tname $sorts $ops $eqs) $T)
          ((Carrier $cname $sp $op-fns) $carrier)
          ($params (map-atom $type-params $p (car-atom $p)))
          ($binding-ok (foldl-atom $params (algebra:distinct? $params) $good $s
                        (and $good (and (== (get-metatype $s) Symbol)
                          (not (algebra:mem? $s (quote (Pi Id Ref LawVariable))))))))
          ($names-ok (foldl-atom $op-fns $binding-ok $good $pair
                      (let ($name $fn) $pair (and $good (and (== (get-metatype $fn) Symbol)
                        (not (algebra:mem? $fn $params))))))))
     (if (not $names-ok) (ModelError AmbiguousBinder)
       (case (algebra:check-signature $T $op-fns)
         ((Ok
           (foldl-atom $eqs (CheckedLaws $tname $cname $carrier-type $type-params $op-fns () 0) $st $eq
             (case $st
               (((CheckedLaws $theory $name $ty $ts $fs $proofs $k)
                 (let (Eq $eq-name $vars $lhs $rhs) $eq
                   (case (algebra:lookup $eq-name $witnesses)
                     ((None (ModelProofMissing $tname $cname $eq-name))
                      ((Found $proof)
                       (case (algebra:eq-goal-type $type-params $carrier-type $op-fns $eq)
                         (((ScopedGoal $goal)
                           (case (in $sp (type:check $proof $goal))
                             (((Checked $actual)
                               (CheckedLaws $theory $name $ty $ts $fs
                                 (cons-atom (Law $eq-name $goal $proof) $proofs) (+ $k 1)))
                              ((Rejected $why $term) (ModelProofRejected $tname $cname $eq-name $proof $why))
                              ($why (ModelProofOpen $tname $cname $eq-name $proof $why)))))
                          ($err (ModelGoalError $tname $cname $eq-name $err)))))))))
                ($fail $fail)))))
          ($err $err)))))))

; Re-check a theorem's proof against its theory, then execute both sides on
; concrete samples of the carrier.
(= (algebra:verify-theorem-on-carrier $theorem $carrier $samples)
   (let* (($tname (algebra:theorem-name $theorem))
          ($tT (algebra:theorem-theory $theorem))
          ($ctx (algebra:theorem-ctx $theorem))
          ($lhs (algebra:theorem-lhs $theorem))
          ($rhs (algebra:theorem-rhs $theorem))
          ($proof (algebra:theorem-proof $theorem))
          ((Carrier $cname $sp $op-fns) $carrier))
     (case (algebra:check-proof $tT $ctx $lhs $rhs $proof)
       (((CheckedProof $ct $cc $cl $cr $cp $nodes)
         (let $envs (algebra:assignments $ctx $samples)
           (if (== $envs ()) (NoAssignments $tname $cname)
            (foldl-atom $envs (CarrierTested $tname $cname 0) $st $env
             (case $st
               (((CarrierTested $tn $cn $k)
                 (let* (($lv (algebra:eval $carrier $env $lhs))
                        ($rv (algebra:eval $carrier $env $rhs)))
                   (if (or (algebra:eval-error? $lv) (algebra:eval-error? $rv))
                     (CarrierEvalError $tn $cn $env $lv $rv)
                     (if (== $lv $rv)
                       (CarrierTested $tn $cn (+ $k 1))
                       (CarrierCounterexample $tn $cn $env $lv $rv)))))
                ($fail $fail)))))))
        ($err (CarrierTheoremInvalid $tname $err))))))
