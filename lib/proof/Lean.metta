; Type synthesis and checking. Calling a body on a fresh variable keeps
; its scope in the proof. Calling it on a value computes a substitution.
(= (under $body) (Bind ($body Bound)))
(= (sort-of $a) (AsSort (Infer $a)))

(= (derive (Local)) Variable)
(= (derive (lean:sort $u)) Universe)
(= (derive (Reference)) Constant)
(= (derive (Literal)) LiteralType)

(= (derive (lean:app $f $x))
   (let* (($fn (AsPi (Infer $f)))
          ($family (TypeOf $fn))
          ($arg (Check $x (Domain $family))))
     (Apply (Instantiate $family $x) $fn $arg)))

(= (derive (lean:lam $a $body))
   (Abstract (sort-of $a)
     (under (|-> ($x) (Infer ($body $x))))))

(= (derive (lean:pi $a $body))
   (Product (sort-of $a)
     (under (|-> ($x) (sort-of ($body $x))))))

(= (derive (lean:let $v $a $body))
   (Define (sort-of $a) (Check $v $a)
     (under (|-> ($x) (Infer ($body $x))))))

(= (derive (Field $x))
   (let $receiver (Expose (Infer $x))
     (Project $receiver (sort-of (TypeOf $receiver)))))

(= (derive (HasType $term $expected))
   (let $actual (Infer $term)
     (Convert $actual (Compare (TypeOf $actual) $expected))))

(= (derive (Applications $f $x $g $y))
   (AppEq (Compare $f $g) (Compare $x $y)))

(= (compare-under $b $d)
   (under (|-> ($x) (Compare ($b $x) ($d $x)))))

(= (derive (Functions $a $b $c $d))
   (LamEq (Compare $a $c) (compare-under $b $d)))

(= (derive (Products $a $b $c $d))
   (PiEq (Compare $a $c) (compare-under $b $d)))

(= (derive (Beta $body $a)) (BetaStep ($body $a)))
(= (derive (Zeta $body $v)) (ZetaStep ($body $v)))

; Conversion. A proof carries its two endpoints. Exposing a type changes
; only the type of the original judgment and keeps its formation proof.
(= (derive (ExposeType $p)) (Convert $p (Whnf (TypeOf $p))))
(= (derive (SameSort $x $y))
   (Given (EqualLevels $x $y) (SortEq $x $y)))
(= (derive (SameConstant $x $y))
   (Given (SameName $x $y) (Given (EqualLevels $x $y) (ConstEq $x $y))))
(= (derive (SameField $x $y))
   (Given (SameProjection $x $y)
     (FieldEq $x $y (Compare (Receiver $x) (Receiver $y)))))

(= (proof-equality $x $y)
   (let* (($p (Infer $x)) ($q (Infer $y))
          ($a (TypeOf $p)) ($b (TypeOf $q)))
     (ProofIrrel (AsProp (sort-of $a)) $p $q (Compare $a $b))))

(= (derive (Proofs $x $y)) (proof-equality $x $y))
(= (derive (Extensional $f))
   (let $p (AsPi (Infer $f))
     (EtaStep $p (lean:lam (Domain (TypeOf $p))
                   (under (|-> ($x) (lean:app $f $x)))))))

(= (derive (Structure $x))
   (let* (($p (Expose (Infer $x))) ($type (TypeOf $p))
          ($ctor (ApplyAll (Constructor $type) (Parameters $type))))
     (RecordEta $p (ApplyAll $ctor (Projections $type $x)))))

; Computation. A value is fetched at the actual universe arguments.
; A recursor applies its branch to the parameters, motives, minor
; premises and constructor fields. Indices are absent from this list.
(= (evaluateHead (DefinedLocal $x)) (LocalStep (LocalValue $x)))
(= (evaluateHead (Definition $x))
   (DeltaStep (OpenAll (DefinitionAt (Operator $x)) (Arguments $x))))
(= (evaluateHead (Eliminate $x $major))
   (let* (($v (ConstructorForm (Right $major)))
          ($branch (MethodAt (Operator $x) (Operator $v)))
          ($args (Append (BeforeIndices $x) (Fields $v))))
     (IotaStep (OpenAll $branch $args) $major)))
(= (evaluateHead (Singleton $x))
   (proof-equality (Argument $x) (ApplyAll (OnlyCase $x) (Parameters $x))))
(= (evaluateHead (Quotient $x $major))
   (let $v (AsQuotMk (Right $major))
     (QuotStep (lean:app (FourthArgument $x) (Argument $v)) $major)))
(= (evaluateHead (Selection $x $object))
   (let $v (ConstructorForm (Right $object))
     (FieldStep (FieldAt $x (Fields $v)) $object)))
(= (evaluateHead (UnderProjection $x $object))
   (FieldEq $x (ReplaceReceiver $x (Right $object)) $object))
(= (evaluateHead (Unpack $x)) (LiteralStep (ExpandLiteral $x)))
(= (evaluateHead (Unary $x $p))
   (ComputeOne (Primitive (Operator $x) (One (Right $p))) $p))
(= (evaluateHead (Binary $x $p $q))
   (ComputeTwo (Primitive (Operator $x) (Two (Right $p) (Right $q))) $p $q))
(= (evaluateHead (AddOffset $x $p))
   (let $v (ConstructorForm (Right $p))
     (OffsetStep
       (NatCase $v (Argument (Function $x))
         (under (|-> ($n) (lean:app NatSucc (lean:app (Function $x) $n))))) $p)))

; Weak head evaluation is the reflexive transitive closure of a head
; step. At a projection only its receiver is demanded. At a recursor
; only the major premise is demanded before selecting a branch.
(= (derive (WeakHead $x))
   (Iterate $x (under (|-> ($t) (HeadStep $t)))))

(= (evaluateHead (ProjectionHead $x))
   (let $p (Whnf (Receiver $x))
     (First (Select $x $p) (Given (Changed $p) (Retarget $x $p)))))

(= (evaluateHead (RecursorHead $x))
   (let $s (Argument $x)
     (First (ByCase $x (First (ConstructorWitness $s) (Whnf $s)))
       (First (Given (HasK $x) (ByCase $x (UniqueProof $x)))
              (Given (RecordElim $x) (ByCase $x (ExpandRecord $s)))))))

(= (evaluateHead (ApplicationHead $x))
   (First (AtBeta $x)
     (First (Given (AtRecursor $x) (UseRecursor $x))
       (First (Given (AtQuotient $x) (UseQuotient $x (Whnf (Argument $x))))
         (First (Given (MayUnfold $x) (First (Arithmetic $x) (Unfold $x)))
                (UnderApplication $x))))))

; Conversion is a search for a witness. A reduction can move either
; endpoint. The caller then continues with the remaining equality and
; composes the witnesses. Failure to find a witness proves no negation.
(= (either-way $f $x $y)
   (First ($f $x $y) (Reverse ($f $y $x))))
(= (in-order $l)
   (let $next (cdr-atom $l)
     (if (== $next ()) (car-atom $l)
         (Earlier (car-atom $l) (in-order $next)))))

(= (conversion (Equality $x $y))
   (in-order
     ((Solve (First (Identical $x $y)
               (First (CommonDefinition $x $y) (either-way Observe $x $y))))
      (Advance (ReduceOffset $x $y) (ReduceOffset $y $x))
      (Solve (First (SameReceiver $x $y)
               (First (Given (Similar $x $y) (Congruent $x $y))
                      (Given (ProofCandidate $x $y) (ProofEquality $x $y)))))
      (Stuck (Incompatible $x $y))
      (Solve (either-way ExpandString $x $y))
      (Advance (Principal $x) (Principal $y))
      (Advance (Preferred $x $y) (Preferred $y $x))
      (Solve (First (Given (Dissimilar $x $y) (Congruent $x $y))
               (First (either-way ExpandEta $x $y)
                 (First (UnitEquality $x $y) (either-way ExpandNumber $x $y))))))))
