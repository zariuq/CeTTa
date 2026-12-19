; Type synthesis and checking. Calling a body on a fresh variable keeps
; its scope in the proof. Calling it on a value computes a substitution.
(= (sort-of $a) (AsSort (Infer $a)))

(= (derive (Local $i)) (Variable (LocalType $i)))
(= (derive (lean:sort $u)) (Universe (lean:sort (lean:succ $u))))
(= (derive (lean:const $name $levels))
   (Constant (AtLevels (TypeScheme $name) $levels)))
(= (derive (Natural)) (Require HasNaturals (LiteralType NatType)))
(= (derive (TextValue))
   (Require HasNaturals (Require HasStrings (LiteralType StringType))))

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

; The type of a field is the next domain of the constructor's type at the
; parameters and the earlier fields. For a family that may live in Prop,
; the selected field must be a proposition, and so must each earlier field
; that the rest of that type mentions. Checking the projection of the last
; one checks the others.
(= (derive (Field $path))
   (let* (($p (Expose (Infer (Receiver $path))))
          ($t (TypeOf $p))
          ($s (sort-of $t))
          ($a (DomainAfter (ConstructorType $path $t)
                           (Append (Parameters $t) (EarlierFields $path)))))
     (IfData $s
       (Project $p $s $a)
       (ProjectProof $p $s (AsProp (sort-of $a))
         (LastMentioned $path) (under (|-> ($v) (Infer $v)))))))

(= (derive (HasType $term $expected))
   (let $actual (Infer $term)
     (ChooseType (SameExpr (TypeOf $actual) $expected) $actual
       (Convert $actual (Compare (TypeOf $actual) $expected)))))

; Constrained inference exposes only the head requested by the caller.
(= (expect-head $shape $p)
   (ChooseType ($shape (TypeOf $p)) $p
     (let $q (Expose $p) (Require ($shape (TypeOf $q)) $q))))
(= (derive (FunctionType $p)) (expect-head IsPi $p))
(= (derive (SortType $p)) (expect-head IsSort $p))
(= (derive (Proposition $p))
   (let $u (TypeOf $p)
     (Require (EqualLevels $u PropType)
       (ChooseType (SameExpr $u PropType) $p (Convert $p (Compare $u PropType))))))

; A forward reduction carries formation to the new type. Expansion
; can introduce an annotation, so it also needs a formation witness.
(= (derive (Transport $p $eq))
   (let $target (Right $eq)
     (proof:cases ChooseType
       (((SameExpr (TypeOf $p) $target) $p)
        ((PreservesFormation $eq) (Coerce $p $eq)))
       (CoerceAt $p $eq (sort-of $target)))))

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

; Each summand is active when every parameter in its guard is positive.
; The empty maximum denotes zero. In imax, a left summand needs a
; witness that at least one right summand is active.
(= (level:form (lean:zero)) (EmptyMax))
(= (level:form (lean:param $i)) (OneTerm (Parameter $i)))
(= (level:form (lean:succ $u))
   (JoinMax (OneTerm (ConstantOne))
     (proof:collect (Normal $u) Lower (|-> ($a) (OneTerm (Raise $a))))))
(= (level:form (lean:max $u $v)) (JoinMax (Normal $u) (Normal $v)))
(= (level:form (lean:imax $u $v))
   (let $right (Normal $v)
     (JoinMax $right
       (proof:collect $right Upper (|-> ($b)
         (proof:collect (Normal $u) Lower (|-> ($a)
           (OneTerm (Restrict $a (Guard $b))))))))))

; A constant needs only a lower bound. A parameter can grow without
; bound, so its witness must grow with the very same parameter.
(= (level:covered $a $b)
   (Both (Subset (Guard $b) (Guard $a))
     (IfConstant $a (AtMost (Offset $a) (Minimum $b))
       (Both (SameBase $a $b) (AtMost (Offset $a) (Offset $b))))))
(= (level:order (Below $u $v))
   (proof:every (Normal $u) Lower (|-> ($a)
     (proof:some (Normal $v) Upper (|-> ($b) (level:covered $a $b))))))

; The product lives at imax u v. If v is always positive, max suffices.
; Sort 0 as codomain and Sort 1 as domain both leave v unchanged.
(= (level:product (Family $u $v))
   (let $one (lean:succ (lean:zero))
     (proof:cases ChooseLevel
       (((SameLevel $v (lean:zero)) $v)
        ((SameLevel $u $one) $v)
        ((NoHigher $u $v) $v)
        ((NoHigher $one $v)
          (ChooseLevel (NoHigher $v $u) $u (lean:max $u $v))))
       (lean:imax $u $v))))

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
          ($ctor (proof:fold lean:app (Constructor $type) (Parameters $type))))
     (RecordEta $p (proof:fold lean:app $ctor (Projections $type $x)))))

; Computation. A value is fetched at the actual universe arguments.
; A recursor applies its branch to the parameters, motives, minor
; premises and constructor fields. Indices are absent from this list.
(= (evaluateHead (DefinedLocal $x)) (LocalStep (LocalValue $x)))
; Open the visible lambda prefix together. Any remaining arguments
; apply to its result, which may itself need another head step.
(= (evaluateHead (AppliedLambda $x))
   (BetaStep (OpenAll (Operator $x) (Arguments $x))))
(= (evaluateHead (Definition $x))
   (let $f (Operator $x)
     (DeltaStep (OpenAll (AtLevels (BodyScheme (NameOf $f)) (LevelsOf $f))
                         (Arguments $x)))))
(= (evaluateHead (Eliminate $x $major))
   (let* (($v (ConstructorForm (Right $major)))
          ($rec (Operator $x))
          ($method (MethodScheme (NameOf $rec) (NameOf (Operator $v))))
          ($branch (AtLevels $method (LevelsOf $rec)))
          ($args (Append (BeforeIndices $x) (Fields $v))))
     (IotaStep (OpenAll $branch $args) $major)))
(= (evaluateHead (Singleton $x))
   (proof-equality (Argument $x) (proof:fold lean:app (OnlyCase $x) (Parameters $x))))
(= (evaluateHead (Quotient $x $major))
   (let $v (AsQuotMk (Right $major))
     (QuotStep (lean:app (FourthArgument $x) (Argument $v)) $major)))
(= (evaluateHead (Selection $x $object))
   (let $v (ConstructorForm (Right $object))
     (FieldStep (FieldAt $x (Fields $v)) $object)))
(= (evaluateHead (UnderProjection $x $object))
   (FieldEq $x (ReplaceReceiver $x (Right $object)) $object))
(= (evaluateHead (Unpack $x)) (LiteralStep (ExpandLiteral $x)))
; A numeric operand can demand the whole numeral. A recursor seeing
; the successor constructor needs only the head.
(= (evaluateHead (Unary $x))
   (let $p (Operand (Argument $x))
     (ComputeOne (Primitive (Operator $x) (One (Right $p))) $p)))
; At zero, demand the left operand only for a right unit, as in gcd a 0.
; In particular, a ^ 0 can compute without looking at a. An addition can
; also expose a constructor when its left operand stays unknown.
(= (evaluateHead (Binary $x))
   (let* (($q (Operand (Argument $x)))
          ($p (Operand (Argument (Function $x))))
          ($op (Operator $x))
          ($need (Either (PositiveNumeral (Right $q))
                         (Both (ZeroNumeral (Right $q)) (RightUnitZero $op)))))
     (First (Given $need (ComputeTwo (Primitive $op (Two (Right $p) (Right $q))) $p $q))
            (Given (Addition $x) (ByOffset $x $q)))))
(= (evaluateHead (AddOffset $x $p))
   (let $v (ConstructorForm (Right $p))
     (OffsetStep
       (NatCase $v (Argument (Function $x))
         (under (|-> ($n) (lean:app NatSucc (lean:app (Function $x) $n))))) $p)))

; Weak head evaluation is the reflexive transitive closure of a head
; step. At a projection only its receiver is demanded. At a recursor
; only the major premise is demanded before selecting a branch. A proof
; that a theorem hides still equals one in constructor form.
(= (derive (WeakHead $x))
   (Iterate $x (under (|-> ($t) (HeadStep $t)))))

(= (evaluateHead (ProjectionHead $x))
   (let $p (DataHead (Receiver $x))
     (First (Select $x $p) (Given (Changed $p) (Retarget $x $p)))))

(= (evaluateHead (RecursorHead $x))
   (let $s (Argument $x)
     (First (ByCase $x (First (ConstructorWitness $s) (DataHead $s)))
       (First (Given (HasK $x) (ByCase $x (UniqueProof $x)))
         (First (Given (RecordElim $x) (ByCase $x (ExpandRecord $s)))
                (ByCase $x (ProofForm $x)))))))

(= (evaluateHead (ApplicationHead $x))
   (First (AtBeta $x)
     (First (Given (AtRecursor $x) (UseRecursor $x))
       (First (Given (AtQuotient $x)
                (First (UseQuotient $x (Whnf (Argument $x))) (UseQuotient $x (ProofForm $x))))
         (First (Given (MayUnfold $x) (First (Arithmetic $x) (Unfold $x)))
                (UnderApplication $x))))))

; Conversion is a search for a witness. A reduction can move either
; endpoint. The caller then continues with the remaining equality and
; composes the witnesses. Failure to find a witness proves no negation.
(= (either-way $f $x $y)
   (First ($f $x $y) (Reverse ($f $y $x))))
(= (conversion (Equality $x $y))
   (proof:foldr1 Earlier
     ((Solve (First (Identical $x $y)
               (First (CommonDefinition $x $y) (either-way Observe $x $y))))
      ; Two proofs agree exactly when their propositions do. That their
      ; arguments agree can be plain to see.
      (Solve (Given (ProofCandidate $x $y)
               (First (Given (Similar $x $y) (Attempt (Congruent $x $y)))
                      (ProofEquality $x $y))))
      (Stuck (IsProof $x))
      (Solve (First (SameReceiver $x $y) (either-way VisibleField $x $y)))
      (Solve (Given (Similar $x $y) (Congruent $x $y)))
      (Advance (ReduceOffset $x $y) (ReduceOffset $y $x))
      (Stuck (Incompatible $x $y))
      (Solve (either-way ExpandString $x $y))
      (Advance (Principal $x) (Principal $y))
      (Advance (Preferred $x $y) (Preferred $y $x))
      (Solve (First (Given (Dissimilar $x $y) (Congruent $x $y))
               (First (either-way ExpandEta $x $y)
                 (First (UnitEquality $x $y) (either-way ExpandNumber $x $y))))))))
