; The heap stores occurrences. Sharing an expression keeps its address.
; Two freshly built copies of the same expression cannot close Refl.
(= (retain $x) (Then (PushExpr $x) (KeepExpr $x)))

; A proof is performed command by command, and a pattern part by part.
(= (run (End)) Skip)
(= (run (Next $c $p)) (Then (proof:ask prove $c) (proof:ask run $p)))
(= (match (UEnd)) (Then Exhausted Discharged))
(= (match (UNext $u $q)) (Then (proof:ask unify $u) (proof:ask match $q)))

(= (prove (Term $c)) (MakeTerm $c (under (|-> ($x) (PushExpr $x)))))
(= (prove (TermSave $c)) (MakeTerm $c (under (|-> ($x) (retain $x)))))
(= (prove (Dummy $s)) (Fresh $s (under (|-> ($x) (retain $x)))))
(= (prove (Thm $t)) (instance $t (|-> ($x) (PushProof $x))))
(= (prove (ThmSave $t))
   (instance $t (|-> ($x) (Then (PushProof $x) (KeepProof $x)))))
(= (prove (Hyp))
   (InTheorem
     (ReadExpr (under (|-> ($x)
       (Then (Provable $x) (Then (Assume $x) (KeepProof $x))))))))
(= (prove (Ref $i)) (Recall $i))
(= (prove (ConvRef $i)) (obligation (|-> ($x $y) (Stored $i $x $y))))
(= (prove (Save)) Remember)
(= (prove (Sorry)) Refuse)

; The statement of a theorem matches the conclusion on the stack.
(= (instance $t $f)
   (InTheorem (Instantiate $t (proof:ask match (Statement $t)) (under $f))))

; An equality obligation and an established equality are different.
(= (obligation $f) (ReadGoal (proof:binary $f)))
(= (prove (Conv))
   (ReadProof (proof:scope From (|-> ($from)
     (ReadExpr (under (|-> ($to)
       (Then (PushProof $to) (PushGoal $to $from)))))))))
(= (prove (Refl)) (obligation (|-> ($x $y) (Identical $x $y))))
(= (prove (Symm)) (obligation (|-> ($x $y) (PushGoal $y $x))))
(= (prove (Cong))
   (obligation (|-> ($x $y) (Then (SameHead $x $y) (CompareFields $x $y)))))
(= (prove (Unfold))
   (ReadExpr (under (|-> ($body)
     (obligation (|-> ($x $y)
       (Then (MatchBody $x $body (proof:ask match (Body $x)))
             (PushGoal $body $y))))))))
(= (prove (ConvCut))
   (obligation (|-> ($x $y) (Then (PushEquality $x $y) (PushGoal $x $y)))))
(= (prove (ConvSave))
   (ReadEquality (proof:binary (|-> ($x $y) (KeepEquality $x $y)))))

; A saved subterm is a sharing device. Only the arguments of the
; substitution and earlier dummies contribute freshness obligations.
(= (target $f) (ReadTarget (under $f)))
(= (unify (URef $i)) (target (|-> ($x) (SameReference $i $x))))
(= (unify (UTerm $c)) (target (|-> ($x) (Then (HasHead $c $x) (Fields $x)))))
(= (unify (UTermSave $c))
   (target (|-> ($x) (Then (HasHead $c $x) (Then (Fields $x) (SavePart $x))))))
(= (unify (UDummy $s))
   (InDefinition (target (|-> ($x)
     (Then (BoundSort $s $x) (Then (Apart $x) (BindDummy $x)))))))
(= (unify (UProof)) (InApplication (ReadProof (under (|-> ($x) (Target $x))))))
(= (unify (UHyp))
   (InStatement (Then Exhausted (ReadHyp (under (|-> ($x) (Target $x)))))))
