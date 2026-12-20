; Explicit conclusions for each part of the mathematical presentation.
; These are checked as written, not inferred by the program under test.
!(import! &self relay_ambient_proofs)
!(import! &self relay_synthesis)
!(import! &self relay_count_law)

(= (cases Shared)
   (let* (($z EmptySet) ($zz (PairSet $z $z)) ($eq (Same $z $z))
          ($r (Reflexive $z)) ($m (In $z $zz)) ($p (set:point-proof $z)))
      (quote
        ((proves $r $eq)
         (proves (Transport (fn x (In x $zz)) $r $p) $m)
         (proves (First (Conjoin $r $p)) $eq)
         (proves (Second (Conjoin $r $p)) $m)
         (proves (Cases (Right Falsehood $p) (fn h (Absurd h $m)) (fn k k)) $m)
         (proves (Apply (Assume $m (fn h h)) $p) $m)
         (proves (Specialize (Generalize (fn x (Reflexive x))) $zz) (Same $zz $zz))
         (proves (Open (Witness $z (fn x (In x $zz)) $p)
                       (fn x (Assume (In x $zz) (fn h $r)))) $eq)
         (proves (EmptyElim $zz) (Implies (In $zz EmptySet) Falsehood))
         (proves (PairElim $p) (Either $eq $eq))
         (proves (UnionElim (UnionIntro (PairIntro $zz $zz $zz
                                      (Left (Reflexive $zz) (Same $zz $zz))) $p))
                 (Some (fn y (Both (In y (PairSet $zz $zz)) (In $z y)))))
         (proves (Ext $zz $zz (fn x (Assume (In x $zz) (fn h h)))
                              (fn y (Assume (In y $zz) (fn h h)))) (Same $zz $zz))))))

(= (cases Common)
   (quote
      ((proves Initial (In EmptySet Infinity))
       (proves (Next Initial)
          (In (Union (PairSet EmptySet (PairSet EmptySet EmptySet))) Infinity))
       (bounded (All (fn x (Implies (In x Infinity)
                   (Either Falsehood (Some (fn y (Both (In y x)
                    (Implies (Same x y) (Both (In x y) (In y x)))))))))))
       (proves (Unpack (Restrict (fn x (Same x x)) Initial (Reflexive EmptySet)))
               (Both (In EmptySet Infinity) (Same EmptySet EmptySet))))))

(= (cases Foundation) ((set:no-self-members)))
(= (cases Compact)
   (let* (($total (set:universal-claim))
          ((proves $exhibit (In $u $whole)) $total))
      (quote
        ($total (proves (Inspect $exhibit) (Same $u $u))
         (denotes $u)
         (denotes (Collect (fn x (Both (In x (Union (PairSet EmptySet (Collect (fn y (Same y y))))))
                            (Either (In EmptySet x) (Same x (Collect (fn u (In u u)))))))))
         (denotes (Collect (fn x (Same x (Collect (fn y (In y y)))))))
         (positive (TestAt (fn x (Both (In x x) (Either (Same x EmptySet)
                                       (Both (In x EmptySet) (In EmptySet x)))))))))))

; A one-vertex graph with no edges has a genuinely empty decoration.
; Here the two directions of the decoration law use different premises.
(= (empty-decoration)
   (let* (($z EmptySet) ($v (PairSet $z $z)) ($point (set:point-proof $z)))
      (quote
        (proves (Unique $v $z (fn x $z)
          (Generalize (fn x (Assume (In x $v) (fn vertex
           (Generalize (fn a
             (Conjoin
               (Assume (In a $z) (fn member
                 (Absurd (Apply (EmptyElim a) member)
                   (Some (fn y (Both (In y $v)
                     (Both (In (PairSet (PairSet x x) (PairSet x y)) $z) (Same a $z))))))))
               (Assume (Some (fn y (Both (In y $v)
                     (Both (In (PairSet (PairSet x x) (PairSet x y)) $z) (Same a $z)))))
                 (fn found (Open found (fn y
                   (Assume (Both (In y $v)
                     (Both (In (PairSet (PairSet x x) (PairSet x y)) $z) (Same a $z)))
                       (fn h (Absurd (Apply (EmptyElim (PairSet (PairSet x x) (PairSet x y)))
                                            (First (Second h))) (In a $z)))))))))))))))
          $point) (Same $z (Decorate $v $z $z))))))

(= (cases Aczel)
   (let* (($z EmptySet) ($loop (set:loop-claim $z))
          ((proves $follow (In $a $b)) $loop)
          ((Decorate $v $e $x) $a) ($p (set:point-proof $z)))
      ($loop (empty-decoration)
        (quote (proves (Preimage $v $e $x $a $p $follow)
          (Some (fn y (Both (In y $v)
            (Both (In (PairSet (PairSet $x $x) (PairSet $x y)) $e)
                  (Same $a (Decorate $v $e y)))))))))))

(= (cases HOTG)
   (let* (($bound (hotg:power-claim))
          ($p (PowerIntro EmptySet EmptySet (Generalize (fn y (Assume (In y EmptySet) (fn h h)))))))
      (quote
        ($bound
         (proves UniverseTransitive (All (fn n (Transitive (UnivOf n)))))
         (proves UniverseLeast (All (fn n (All (fn u (Implies (In n u) (Implies (Transitive u)
                 (Implies (Closed u) (All (fn x (Implies (In x (UnivOf n)) (In x u))))))))))))
         (proves Descend (All (fn u (Implies (Transitive u) (All (fn x (Implies (In x u)
                          (All (fn y (Implies (In y x) (In y u)))))))))))
         (proves ClosedUnion (All (fn u (Implies (Closed u)
                (All (fn x (Implies (In x u) (In (Union x) u))))))))
         (proves (ClosedImage (fn x (Power x)))
           (All (fn u (Implies (Closed u) (All (fn a (Implies (In a u)
              (Implies (All (fn x (Implies (In x a) (In (Power x) u))))
                       (In (Image a (fn x (Power x))) u)))))))))
         (proves (PowerElim $p) (All (fn y (Implies (In y EmptySet) (In y EmptySet)))))
         (proves (ImageElim (ImageIntro (fn x (Power x)) Initial))
           (Some (fn x (Both (In x Infinity) (Same (Power EmptySet) (Power x))))))))))

(= (cases Constructors)
   (quote (
        (realizes NoMethods
           (Row (Fibre (Field zero NoFields))
             (Row (Pi n Nat (Pi child (Fibre (Field n NoFields))
                  (Fibre (Field (succ n) NoFields)))) EndRows))
           (Build (AfterRow FirstRow) (Field zero (Field (Build FirstRow NoFields) NoFields)))
           (Field (succ zero) NoFields))
        (calculate NoMethods
           (LetIndex (succ (succ (succ zero)))
             (fn n (Fst (IndG Nat (Params) (fn k (Sigma i Nat Nat))
               (Cases (Case zero (Pair zero zero))
                      (Case succ (fn k (fn pair (Pair (Snd pair) (succ (Fst pair)))))))
               (Indices) n))))
           (succ zero))
        (calculate
          (MethodBody (fn x (Invoke FirstRow (Invoke (AfterRow FirstRow) x)))
             (MethodBody (fn n (succ n)) (MethodBody (fn i (succ (succ i))) NoMethods)))
          (Invoke FirstRow zero) (succ (succ (succ zero))))
        (unfoldAt NoMethods (Row (Fibre (Field zero NoFields))
           (Row (Pi n Nat (Pi child (Fibre (Field n NoFields))
                   (Fibre (Field (succ n) NoFields)))) EndRows)) (Row (Return zero)
           (Row (Accept (fn n (Accept (fn child (Accept (fn earlier (Return (succ earlier)))))))) EndRows))
           (Build (AfterRow FirstRow) (Field zero (Field (Build FirstRow NoFields) NoFields)))
           (Field (succ zero) NoFields)
           (succ (Again (Field zero NoFields) (Build FirstRow NoFields))))
    )))

; A single constructor takes A and x:A. Here A is first the type of
; pairs of naturals and then the instance just constructed. The output
; fibres are supplied independently of the table translation.
(= (cases Catalogue)
   (let* (($head (quote (Pi A (Sort 0) (Sort 0))))
          ($row (quote (Pi A (Sort 0) (Pi x A (AppliedFamily FirstRow (Field A NoFields))))))
          ($book (quote (Row (FamilyRows $head (Row $row EndRows)) EndRows)))
          ($A (quote (Sigma u Nat Nat)))
          ($B (quote (AppliedFamily FirstRow (Field $A NoFields))))
          ($u (quote (Issued FirstRow (Build FirstRow (Field $A (Field (Pair zero (succ zero)) NoFields)))))))
     (quote (
        (formedBy $book $u $B)
        (formedBy $book (Issued FirstRow (Build FirstRow (Field $B (Field $u NoFields))))
           (AppliedFamily FirstRow (Field $B NoFields)))))))

(= (cases Dependent)
   (let* (($path (identity:walk))
          ($iteration (repeat-law (repeat-count)))
          ($pack (quote (Ann (Sigma i Nat (Id Nat i i)) (Pair zero (Refl zero))))))
     (quote
       ($path $iteration
        (checks (fn f (Pi k Nat (App (fn y Nat (Id Nat y y)) k)) zero)
                (Pi f (Pi k Nat (Id Nat k k)) Nat))
        (checks (Ann (App (fn x Nat Nat) zero) zero) Nat)
        (checks zero (App (fn x Nat Nat) (succ zero)))
        (has (fn x Nat x) (Pi y Nat Nat))
        (has (Pi a (Sort 0) Nat) (Sort 1))
        (has (Sigma a (Sort 0) (Sort 1)) (Sort 2))
        (has (Pair (succ zero) True) (Sigma n Nat Bool))
        (has (Fst $pack) Nat)
        (has (Snd $pack) (Id Nat (Fst $pack) (Fst $pack)))
        (computes (IndG Nat (Params) (fn n (Id Nat n n)) (Cases (Case zero (Refl zero)) (Case succ (fn k (fn ih (Refl (succ k)))))) (Indices) (succ zero))
           (Refl (succ zero)) (Id Nat (succ zero) (succ zero)))
        (computes (IndG Nat (Params) (fn n Nat) (Cases (Case zero zero) (Case succ (fn k (fn ih (succ ih))))) (Indices) zero) zero Nat)
        (computes (IndG Nat (Params) (fn n Nat) (Cases (Case zero zero) (Case succ (fn k (fn ih (succ ih))))) (Indices) (succ zero))
           (succ (IndG Nat (Params) (fn n Nat) (Cases (Case zero zero) (Case succ (fn k (fn ih (succ ih))))) (Indices) zero)) Nat)
        (has (IndG Nat (Params) (fn n (Id Nat n n)) (Cases (Case zero (Refl zero)) (Case succ (fn k (fn ih (J Nat k (fn j (fn path (Id Nat (succ k) (succ j)))) (Refl (succ k)) k ih))))) (Indices) (succ zero)) (Id Nat (succ zero) (succ zero)))
        (has (Code Bool) (Sort 0))
        (checks Nat (Sort 1))
        (checks (Sort 0) (Sort 2))
        (checks (fn n Nat Nat) (Pi n Nat (Sort 1)))
        (checks (Pair Nat Bool) (Sigma A (Sort 1) (Sort 1)))
        (checks (Refl Nat) (Id (Sort 1) Nat Nat))
        (checks (Pair zero (Refl zero)) (Sigma i Nat (Id Nat i i)))
        (has (App (fn T (Sort 1) T) Nat) (Sort 1))
        (checks (Ann (Sigma A (Sort 0) (Sort 0)) (Pair Nat Bool)) (Sigma T (Sort 1) (Sort 1)))
        (has (Ann Nat zero) Nat)
        (computes (Fst (Pair zero True)) zero Nat)
        (computes (Snd (Pair zero False)) False Bool)
        (computes (App (fn x Nat (Refl x)) zero)
                  (Refl zero) (Id Nat zero zero))
        (computes (Unquote (quote False)) False Bool)
        (computes (Unquote (CodeApp (quote (fn x Nat (succ x))) (quote zero)))
                  (App (Unquote (quote (fn x Nat (succ x)))) (Unquote (quote zero))) Nat)))))

; A profile must pass its parents' examples in the same execution.
(= (across $name)
   (let $path (case $name
         ((Shared (Shared)) (Common (Shared Common))
          (Foundation (Shared Common Foundation)) (Aczel (Shared Common Aczel))
          (Compact (Shared Compact)) (HOTG (Shared Common Foundation HOTG))
          (Dependent (Dependent Constructors Catalogue))))
     (reverse (foldl-atom $path () $all $stage
        (foldl-atom (cases $stage) $all $rest $q (cons-atom $q $rest))))))
