; Dependent quotient descent along a projection with a section.
; Every proof uses J-transport directly with no global UIP, extensionality,
; axiom of choice, or unrestricted elimination from squash.
!(import! &self set-reading (Membership El elem member the Subsingleton
                             elem-the the-member the-elem))
!(import! &self set-laws (Section Quotient split-quotient
                          Squash squash-by-quotient
                          transport apd
                          DependentRespects DependentFactors DependentDescent
                          DependentQuotient split-quotient-dependent
                          dependent-descent-unique dependent-factors-respects
                          quotient-from-dependent
                          DependentSquash dependent-squash-by-quotient
                          sigma-transport-eq quotient-dependent-by-uip))
!(import! &self hedberg (Found UIP decidable-uip))
!(import! &self nat (nat-uip))
!(import! &self vectors (Vec Nil Cons End end Tuple pack-vector unpack-vector unpack-pack))
!(import! &self vector-index (Below Fin))
!(import! &self empty (Void))
!(import! &self identity (cong sym trans))

; Shared auxiliary types and basic inductive lemmas (no UIP / no K / no funext).
(: Label (Inductive 0 (Sort 0) (Constructors (left Label) (right Label))))
(: Marked (Definition (Pi P (Sort 0) (Sort 0))
   (fn P (Sigma p P Label))))
(: erase-tag (Definition (Pi P (Sort 0) (Pi x (Ref Marked P) P))
   (fn P (fn x (Fst x)))))
(: pick (Definition
   (Pi P (Sort 0) (Pi t Label (Ref Section (Ref Marked P) P (Ref erase-tag P))))
   (fn P (fn t (Pair (fn p (Pair p t)) (fn p (Refl p)))))))
(: dependent-forget (Definition
   (Pi P (Sort 0) (Pi t Label (Ref DependentQuotient (Ref Marked P) P (Ref erase-tag P))))
   (fn P (fn t (Ref split-quotient-dependent (Ref Marked P) P (Ref erase-tag P) (Ref pick P t))))))

(: end-path (Definition (Pi x End (Id End x end))
   (fn x (IndG End (Params) (fn y (Id End y end))
            (Cases (Case end (Refl end))) (Indices) x))))
(: unique-end (Definition (Ref Subsingleton End)
   (fn p (fn q (Ref trans End p end q (Ref end-path p) (Ref sym End q end (Ref end-path q)))))))
(: unique-void (Definition (Ref Subsingleton Void)
   (fn p (IndG Void (Params) (fn x (Pi q Void (Id Void x q))) (Cases) (Indices) p))))
(: unique-below (Definition
   (Pi n Nat (Pi i Nat (Ref Subsingleton (Ref Below n i))))
   (fn n
     (IndG Nat (Params) (fn m (Pi i Nat (Ref Subsingleton (Ref Below m i))))
       (Cases (Case zero (fn i (Ref unique-void)))
         (Case succ (fn m (fn smaller (fn i
            (IndG Nat (Params) (fn j (Ref Subsingleton (Ref Below (succ m) j)))
              (Cases (Case zero (Ref unique-end))
                     (Case succ (fn j (fn unused (App smaller j)))))
              (Indices) i))))))
       (Indices) n))))
(: below-self (Definition
   (Pi n Nat (Ref Below (succ n) n))
   (fn n
     (IndG Nat (Params) (fn k Nat (Ref Below (succ k) k))
       (Cases (Case zero end)
              (Case succ (fn k (fn ih ih))))
       (Indices) n))))
(: below-weaken (Definition
   (Pi n Nat (Pi i Nat (Pi p (Ref Below n i) (Ref Below (succ n) i))))
   (fn n
     (IndG Nat (Params) (fn m (Pi i Nat (Pi p (Ref Below m i) (Ref Below (succ m) i))))
       (Cases (Case zero (fn i (fn p (IndG Void (Params) (fn v (Ref Below (succ zero) i)) (Cases) (Indices) p))))
              (Case succ (fn m (fn ih (fn i
                (IndG Nat (Params) (fn j (Pi p (Ref Below (succ m) j) (Ref Below (succ (succ m)) j)))
                  (Cases (Case zero (fn p end))
                         (Case succ (fn j (fn unused (fn p (App (App ih j) p))))))
                  (Indices) i))))))
       (Indices) n))))
(: tags-apart (Definition (Pi p (Id Label left right) Void)
   (fn p (J Label left (fn x Label (fn h (Id Label left x)
     (IndG Label (Params) (fn l (Sort 0)) (Cases (Case left End) (Case right Void)) (Indices) x)))
     end right p))))

; ============================================================================
; 1. Genuinely varying family: Vec Nat n over Q = Nat with two sections,
;    plus predicative (Levels 0 0 0) check and nondependent bridge
; ============================================================================
(: countdown (Definition (Pi n Nat (Vec Nat n))
   (fn n
     (IndG Nat (Params) (fn k Nat (Vec Nat k))
       (Cases (Case zero (Nil Nat))
              (Case succ (fn k (fn rest (Cons Nat k k rest)))))
       (Indices) n))))
(: marked-countdown (Definition
   (Pi x (Ref Marked Nat) (Vec Nat (Ref erase-tag Nat x)))
   (fn x (Ref countdown (Fst x)))))
(: marked-countdown-respects (Definition
   (Ref DependentRespects (Ref Marked Nat) Nat (Ref erase-tag Nat)
        (fn n (Vec Nat n)) (Ref marked-countdown))
   (fn x (fn y (fn same
     (Ref apd Nat (fn n (Vec Nat n)) (Ref countdown) (Fst x) (Fst y) same))))))
(: descend-countdown (Definition
   (Pi t Label
      (Ref DependentDescent (Ref Marked Nat) Nat (Ref erase-tag Nat)
           (fn n (Vec Nat n)) (Ref marked-countdown)))
   (fn t
     (App (App (App (Ref dependent-forget Nat t) (fn n (Vec Nat n)))
               (Ref marked-countdown))
          (Ref marked-countdown-respects)))))
(: countdown-on-q (Definition (Pi t Label (Pi n Nat (Vec Nat n)))
   (fn t (Fst (Ref descend-countdown t)))))
(: countdown-factors (Definition
   (Pi t Label (Ref DependentFactors (Ref Marked Nat) Nat (Ref erase-tag Nat)
                    (fn n (Vec Nat n)) (Ref marked-countdown) (Ref countdown-on-q t)))
   (fn t (Fst (Snd (Ref descend-countdown t))))))
(: countdown-independent (Definition
   (Pi n Nat (Id (Vec Nat n) (Ref countdown-on-q left n) (Ref countdown-on-q right n)))
   (Ref dependent-descent-unique (Ref Marked Nat) Nat (Ref erase-tag Nat)
        (fn n (Vec Nat n)) (Ref marked-countdown)
        (Ref descend-countdown left) (Ref descend-countdown right))))

; Nondependent quotient recovered directly from DependentQuotient.
(: nondep-via-dep (Definition
   (Pi t Label (Ref Quotient (Ref Marked Nat) Nat (Ref erase-tag Nat)))
   (fn t (Ref quotient-from-dependent (Ref Marked Nat) Nat (Ref erase-tag Nat)
              (Ref dependent-forget Nat t)))))
(: nondep-id (Definition
   (Pi t Label (Pi n Nat Nat))
   (fn t (Fst (App (App (App (Ref nondep-via-dep t) Nat) (fn x (Fst x)))
                   (fn x (fn y (fn same same))))))))

; Branching tag-aware observer whose left and right branches are only
; propositionally equal (via unpack-pack, not convertible for symbolic n).
(: branching-countdown (Definition
   (Pi x (Ref Marked Nat) (Vec Nat (Ref erase-tag Nat x)))
   (fn x
     (IndG Label (Params) (fn l (Vec Nat (Fst x)))
       (Cases (Case left (Ref countdown (Fst x)))
              (Case right (Ref unpack-vector Nat (Fst x)
                             (Ref pack-vector Nat (Fst x) (Ref countdown (Fst x))))))
       (Indices) (Snd x)))))
(: branching-agrees (Definition
   (Pi x (Ref Marked Nat) (Id (Vec Nat (Fst x)) (Ref branching-countdown x) (Ref countdown (Fst x))))
   (fn x
     (IndG Label (Params)
       (fn l (Id (Vec Nat (Fst x))
                 (IndG Label (Params) (fn tag (Vec Nat (Fst x)))
                   (Cases (Case left (Ref countdown (Fst x)))
                          (Case right (Ref unpack-vector Nat (Fst x)
                                         (Ref pack-vector Nat (Fst x) (Ref countdown (Fst x))))))
                   (Indices) l)
                 (Ref countdown (Fst x))))
       (Cases (Case left (Refl (Ref countdown (Fst x))))
              (Case right (Ref unpack-pack Nat (Fst x) (Ref countdown (Fst x)))))
       (Indices) (Snd x)))))
(: branching-respects (Definition
   (Ref DependentRespects (Ref Marked Nat) Nat (Ref erase-tag Nat)
        (fn n (Vec Nat n)) (Ref branching-countdown))
   (fn x (fn y (fn same
     (Ref trans (Vec Nat (Fst y))
       (Ref transport Nat (fn n (Vec Nat n)) (Fst x) (Fst y) same (Ref branching-countdown x))
       (Ref transport Nat (fn n (Vec Nat n)) (Fst x) (Fst y) same (Ref countdown (Fst x)))
       (Ref branching-countdown y)
       (Ref cong (Vec Nat (Fst x)) (Vec Nat (Fst y))
         (fn u (Ref transport Nat (fn n (Vec Nat n)) (Fst x) (Fst y) same u))
         (Ref branching-countdown x) (Ref countdown (Fst x)) (Ref branching-agrees x))
       (Ref trans (Vec Nat (Fst y))
         (Ref transport Nat (fn n (Vec Nat n)) (Fst x) (Fst y) same (Ref countdown (Fst x)))
         (Ref countdown (Fst y))
         (Ref branching-countdown y)
         (Ref apd Nat (fn n (Vec Nat n)) (Ref countdown) (Fst x) (Fst y) same)
         (Ref sym (Vec Nat (Fst y)) (Ref branching-countdown y) (Ref countdown (Fst y))
              (Ref branching-agrees y)))))))))
(: descend-branching (Definition
   (Pi t Label
      (Ref DependentDescent (Ref Marked Nat) Nat (Ref erase-tag Nat)
           (fn n (Vec Nat n)) (Ref branching-countdown)))
   (fn t
     (App (App (App (Ref dependent-forget Nat t) (fn n (Vec Nat n)))
               (Ref branching-countdown))
          (Ref branching-respects)))))
(: branching-unique (Definition
   (Pi n Nat (Id (Vec Nat n)
                 (App (Fst (Ref descend-branching left)) n)
                 (App (Fst (Ref descend-branching right)) n)))
   (Ref dependent-descent-unique (Ref Marked Nat) Nat (Ref erase-tag Nat)
        (fn n (Vec Nat n)) (Ref branching-countdown)
        (Ref descend-branching left) (Ref descend-branching right))))

!(VaryingFamilySection
   (LevelsSplit (car-atom (type:levels (Ref split-quotient-dependent)
      (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
        (Pi s (Ref Section X Q project) (Ref DependentQuotient X Q project))))))))
   (LevelsSpec (index-atom (type:levels (Ref split-quotient-dependent)
      (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
        (Pi s (Ref Section X Q project) (Ref DependentQuotient X Q project)))))) 1))
   (LevelsNondep (index-atom (type:levels (Ref quotient-from-dependent)
      (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
        (Pi dq (Ref DependentQuotient X Q project) (Ref Quotient X Q project)))))) 1))
   (LevelsConverse (index-atom (type:levels (Ref dependent-factors-respects)
      (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
        (Pi B (Pi y Q (Sort 0)) (Pi f (Pi x X (App B (App project x)))
          (Pi g (Pi y Q (App B y))
            (Pi law (Ref DependentFactors X Q project B f g)
              (Ref DependentRespects X Q project B f))))))))) 1))
   (LevelsUnique (index-atom (type:levels (Ref dependent-descent-unique)
      (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
        (Pi B (Pi y Q (Sort 0)) (Pi f (Pi x X (App B (App project x)))
          (Pi d1 (Ref DependentDescent X Q project B f)
            (Pi d2 (Ref DependentDescent X Q project B f)
              (Pi y Q (Id (App B y) (App (Fst d1) y) (App (Fst d2) y))))))))))) 1))
   (LevelsSquash (index-atom (type:levels (Ref dependent-squash-by-quotient)
      (Pi X (Sort 0) (Pi S (Sort 0) (Pi hide (Pi x X S)
        (Pi mere (Ref Subsingleton S)
          (Pi q (Ref DependentQuotient X S hide)
            (Ref DependentSquash X S hide))))))) 1))
   (AtZero (type:normal (Ref countdown-on-q left zero)))
   (AtTwoLeft (type:normal (Ref countdown-on-q left (succ (succ zero)))))
   (AtTwoRight (type:normal (Ref countdown-on-q right (succ (succ zero)))))
   (AtThree (type:normal (Ref countdown-on-q left (succ (succ (succ zero))))))
   (FactorsTyped (car-atom (type:infer (Ref countdown-factors left))))
   (FactorAtRight (let (Normal $T $v) (type:normal (App (Ref countdown-factors left) (Pair (succ (succ zero)) right))) $v))
   (UniqueTyped (car-atom (type:infer (Ref countdown-independent))))
   (UniqueAtTwo (let (Normal $T $v) (type:normal (Ref countdown-independent (succ (succ zero)))) $v))
   (BranchNonConvertible (type:equal (Pi n Nat (Vec Nat n))
                            (Fst (Ref descend-branching left))
                            (Fst (Ref descend-branching right))))
   (BranchUniqueTyped (car-atom (type:infer (Ref branching-unique))))
   (BranchAtTwoLeft (type:normal (App (Fst (Ref descend-branching left)) (succ (succ zero)))))
   (BranchAtTwoRight (type:normal (App (Fst (Ref descend-branching right)) (succ (succ zero)))))
   (BranchUniqueAtTwo (let (Normal $T $v) (type:normal (Ref branching-unique (succ (succ zero)))) $v))
   (NondepBridge (type:normal (Ref nondep-id left (succ (succ zero))))
                 (type:normal (Ref nondep-id right (succ (succ zero))))))

; ============================================================================
; 2. Non-definitional (non-Refl) section proof: unpack-pack on Tuple -> Vec
;    with genuinely varying family Vec Bool (vec-sum m v)
; ============================================================================
(: add-nat (Definition (Pi a Nat (Pi b Nat Nat))
   (fn a (fn b
     (IndG Nat (Params) (fn k Nat Nat)
       (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih)))))
       (Indices) a)))))
(: vec-sum (Definition (Pi m Nat (Pi v (Vec Nat m) Nat))
   (fn m (fn v
     (IndG Vec (Params Nat) (fn k (fn ys Nat))
       (Cases (Case Nil zero)
              (Case Cons (fn k (fn x (fn tail (fn ih (Ref add-nat x ih)))))))
       (Indices m) v)))))
(: repeat-bool (Definition (Pi n Nat (Pi b Bool (Vec Bool n)))
   (fn n (fn b
     (IndG Nat (Params) (fn k Nat (Vec Bool k))
       (Cases (Case zero (Nil Bool))
              (Case succ (fn k (fn rest (Cons Bool k b rest)))))
       (Indices) n)))))
(: unpack-marked (Definition
   (Pi m Nat (Pi x (Ref Marked (Ref Tuple Nat m)) (Vec Nat m)))
   (fn m (fn x (Ref unpack-vector Nat m (Fst x))))))
(: pack-section (Definition
   (Pi m Nat (Pi t Label
      (Ref Section (Ref Marked (Ref Tuple Nat m)) (Vec Nat m) (Ref unpack-marked m))))
   (fn m (fn t
     (Pair (fn v (Pair (Ref pack-vector Nat m v) t))
           (Ref unpack-pack Nat m))))))
(: sum-bool-family (Definition (Pi m Nat (Pi v (Vec Nat m) (Sort 0)))
   (fn m (fn v (Vec Bool (Ref vec-sum m v))))))
(: marked-sum-bools (Definition
   (Pi m Nat (Pi x (Ref Marked (Ref Tuple Nat m))
      (App (Ref sum-bool-family m) (Ref unpack-marked m x))))
   (fn m (fn x (Ref repeat-bool (Ref vec-sum m (Ref unpack-marked m x)) True)))))
(: descend-nonrefl (Definition
   (Pi m Nat (Pi t Label
      (Ref DependentDescent (Ref Marked (Ref Tuple Nat m)) (Vec Nat m)
           (Ref unpack-marked m) (Ref sum-bool-family m) (Ref marked-sum-bools m))))
   (fn m (fn t
     (App (App (App (Ref split-quotient-dependent
                         (Ref Marked (Ref Tuple Nat m)) (Vec Nat m)
                         (Ref unpack-marked m) (Ref pack-section m t))
                    (Ref sum-bool-family m))
               (Ref marked-sum-bools m))
          (fn x (fn y (fn same
            (Ref apd (Vec Nat m) (Ref sum-bool-family m)
                 (fn v (Ref repeat-bool (Ref vec-sum m v) True))
                 (Ref unpack-marked m x) (Ref unpack-marked m y) same)))))))))
(: nonrefl-unique (Definition
   (Pi m Nat (Pi v (Vec Nat m)
      (Id (Vec Bool (Ref vec-sum m v))
          (App (Fst (Ref descend-nonrefl m left)) v)
          (App (Fst (Ref descend-nonrefl m right)) v))))
   (fn m
     (Ref dependent-descent-unique
          (Ref Marked (Ref Tuple Nat m)) (Vec Nat m)
          (Ref unpack-marked m) (Ref sum-bool-family m) (Ref marked-sum-bools m)
          (Ref descend-nonrefl m left) (Ref descend-nonrefl m right)))))

!(NonReflSection
   (DescentTyped (car-atom (type:infer (Ref descend-nonrefl))))
   (UniqueTyped (car-atom (type:infer (Ref nonrefl-unique))))
   (SumThree (type:normal (App (Fst (Ref descend-nonrefl (succ (succ zero)) left))
                               (Cons Nat (succ zero) (succ (succ zero))
                                 (Cons Nat zero (succ zero) (Nil Nat))))))
   (SumOne (type:normal (App (Fst (Ref descend-nonrefl (succ (succ zero)) right))
                             (Cons Nat (succ zero) (succ zero)
                               (Cons Nat zero zero (Nil Nat))))))
   (FactorConcrete (let (Normal $T $v)
     (type:normal (App (Fst (Snd (Ref descend-nonrefl (succ (succ zero)) left)))
                       (Pair (Pair (succ zero) (Pair (succ zero) end)) right))) $v))
   (UniqueConcrete (let (Normal $T $v)
     (type:normal (Ref nonrefl-unique (succ (succ zero))
                       (Cons Nat (succ zero) (succ zero)
                         (Cons Nat zero (succ zero) (Nil Nat))))) $v)))

; ============================================================================
; 3. Dependent membership witness via El/elem/member/the & DependentSquash
; ============================================================================
(: InOrd (Definition (Ref Membership Nat)
   (fn x (fn n (Ref Below n x)))))
(: Recorded (Definition (Ref Membership Nat)
   (fn x (fn n (Sigma evidence (Ref Below n x) Label)))))
(: RecordedFin (Definition (Pi n Nat (Sort 0))
   (fn n (Sigma x Nat (App (App (Ref Recorded) x) n)))))
(: forget-record (Definition
   (Pi n Nat (Pi r (Ref RecordedFin n) (Ref Fin n)))
   (fn n (fn r
     (Ref the Nat (Ref InOrd) n
          (Ref elem Nat (Ref Recorded) n r)
          (Fst (Ref member Nat (Ref Recorded) n r)))))))
(: record-section (Definition
   (Pi n Nat (Pi t Label (Ref Section (Ref RecordedFin n) (Ref Fin n) (Ref forget-record n))))
   (fn n (fn t
     (Pair
       (fn i (Ref the Nat (Ref Recorded) n
                  (Ref elem Nat (Ref InOrd) n i)
                  (Pair (Ref member Nat (Ref InOrd) n i) t)))
       (fn i (Ref the-member Nat (Ref InOrd) n i)))))))
; 3A. Dependent membership-witness family B(i) = InOrd (elem i) n over Q = Fin n.
(: MemAt (Definition (Pi n Nat (Pi i (Ref Fin n) (Sort 0)))
   (fn n (fn i (App (App (Ref InOrd) (Ref elem Nat (Ref InOrd) n i)) n)))))
(: record-membership (Definition
   (Pi n Nat (Pi r (Ref RecordedFin n) (Ref MemAt n (Ref forget-record n r))))
   (fn n (fn r (Fst (Ref member Nat (Ref Recorded) n r))))))
(: descend-membership (Definition
   (Pi n Nat (Pi t Label
      (Ref DependentDescent (Ref RecordedFin n) (Ref Fin n) (Ref forget-record n)
           (Ref MemAt n) (Ref record-membership n))))
   (fn n (fn t
     (App (App (App (Ref split-quotient-dependent (Ref RecordedFin n) (Ref Fin n)
                         (Ref forget-record n) (Ref record-section n t))
                    (Ref MemAt n))
               (Ref record-membership n))
          (fn x (fn y (fn same
            (App (App (Ref unique-below n (Ref elem Nat (Ref InOrd) n (Ref forget-record n y)))
                      (Ref transport (Ref Fin n) (Ref MemAt n)
                           (Ref forget-record n x) (Ref forget-record n y) same
                           (Ref record-membership n x)))
                 (Ref record-membership n y))))))))))
(: membership-reconstruct (Definition
   (Pi n Nat (Pi t Label (Pi i (Ref Fin n)
      (Id (Ref Fin n)
          (Ref the Nat (Ref InOrd) n
               (Ref elem Nat (Ref InOrd) n i)
               (App (Fst (Ref descend-membership n t)) i))
          i))))
   (fn n (fn t (fn i
     (Ref the-elem Nat (Ref InOrd) n i
          (Ref unique-below n (Ref elem Nat (Ref InOrd) n i))
          (App (Fst (Ref descend-membership n t)) i)))))))

; 3B. Non-subsingleton El family over Q = Nat: Fin (succ n) == El Nat InOrd (succ n).
(: top-ordinal-marked (Definition
   (Pi x (Ref Marked Nat) (Ref Fin (succ (Ref erase-tag Nat x))))
   (fn x (Ref the Nat (Ref InOrd) (succ (Fst x)) (Fst x) (Ref below-self (Fst x))))))
(: descend-top-el (Definition
   (Pi t Label
      (Ref DependentDescent (Ref Marked Nat) Nat (Ref erase-tag Nat)
           (fn n (Ref Fin (succ n))) (Ref top-ordinal-marked)))
   (fn t
     (App (App (App (Ref dependent-forget Nat t) (fn n (Ref Fin (succ n))))
               (Ref top-ordinal-marked))
          (fn x (fn y (fn same
            (Ref apd Nat (fn n (Ref Fin (succ n)))
                 (fn k (Ref the Nat (Ref InOrd) (succ k) k (Ref below-self k)))
                 (Fst x) (Fst y) same))))))))
(: top-el-elem (Definition
   (Pi t Label (Pi n Nat
      (Id Nat (Ref elem Nat (Ref InOrd) (succ n) (App (Fst (Ref descend-top-el t)) n)) n)))
   (fn t (fn n (Ref elem-the Nat (Ref InOrd) (succ n) n (Ref below-self n))))))
(: top-el-unique (Definition
   (Pi n Nat (Id (Ref Fin (succ n))
                 (App (Fst (Ref descend-top-el left)) n)
                 (App (Fst (Ref descend-top-el right)) n)))
   (Ref dependent-descent-unique (Ref Marked Nat) Nat (Ref erase-tag Nat)
        (fn n (Ref Fin (succ n))) (Ref top-ordinal-marked)
        (Ref descend-top-el left) (Ref descend-top-el right))))

; 3C. DependentSquash into a genuinely non-constant dependent family of
;     subsingletons over S = End (not convertible to a constant family).
(: EndSubFamily (Definition (Pi n Nat (Pi i Nat (Pi e End (Sort 0))))
   (fn n (fn i (fn e
     (IndG End (Params) (fn u (Sort 0))
       (Cases (Case end (Ref Below (succ n) i))) (Indices) e))))))
(: end-sub-unique (Definition
   (Pi n Nat (Pi i Nat (Pi e End (Ref Subsingleton (Ref EndSubFamily n i e)))))
   (fn n (fn i (fn e
     (IndG End (Params) (fn u (Ref Subsingleton (Ref EndSubFamily n i u)))
       (Cases (Case end (Ref unique-below (succ n) i))) (Indices) e))))))
(: hidden-dep-end (Definition
   (Pi t Label (Ref DependentSquash (Ref Marked End) End (Ref erase-tag End)))
   (fn t
     (Ref dependent-squash-by-quotient (Ref Marked End) End (Ref erase-tag End)
          (Ref unique-end) (Ref dependent-forget End t)))))
(: squash-dep-witness (Definition
   (Pi n Nat (Pi i Nat (Pi p (Ref Below n i) (Pi t Label
      (Pi e End (Ref EndSubFamily n i e))))))
   (fn n (fn i (fn p (fn t
     (Fst (App (App (App (Snd (Ref hidden-dep-end t)) (Ref EndSubFamily n i))
                    (Ref end-sub-unique n i))
               (fn x (IndG End (Params) (fn u (Ref EndSubFamily n i u))
                       (Cases (Case end (Ref below-weaken n i p)))
                       (Indices) (Fst x)))))))))))

!(MembershipSection
   (RecordedIsEl (type:equal (Pi n Nat (Sort 1))
                    (fn n Nat (Ref RecordedFin n))
                    (fn n Nat (Ref El Nat (Ref Recorded) n))))
   (FinIsEl (type:equal (Pi n Nat (Sort 1))
               (fn n Nat (Ref Fin n))
               (fn n Nat (Ref El Nat (Ref InOrd) n))))
   (MemWitnessVal (type:normal (App (Fst (Ref descend-membership (succ (succ (succ zero))) left))
                                    (Ref the Nat (Ref InOrd) (succ (succ (succ zero))) (succ (succ zero)) end))))
   (MemReconstruct (let (Normal $T $v)
     (type:normal (Ref membership-reconstruct (succ (succ (succ zero))) right
                       (Ref the Nat (Ref InOrd) (succ (succ (succ zero))) (succ (succ zero)) end))) $v))
   (TopElZero (type:normal (App (Fst (Ref descend-top-el left)) zero)))
   (TopElTwo (type:normal (App (Fst (Ref descend-top-el right)) (succ (succ zero)))))
   (TopElElem (let (Normal $T $v) (type:normal (Ref top-el-elem left (succ (succ zero)))) $v))
   (TopElUnique (let (Normal $T $v) (type:normal (Ref top-el-unique (succ (succ zero)))) $v))
   (DepSquashNonConstant (type:equal (Pi e End (Sort 0))
                            (Ref EndSubFamily (succ (succ (succ zero))) (succ (succ zero)))
                            (fn e (Ref Below (succ (succ (succ (succ zero)))) (succ (succ zero))))))
   (DepSquashTyped (car-atom (type:infer (Ref squash-dep-witness))))
   (DepSquashVal (type:normal (Ref squash-dep-witness (succ (succ (succ zero))) (succ (succ zero)) end right end))))

; ============================================================================
; 4. Observer unable to descend: genuinely dependent tag-reading family
;    cannot satisfy DependentRespects AND cannot factor through any g
; ============================================================================
(: replicate-label (Definition (Pi n Nat (Pi l Label (Vec Label n)))
   (fn n (fn l
     (IndG Nat (Params) (fn k Nat (Vec Label k))
       (Cases (Case zero (Nil Label))
              (Case succ (fn k (fn rest (Cons Label k l rest)))))
       (Indices) n)))))
(: head-label (Definition (Pi n Nat (Pi v (Vec Label (succ n)) Label))
   (fn n (fn v
     (IndG Vec (Params Label)
       (fn k (fn ys (IndG Nat (Params) (fn j (Sort 0))
                       (Cases (Case zero End) (Case succ (fn m (fn u Label))))
                       (Indices) k)))
       (Cases (Case Nil end)
              (Case Cons (fn k (fn x (fn tail (fn ih x))))))
       (Indices (succ n)) v)))))
(: tagged-vec (Definition
   (Pi x (Ref Marked Nat) (Vec Label (succ (Ref erase-tag Nat x))))
   (fn x (Cons Label (Fst x) (Snd x) (Ref replicate-label (Fst x) left)))))
(: tagged-vec-breaks-respects (Definition
   (Pi n Nat
      (Pi law (Ref DependentRespects (Ref Marked Nat) Nat (Ref erase-tag Nat)
                   (fn k (Vec Label (succ k))) (Ref tagged-vec))
         Void))
   (fn n (fn law
     (Ref tags-apart
       (Ref cong (Vec Label (succ n)) Label (Ref head-label n)
            (Ref tagged-vec (Pair n left))
            (Ref tagged-vec (Pair n right))
            (App (App (App law (Pair n left)) (Pair n right)) (Refl n))))))))
(: tagged-vec-no-factor (Definition
   (Pi n Nat
      (Pi g (Pi k Nat (Vec Label (succ k)))
         (Pi law (Ref DependentFactors (Ref Marked Nat) Nat (Ref erase-tag Nat)
                      (fn k (Vec Label (succ k))) (Ref tagged-vec) g)
            Void)))
   (fn n (fn g (fn law
     (Ref tagged-vec-breaks-respects n
       (Ref dependent-factors-respects (Ref Marked Nat) Nat (Ref erase-tag Nat)
            (fn k (Vec Label (succ k))) (Ref tagged-vec) g law)))))))

; Unrestricted elimination from a squash (S = End) into non-subsingleton Vec Label 1 fails.
(: squash-tag-obs (Definition
   (Pi x (Ref Marked End) (Vec Label (succ zero)))
   (fn x (Cons Label zero (Snd x) (Nil Label)))))
(: squash-tag-no-factor (Definition
   (Pi g (Pi e End (Vec Label (succ zero)))
      (Pi law (Ref DependentFactors (Ref Marked End) End (Ref erase-tag End)
                   (fn e (Vec Label (succ zero))) (Ref squash-tag-obs) g)
         Void))
   (fn g (fn law
     (Ref tags-apart
       (Ref cong (Vec Label (succ zero)) Label (Ref head-label zero)
            (Ref squash-tag-obs (Pair end left))
            (Ref squash-tag-obs (Pair end right))
            (App (App (App (Ref dependent-factors-respects (Ref Marked End) End (Ref erase-tag End)
                                (fn e (Vec Label (succ zero))) (Ref squash-tag-obs) g law)
                           (Pair end left))
                      (Pair end right))
                 (Refl end))))))))

!(RefusalObserverSection
   (BreaksRespectsTyped (car-atom (type:infer (Ref tagged-vec-breaks-respects))))
   (NoFactorTyped (car-atom (type:infer (Ref tagged-vec-no-factor))))
   (SquashUnrestrictedBlocked (car-atom (type:infer (Ref squash-tag-no-factor))))
   (SameFiberControlOk (car-atom (type:check (Refl (Ref countdown zero))
      (Id (Vec Nat zero)
          (Ref transport Nat (fn n (Vec Nat n)) zero zero (Refl zero)
               (Ref marked-countdown (Pair zero left)))
          (Ref marked-countdown (Pair zero right))))))
   (SameFiberTagRejected (type:check (Refl (Ref tagged-vec (Pair zero left)))
      (Id (Vec Label (succ zero))
          (Ref transport Nat (fn k (Vec Label (succ k))) zero zero (Refl zero)
               (Ref tagged-vec (Pair zero left)))
          (Ref tagged-vec (Pair zero right))))))

; ============================================================================
; 5. Wrong endpoint, direction, section, region/membership, & no-UIP neighbours
; ============================================================================
(: RecordAtOne (Definition (Sort 1) (Ref El Nat (Ref Recorded) (succ zero))))
(: rec-first (Definition (Ref RecordAtOne)
   (Ref the Nat (Ref Recorded) (succ zero) zero (Pair end left))))
(: rec-second (Definition (Ref RecordAtOne)
   (Ref the Nat (Ref Recorded) (succ zero) zero (Pair end right))))
(: rec-distinguish (Definition (Pi p (Id (Ref RecordAtOne) (Ref rec-first) (Ref rec-second)) Void)
   (fn p (J (Ref RecordAtOne) (Ref rec-first)
     (fn x (Ref RecordAtOne) (fn e (Id (Ref RecordAtOne) (Ref rec-first) x)
       (IndG Label (Params) (fn tag (Sort 0)) (Cases (Case left End) (Case right Void))
             (Indices) (Snd (Snd x)))))
     end (Ref rec-second) p))))

!(NeighboursSection
   (WrongTransportEndpoint
      (type:infer (Ref transport Nat (fn n (Vec Nat n)) (succ zero) (succ (succ zero))
                       (Refl (succ zero)) (Cons Nat zero zero (Nil Nat)))))
   (WrongTransportFiber
      (type:infer (Ref transport Nat (fn n (Vec Nat n)) (succ zero) (succ zero)
                       (Refl (succ zero)) (Nil Nat))))
   (WrongApdEndpoint
      (type:infer (Ref apd Nat (fn n (Vec Nat n)) (Ref countdown)
                       (succ zero) (succ (succ zero)) (Refl (succ zero)))))
   (WrongRespectsNoTransport
      (type:check (fn x (fn y (fn same (Refl (Ref countdown (Fst x))))))
         (Ref DependentRespects (Ref Marked Nat) Nat (Ref erase-tag Nat)
              (fn n (Vec Nat n)) (Ref marked-countdown))))
   (WrongRespectsReflRight
      (type:check (fn x (fn y (fn same (Refl (Ref countdown (Fst y))))))
         (Ref DependentRespects (Ref Marked Nat) Nat (Ref erase-tag Nat)
              (fn n (Vec Nat n)) (Ref marked-countdown))))
   (WrongTransportDirection
      (type:check
         (fn x (fn y (fn same
            (Ref transport Nat (fn n (Vec Nat n)) (Fst y) (Fst x) same (Ref countdown (Fst y))))))
         (Pi x (Ref Marked Nat) (Pi y (Ref Marked Nat)
            (Pi same (Id Nat (Fst x) (Fst y)) (Vec Nat (Fst x)))))))
   (NonReflSectionNotRefl
      (type:check (fn v (Refl v))
         (Pi v (Vec Nat (succ (succ zero)))
            (Id (Vec Nat (succ (succ zero)))
                (Ref unpack-vector Nat (succ (succ zero))
                     (Ref pack-vector Nat (succ (succ zero)) v)) v))))
   (WrongSection
      (type:check (Pair (fn y (Pair zero left)) (fn y (Refl y)))
         (Ref Section (Ref Marked Nat) Nat (Ref erase-tag Nat))))
   (WrongMembershipBoundary
      (type:infer (Ref the Nat (Ref InOrd) (succ (succ zero)) (succ (succ zero)) end))
      (type:infer (Ref the Nat (Ref InOrd) (succ (succ (succ zero))) (succ (succ (succ zero))) end)))
   (WrongFamilyRegion
      (type:check (fn n (Cons Nat n zero (Ref countdown n)))
         (Pi n Nat (Vec Nat n))))
   (WrongBelowRegion
      (type:check (Ref unique-below (succ (succ zero)) (succ (succ zero)))
         (Ref Subsingleton (Ref Below (succ (succ (succ zero))) (succ (succ zero))))))
   (WrongSquashSubsingleton
      (type:check (fn p (fn q (Refl p))) (Ref Subsingleton Label)))
   (ProofRelevantRecords
      (car-atom (type:infer (Ref rec-distinguish)))
      (type:equal (Ref RecordAtOne) (Ref rec-first) (Ref rec-second))
      (type:check (Refl (Ref rec-first)) (Id (Ref RecordAtOne) (Ref rec-first) (Ref rec-second))))
   (NoGlobalUIP
      (type:check (fn A (fn x (fn y (fn p (fn q (Refl p))))))
         (Pi A (Sort 0) (Pi x A (Pi y A (Pi p (Id A x y) (Pi q (Id A x y) (Id (Id A x y) p q))))))))
   (NoAxiomK
      (type:check (fn A (fn x (fn P (fn d (fn p d)))))
         (Pi A (Sort 0) (Pi x A (Pi P (Pi l (Id A x x) (Sort 0))
            (Pi d (App P (Refl x)) (Pi p (Id A x x) (App P p)))))))))

; ============================================================================
; 6. DependentQuotient from ordinary Quotient + local UIP Q (no section arg)
; ============================================================================
; Constructive local UIP on Nat (imported nat-uip via Hedberg) and End.
(: uip-end (Definition (Ref UIP End)
   (Ref decidable-uip End
     (fn a (fn b (Found (Id End a b) (Ref unique-end a b)))))))

; Open proof signatures over abstract Quotient X Q project and local UIP Q.
(: open-uip-descend-fn (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi q (Ref Quotient X Q project) (Pi uip (Ref UIP Q)
         (Pi B (Pi y Q (Sort 0)) (Pi f (Pi x X (App B (App project x)))
            (Pi respects (Ref DependentRespects X Q project B f)
               (Pi y Q (App B y))))))))))
   (fn X (fn Q (fn project (fn q (fn uip (fn B (fn f (fn respects
      (Fst (App (App (App (Ref quotient-dependent-by-uip X Q project q uip) B) f) respects))))))))))))
(: open-uip-factors (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi q (Ref Quotient X Q project) (Pi uip (Ref UIP Q)
         (Pi B (Pi y Q (Sort 0)) (Pi f (Pi x X (App B (App project x)))
            (Pi respects (Ref DependentRespects X Q project B f)
               (Ref DependentFactors X Q project B f
                    (Ref open-uip-descend-fn X Q project q uip B f respects))))))))))
   (fn X (fn Q (fn project (fn q (fn uip (fn B (fn f (fn respects
      (Fst (Snd (App (App (App (Ref quotient-dependent-by-uip X Q project q uip) B) f) respects)))))))))))))
(: open-uip-unique (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi q (Ref Quotient X Q project) (Pi uip (Ref UIP Q)
         (Pi B (Pi y Q (Sort 0)) (Pi f (Pi x X (App B (App project x)))
            (Pi respects (Ref DependentRespects X Q project B f)
               (Pi h (Pi y Q (App B y))
                  (Pi other (Ref DependentFactors X Q project B f h)
                     (Pi y Q (Id (App B y)
                                 (Ref open-uip-descend-fn X Q project q uip B f respects y)
                                 (App h y)))))))))))))
   (fn X (fn Q (fn project (fn q (fn uip (fn B (fn f (fn respects
      (Snd (Snd (App (App (App (Ref quotient-dependent-by-uip X Q project q uip) B) f) respects)))))))))))))
(: open-uip-agrees-with-split (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi s (Ref Section X Q project) (Pi uip (Ref UIP Q)
         (Pi B (Pi y Q (Sort 0)) (Pi f (Pi x X (App B (App project x)))
            (Pi respects (Ref DependentRespects X Q project B f)
               (Pi y Q (Id (App B y)
                           (App (Fst (App (App (App (Ref quotient-dependent-by-uip X Q project
                                                         (Ref split-quotient X Q project s) uip) B) f) respects)) y)
                           (App (Fst (App (App (App (Ref split-quotient-dependent X Q project s) B) f) respects)) y)))))))))))
   (fn X (fn Q (fn project (fn s (fn uip (fn B (fn f (fn respects
      (Ref dependent-descent-unique X Q project B f
           (App (App (App (Ref quotient-dependent-by-uip X Q project
                               (Ref split-quotient X Q project s) uip) B) f) respects)
           (App (App (App (Ref split-quotient-dependent X Q project s) B) f) respects))))))))))))

; Closed successes with varying B using ONLY ordinary Quotient + nat-uip.
(: ordinary-nat-q (Definition
   (Pi t Label (Ref Quotient (Ref Marked Nat) Nat (Ref erase-tag Nat)))
   (fn t (Ref split-quotient (Ref Marked Nat) Nat (Ref erase-tag Nat) (Ref pick Nat t)))))
(: uip-dependent-q (Definition
   (Pi t Label (Ref DependentQuotient (Ref Marked Nat) Nat (Ref erase-tag Nat)))
   (fn t (Ref quotient-dependent-by-uip (Ref Marked Nat) Nat (Ref erase-tag Nat)
              (Ref ordinary-nat-q t) (Ref nat-uip)))))
(: uip-descend-countdown (Definition
   (Pi t Label
      (Ref DependentDescent (Ref Marked Nat) Nat (Ref erase-tag Nat)
           (fn n (Vec Nat n)) (Ref marked-countdown)))
   (fn t (App (App (App (Ref uip-dependent-q t) (fn n (Vec Nat n)))
                   (Ref marked-countdown))
              (Ref marked-countdown-respects)))))
(: uip-descend-branching (Definition
   (Pi t Label
      (Ref DependentDescent (Ref Marked Nat) Nat (Ref erase-tag Nat)
           (fn n (Vec Nat n)) (Ref branching-countdown)))
   (fn t (App (App (App (Ref uip-dependent-q t) (fn n (Vec Nat n)))
                   (Ref branching-countdown))
              (Ref branching-respects)))))
(: uip-branching-unique (Definition
   (Pi n Nat (Id (Vec Nat n)
                 (App (Fst (Ref uip-descend-branching left)) n)
                 (App (Fst (Ref uip-descend-branching right)) n)))
   (Ref dependent-descent-unique (Ref Marked Nat) Nat (Ref erase-tag Nat)
        (fn n (Vec Nat n)) (Ref branching-countdown)
        (Ref uip-descend-branching left) (Ref uip-descend-branching right))))
(: uip-descend-top-el (Definition
   (Pi t Label
      (Ref DependentDescent (Ref Marked Nat) Nat (Ref erase-tag Nat)
           (fn n (Ref Fin (succ n))) (Ref top-ordinal-marked)))
   (fn t (App (App (App (Ref uip-dependent-q t) (fn n (Ref Fin (succ n))))
                   (Ref top-ordinal-marked))
              (fn x (fn y (fn same
                (Ref apd Nat (fn n (Ref Fin (succ n)))
                     (fn k (Ref the Nat (Ref InOrd) (succ k) k (Ref below-self k)))
                     (Fst x) (Fst y) same))))))))
(: uip-agrees-countdown (Definition
   (Pi t Label (Pi n Nat
      (Id (Vec Nat n)
          (App (Fst (Ref uip-descend-countdown t)) n)
          (Ref countdown-on-q t n))))
   (fn t (Ref dependent-descent-unique (Ref Marked Nat) Nat (Ref erase-tag Nat)
              (fn n (Vec Nat n)) (Ref marked-countdown)
              (Ref uip-descend-countdown t) (Ref descend-countdown t)))))

; Non-Refl ordinary quotient (project (n, tag) = n + 0) descended via nat-uip.
(: add-zero-right (Definition (Pi n Nat (Id Nat (Ref add-nat n zero) n))
   (fn n (IndG Nat (Params) (fn k Nat (Id Nat (Ref add-nat k zero) k))
            (Cases (Case zero (Refl zero))
                   (Case succ (fn k (fn ih (Ref cong Nat Nat (fn m (succ m)) (Ref add-nat k zero) k ih)))))
            (Indices) n))))
(: add-zero-proj (Definition (Pi x (Ref Marked Nat) Nat)
   (fn x (Ref add-nat (Fst x) zero))))
(: add-zero-ord-q (Definition
   (Pi t Label (Ref Quotient (Ref Marked Nat) Nat (Ref add-zero-proj)))
   (fn t (Ref split-quotient (Ref Marked Nat) Nat (Ref add-zero-proj)
              (Pair (fn n (Pair n t)) (Ref add-zero-right))))))
(: add-zero-countdown (Definition
   (Pi x (Ref Marked Nat) (Vec Nat (Ref add-zero-proj x)))
   (fn x (Ref countdown (Ref add-zero-proj x)))))
(: uip-descend-add-zero (Definition
   (Pi t Label
      (Ref DependentDescent (Ref Marked Nat) Nat (Ref add-zero-proj)
           (fn n (Vec Nat n)) (Ref add-zero-countdown)))
   (fn t
     (App (App (App (Ref quotient-dependent-by-uip (Ref Marked Nat) Nat (Ref add-zero-proj)
                         (Ref add-zero-ord-q t) (Ref nat-uip))
                    (fn n (Vec Nat n)))
               (Ref add-zero-countdown))
          (fn x (fn y (fn same
            (Ref apd Nat (fn n (Vec Nat n)) (Ref countdown)
                 (Ref add-zero-proj x) (Ref add-zero-proj y) same))))))))
(: uip-add-zero-unique (Definition
   (Pi n Nat (Id (Vec Nat n)
                 (App (Fst (Ref uip-descend-add-zero left)) n)
                 (App (Fst (Ref uip-descend-add-zero right)) n)))
   (Ref dependent-descent-unique (Ref Marked Nat) Nat (Ref add-zero-proj)
        (fn n (Vec Nat n)) (Ref add-zero-countdown)
        (Ref uip-descend-add-zero left) (Ref uip-descend-add-zero right))))

; Even with ordinary Quotient + local UIP Nat, an observer of the lost Label
; coordinate cannot have a DependentDescent (and fails same-fiber endpoints).
(: uip-lost-coord-no-descent (Definition
   (Pi n Nat
      (Pi d (Ref DependentDescent (Ref Marked Nat) Nat (Ref erase-tag Nat)
                 (fn k (Vec Label (succ k))) (Ref tagged-vec))
         Void))
   (fn n (fn d (Ref tagged-vec-no-factor n (Fst d) (Fst (Snd d)))))))

!(UipQuotientSection
   (UipNatTyped (car-atom (type:infer (Ref nat-uip))))
   (UipEndTyped (car-atom (type:infer (Ref uip-end))))
   (LevelsUipMain (index-atom (type:levels (Ref quotient-dependent-by-uip)
      (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
        (Pi q (Ref Quotient X Q project) (Pi uip (Ref UIP Q)
          (Ref DependentQuotient X Q project))))))) 1))
   (LevelsSigmaTransport (index-atom (type:levels (Ref sigma-transport-eq)
      (Pi A (Sort 0) (Pi uip (Ref UIP A) (Pi B (Pi a A (Sort 0))
        (Pi u (Sigma a A (App B a)) (Pi v (Sigma a A (App B a))
          (Pi e (Id (Sigma a A (App B a)) u v)
            (Pi y A (Pi alpha (Id A (Fst u) y) (Pi beta (Id A (Fst v) y)
              (Id (App B y)
                  (Ref transport A B (Fst u) y alpha (Snd u))
                  (Ref transport A B (Fst v) y beta (Snd v))))))))))))) 1))
   (LevelsOpenAgrees (index-atom (type:levels (Ref open-uip-agrees-with-split)
      (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
        (Pi s (Ref Section X Q project) (Pi uip (Ref UIP Q)
          (Pi B (Pi y Q (Sort 0)) (Pi f (Pi x X (App B (App project x)))
            (Pi respects (Ref DependentRespects X Q project B f)
              (Pi y Q (Id (App B y)
                          (App (Fst (App (App (App (Ref quotient-dependent-by-uip X Q project
                                                        (Ref split-quotient X Q project s) uip) B) f) respects)) y)
                          (App (Fst (App (App (App (Ref split-quotient-dependent X Q project s) B) f) respects)) y)))))))))))) 1))
   (OpenFnTyped (car-atom (type:infer (Ref open-uip-descend-fn))))
   (OpenFactorsTyped (car-atom (type:infer (Ref open-uip-factors))))
   (OpenUniqueTyped (car-atom (type:infer (Ref open-uip-unique))))
   (OpenAgreesTyped (car-atom (type:infer (Ref open-uip-agrees-with-split))))
   (CountdownZero (type:normal (App (Fst (Ref uip-descend-countdown left)) zero)))
   (CountdownTwo (type:normal (App (Fst (Ref uip-descend-countdown right)) (succ (succ zero)))))
   (CountdownFactor (let (Normal $T $v)
     (type:normal (App (Fst (Snd (Ref uip-descend-countdown left))) (Pair (succ zero) right))) $v))
   (CountdownAgrees (let (Normal $T $v)
     (type:normal (Ref uip-agrees-countdown left (succ zero))) $v))
   (BranchNonConvertible (type:equal (Pi n Nat (Vec Nat n))
                            (Fst (Ref uip-descend-branching left))
                            (Fst (Ref uip-descend-branching right))))
   (BranchUniqueTyped (car-atom (type:infer (Ref uip-branching-unique))))
   (BranchUniqueAtOne (let (Normal $T $v)
     (type:normal (Ref uip-branching-unique (succ zero))) $v))
   (TopElTwo (let (Normal $T $v) (type:normal (App (Fst (Ref uip-descend-top-el right)) (succ (succ zero)))) $v))
   (AddZeroNotRefl (type:check (fn n (Refl n))
                      (Pi n Nat (Id Nat (Ref add-nat n zero) n))))
   (AddZeroTwo (type:normal (App (Fst (Ref uip-descend-add-zero left)) (succ (succ zero)))))
   (AddZeroFactor (let (Normal $T $v)
     (type:normal (App (Fst (Snd (Ref uip-descend-add-zero left))) (Pair (succ zero) right))) $v))
   (AddZeroUnique (let (Normal $T $v)
     (type:normal (Ref uip-add-zero-unique (succ zero))) $v))
   (WrongProjection
      (type:infer (Ref quotient-dependent-by-uip (Ref Marked Nat) Nat (Ref add-zero-proj)
                       (Ref ordinary-nat-q left) (Ref nat-uip))))
   (WrongProjectionConst
      (type:infer (Ref quotient-dependent-by-uip (Ref Marked Nat) Nat (fn x zero)
                       (Ref ordinary-nat-q left) (Ref nat-uip))))
   (WrongLocalUipType
      (type:infer (Ref quotient-dependent-by-uip (Ref Marked Nat) Nat (Ref erase-tag Nat)
                       (Ref ordinary-nat-q left) (Ref uip-end))))
   (WrongLocalUipForged
      (type:infer (Ref quotient-dependent-by-uip (Ref Marked Nat) Nat (Ref erase-tag Nat)
                       (Ref ordinary-nat-q left) (fn x (fn y (fn p (fn q (Refl p))))))))
   (WrongMissingUip
      (type:check (fn X (fn Q (fn p (fn q (Ref quotient-dependent-by-uip X Q p q)))))
         (Pi X (Sort 0) (Pi Q (Sort 0) (Pi p (Pi x X Q)
            (Pi q (Ref Quotient X Q p) (Ref DependentQuotient X Q p)))))))
   (LostCoordNoDescent (car-atom (type:infer (Ref uip-lost-coord-no-descent))))
   (LostCoordSameFiberOk
      (car-atom (type:check (Refl (Ref countdown (succ zero)))
         (Id (Vec Nat (succ zero))
             (Ref transport Nat (fn k (Vec Nat k)) (succ zero) (succ zero)
                  (Refl (succ zero)) (Ref marked-countdown (Pair (succ zero) left)))
             (Ref marked-countdown (Pair (succ zero) right))))))
   (LostCoordSameFiber
      (type:check (Refl (Ref tagged-vec (Pair (succ zero) left)))
         (Id (Vec Label (succ (succ zero)))
             (Ref transport Nat (fn k (Vec Label (succ k))) (succ zero) (succ zero)
                  (Refl (succ zero)) (Ref tagged-vec (Pair (succ zero) left)))
             (Ref tagged-vec (Pair (succ zero) right))))))
