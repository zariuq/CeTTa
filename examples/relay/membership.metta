!(import! &self set-reading (Membership El elem member the Subsingleton
                            elem-the the-member the-elem the-independent))
!(import! &self vectors (Cons Nil End end))
!(import! &self vector-index (Below Fin at-vector))
!(import! &self empty (Void))
!(import! &self identity (cong sym trans))

; A finite ordinal is the set of its predecessors. The element type
; also serves as a valid index in a vector of that length.
(: InOrd (Definition (Ref Membership Nat)
   (fn x (fn n (Ref Below n x)))))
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
(: ordinal-back (Definition
   (Pi n Nat (Pi i (Ref Fin n) (Pi q (Ref Below n (Fst i))
      (Id (Ref Fin n) (Ref the Nat (Ref InOrd) n (Ref elem Nat (Ref InOrd) n i) q) i))))
   (fn n (fn i (fn q
      (Ref the-elem Nat (Ref InOrd) n i (Ref unique-below n (Fst i)) q))))))

!(type:normal (Ref elem Nat (Ref InOrd) 3 (Pair 2 end)))
!(type:normal (Ref member Nat (Ref InOrd) 3 (Pair 2 end)))
!(let (Normal $T $term) (type:normal (Ref elem-the Nat (Ref InOrd) 3 2 end)) $term)
!(let (Normal $T $term)
     (type:normal (Ref the-independent Nat (Ref InOrd) 3 2 (Ref unique-below 3 2) end end))
   $term)
!(let (Normal $T $term) (type:normal (Ref ordinal-back 3 (Pair 2 end) end)) $term)
!(type:infer (Ref the Nat (Ref InOrd) 3 3 end))

!(type:normal (Ref at-vector Nat 3
   (Cons Nat 2 7 (Cons 1 5 (Cons 0 3 Nil)))
   (Ref the Nat (Ref InOrd) 3 2 end)))
!(car-atom (type:equal (Ref Fin 3) (Ref the Nat (Ref InOrd) 3 2 end) (Pair 2 end)))

; Two observations can identify the same ordinal position without
; identifying the evidence. Transport along an alleged path between
; the labelled elements would give an inhabitant of Void.
(: Label (Inductive 0 (Sort 0) (Constructors (left Label) (right Label))))
(: Recorded (Definition (Ref Membership Nat)
   (fn i (fn n (Sigma evidence (Ref Below n i) Label)))))
(: RecordAt (Definition (Sort 1) (Ref El Nat (Ref Recorded) (succ zero))))
(: first (Definition (Ref RecordAt)
   (Ref the Nat (Ref Recorded) (succ zero) zero (Pair end left))))
(: second (Definition (Ref RecordAt)
   (Ref the Nat (Ref Recorded) (succ zero) zero (Pair end right))))
(: only-left (Definition (Pi a (Ref RecordAt) (Sort 0))
   (fn a (IndG Label (Params) (fn tag (Sort 0))
      (Cases (Case left End) (Case right Void)) (Indices) (Snd (Snd a))))))
(: distinguish (Definition
   (Pi p (Id (Ref RecordAt) (Ref first) (Ref second)) Void)
   (fn p (J (Ref RecordAt) (Ref first)
      (fn x (Ref RecordAt) (fn e (Id (Ref RecordAt) (Ref first) x) (Ref only-left x)))
      end (Ref second) p))))
!(type:equal Nat (Ref elem Nat (Ref Recorded) 1 (Ref first))
                 (Ref elem Nat (Ref Recorded) 1 (Ref second)))
!(type:equal (Ref RecordAt) (Ref first) (Ref second))
!(car-atom (type:infer (Ref distinguish)))
!(type:check (Refl (Ref first)) (Id (Ref RecordAt) (Ref first) (Ref second)))

!(import! &self set-laws (Section Quotient Descent Respects split-quotient
                          Squash squash-by-quotient Decides classical-at))
!(import! &self hedberg (Decision Found Excluded))

; Choose a representative for every position. The two sections keep
; different labels. A function constant on each fibre descends either way.
(: Marked (Definition (Pi P (Sort 0) (Sort 0))
   (fn P (Sigma p P Label))))
(: erase-tag (Definition (Pi P (Sort 0) (Pi x (Ref Marked P) P))
   (fn P (fn x (Fst x)))))
(: pick (Definition
   (Pi P (Sort 0) (Pi t Label (Ref Section (Ref Marked P) P (Ref erase-tag P))))
   (fn P (fn t (Pair (fn p (Pair p t)) (fn p (Refl p)))))))
(: forget (Definition
   (Pi P (Sort 0) (Pi t Label (Ref Quotient (Ref Marked P) P (Ref erase-tag P))))
   (fn P (fn t (Ref split-quotient (Ref Marked P) P (Ref erase-tag P) (Ref pick P t))))))
(: descend-position (Definition
   (Pi n Nat (Pi t Label (Ref Descent (Ref Marked (Ref Fin n)) (Ref Fin n)
      (Ref erase-tag (Ref Fin n)) Nat (fn x (Fst (Fst x))))))
   (fn n (fn t
     (App (App (App (Ref forget (Ref Fin n) t) Nat)
          (fn x (Fst (Fst x))))
        (fn x (fn y (fn path (Ref cong (Ref Fin n) Nat (fn i (Fst i))
                                  (Fst x) (Fst y) path)))))))))
(: at-position (Definition
   (Pi n Nat (Pi t Label (Pi p (Ref Fin n) Nat)))
   (fn n (fn t (Fst (Ref descend-position n t))))))
(: independent-position (Definition
   (Pi n Nat (Pi i (Ref Fin n)
      (Id Nat (Ref at-position n left i) (Ref at-position n right i))))
   (fn n (App (App (Snd (Snd (Ref descend-position n left))) (Ref at-position n right))
              (Fst (Snd (Ref descend-position n right)))))))
(: hidden-edge (Definition
   (Pi n Nat (Pi i Nat (Pi t Label
      (Ref Squash (Ref Marked (Ref Below n i)) (Ref Below n i) (Ref erase-tag (Ref Below n i))))))
   (fn n (fn i (fn t
      (Ref squash-by-quotient (Ref Marked (Ref Below n i)) (Ref Below n i)
           (Ref erase-tag (Ref Below n i)) (Ref unique-below n i)
           (Ref forget (Ref Below n i) t)))))))
(: tags-apart (Definition (Pi p (Id Label left right) Void)
   (fn p (J Label left (fn x Label (fn h (Id Label left x)
     (IndG Label (Params) (fn l (Sort 0)) (Cases (Case left End) (Case right Void)) (Indices) x)))
     end right p))))
(: tag-does-not-descend (Definition
   (Pi P (Sort 0) (Pi p P (Pi law
     (Ref Respects (Ref Marked P) P (Ref erase-tag P) Label (fn x (Snd x))) Void)))
   (fn P (fn p (fn law (Ref tags-apart
       (App (App (App law (Pair p left)) (Pair p right)) (Refl p))))))))
!(type:normal (App (Fst (Ref pick Nat left)) 2))
!(type:normal (App (Fst (Ref pick Nat right)) 2))
!(type:normal (Ref at-position 3 left (Pair 2 end)))
!(type:normal (Ref at-position 3 right (Pair 2 end)))
!(let (Normal $T $value) (type:normal (Ref independent-position 3 (Pair 2 end))) $value)
!(car-atom (type:infer (Ref tag-does-not-descend)))
!(type:normal (App (Fst (App (App (App (Snd (Ref hidden-edge 3 2 right)) End)
            (Ref unique-end)) (fn x (Fst x)))) end))
!(type:check (fn x (fn y (fn equal (Refl (Snd x)))))
     (Ref Respects (Ref Marked End) End (Ref erase-tag End) Label (fn x (Snd x))))

; A decision for each edge of this finite ordinal suffices to eliminate
; double negation at that edge.
(: below-decision (Definition
   (Pi n Nat (Ref Decides Nat (Ref Below n)))
   (fn n (IndG Nat (Params) (fn k (Ref Decides Nat (Ref Below k)))
     (Cases (Case zero (fn i (Excluded Void (fn p p))))
            (Case succ (fn m (fn step (fn i
              (IndG Nat (Params) (fn j (Decision (Ref Below (succ m) j)))
                (Cases (Case zero (Found End end)) (Case succ (fn j (fn ih (App step j)))))
                (Indices) i))))))
     (Indices) n))))
!(type:normal (Ref classical-at Nat (Ref Below 3) (Ref below-decision 3) 2
                   (fn no (App no end))))
!(type:infer (Ref classical-at Nat (Ref Below 3) (Ref below-decision 3) 3
                  (fn no (App no end))))

; A projection can forget a label without losing a returned occurrence.
!(count (collapse (amb (Ref at-position 3 left (Pair 2 end))
                       (Ref at-position 3 right (Pair 2 end)))))
!(type:check (fn p (fn q (Refl p))) (Ref Subsingleton Label))
!(type:check (Pair (fn y (Pair zero left)) (fn y (Refl y)))
    (Ref Section (Ref Marked Nat) Nat (Ref erase-tag Nat)))
!(type:infer (Ref classical-at Nat (Ref Below 4) (Ref below-decision 3) 2
                   (fn no (App no end))))
