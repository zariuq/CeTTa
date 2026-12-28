; A regional choice principle for a two-point quotient. The proposition
; P says that the two generators have the same image. We can decide P
; exactly when we can choose representatives of this quotient.
!(import! &self set-laws (Section Quotient section-by-representatives split-quotient classical-at))
!(import! &self hedberg (Decision Found Excluded DecidableId map-decision retract-decides absurd))
!(import! &self empty (Void))
!(import! &self identity (sym))
!(import! &self direction (Direction Left Right))
!(import! &self vectors (End end))

(: opposite (Definition (Pi p (Id Direction Left Right) Void)
   (fn p (J Direction Left
     (fn d Direction (fn h (Id Direction Left d)
        (IndG Direction (Params) (fn v (Sort 0))
            (Cases (Case Left End) (Case Right Void)) (Indices) d)))
     end Right p))))

(: compare-side (Definition (Ref DecidableId Direction)
   (fn a (IndG Direction (Params)
     (fn x (Pi y Direction (Decision (Id Direction x y))))
     (Cases
       (Case Left (fn b (IndG Direction (Params)
          (fn y (Decision (Id Direction Left y)))
          (Cases (Case Left (Found (Id Direction Left Left) (Refl Left)))
                 (Case Right (Excluded (Id Direction Left Right) (Ref opposite))))
          (Indices) b)))
       (Case Right (fn b (IndG Direction (Params)
          (fn y (Decision (Id Direction Right y)))
          (Cases (Case Left (Excluded (Id Direction Right Left)
                   (fn p (Ref opposite (Ref sym Direction Right Left p)))))
                 (Case Right (Found (Id Direction Right Right) (Refl Right))))
          (Indices) b))))
     (Indices) a))))

; Comparing the selected representatives decides equality downstairs.
(: choice-decides (Definition
   (Pi P (Sort 0) (Pi Q (Sort 0) (Pi q (Pi d Direction Q)
     (Pi encode (Pi p P (Id Q (App q Left) (App q Right)))
       (Pi decode (Pi same (Id Q (App q Left) (App q Right)) P)
          (Pi s (Ref Section Direction Q q) (Decision P)))))))
   (fn P (fn Q (fn q (fn encode (fn decode (fn s
     (Ref map-decision (Id Q (App q Left) (App q Right)) P decode encode
       (Ref retract-decides Direction Q q (Fst s) (Snd s) (Ref compare-side)
            (App q Left) (App q Right)))))))))))

; If the images differ the projection is injective.
(: separate (Definition
   (Pi Q (Sort 0) (Pi q (Pi d Direction Q)
     (Pi no (Pi same (Id Q (App q Left) (App q Right)) Void)
       (Pi a Direction (Pi b Direction
          (Pi p (Id Q (App q a) (App q b)) (Id Direction a b)))))))
   (fn Q (fn q (fn no (fn a
     (IndG Direction (Params)
       (fn x (Pi y Direction (Pi p (Id Q (App q x) (App q y)) (Id Direction x y))))
       (Cases
         (Case Left (fn b (IndG Direction (Params)
            (fn y (Pi p (Id Q (App q Left) (App q y)) (Id Direction Left y)))
            (Cases (Case Left (fn p (Refl Left)))
                   (Case Right (fn p (Ref absurd (Id Direction Left Right) (App no p)))))
            (Indices) b)))
         (Case Right (fn b (IndG Direction (Params)
            (fn y (Pi p (Id Q (App q Right) (App q y)) (Id Direction Right y)))
            (Cases (Case Left (fn p (Ref absurd (Id Direction Right Left)
                      (App no (Ref sym Q (App q Right) (App q Left) p)))))
                   (Case Right (fn p (Refl Right))))
            (Indices) b))))
       (Indices) a)))))))

; Descend a constant representative in the joined case and the
; identity in the separated case. The latter must respect every path.
(: decide-choice (Definition
   (Pi P (Sort 0) (Pi Q (Sort 0) (Pi q (Pi d Direction Q)
     (Pi encode (Pi p P (Id Q (App q Left) (App q Right)))
       (Pi decode (Pi same (Id Q (App q Left) (App q Right)) P)
          (Pi laws (Ref Quotient Direction Q q)
             (Pi test (Decision P) (Ref Section Direction Q q))))))))
   (fn P (fn Q (fn q (fn encode (fn decode (fn laws (fn test
     (IndG Decision (Params P) (fn d (Ref Section Direction Q q))
       (Cases
         (Case Found (fn p
           (Ref section-by-representatives Direction Q q laws (fn x Left)
             (fn x (IndG Direction (Params) (fn y (Id Q (App q Left) (App q y)))
                (Cases (Case Left (Refl (App q Left))) (Case Right (App encode p))) (Indices) x))
             (fn a (fn b (fn h (Refl Left)))))))
         (Case Excluded (fn no
           (Ref section-by-representatives Direction Q q laws (fn x x)
             (fn x (Refl (App q x))) (Ref separate Q q (fn eq (App no (App decode eq))))))))
       (Indices) test))))))))))

; One quotient forgets the direction. Its given section uses Right.
; The construction using the equality decision returns Left.
(: forget (Definition (Pi d Direction End) (fn d end)))
(: one-class (Definition (Ref Quotient Direction End (Ref forget))
   (Ref split-quotient Direction End (Ref forget)
     (Pair (fn e Right)
       (fn e (IndG End (Params) (fn z (Id End end z))
           (Cases (Case end (Refl end))) (Indices) e))))))
(: together (Definition (Ref Section Direction End (Ref forget))
   (Ref decide-choice End End (Ref forget)
      (fn p (Refl end)) (fn eq end) (Ref one-class) (Found End end))))
(: yes (Definition (Decision End)
    (Ref choice-decides End End (Ref forget) (fn p (Refl end)) (fn eq end) (Ref together))))

; The other quotient exchanges the two directions and keeps them distinct.
(: flip-side (Definition (Pi d Direction Direction)
   (fn d (IndG Direction (Params) (fn x Direction)
      (Cases (Case Left Right) (Case Right Left)) (Indices) d))))
(: flip-twice (Definition (Pi d Direction (Id Direction (Ref flip-side (Ref flip-side d)) d))
   (fn d (IndG Direction (Params) (fn x (Id Direction (Ref flip-side (Ref flip-side x)) x))
      (Cases (Case Left (Refl Left)) (Case Right (Refl Right))) (Indices) d))))
(: two-classes (Definition (Ref Quotient Direction Direction (Ref flip-side))
   (Ref split-quotient Direction Direction (Ref flip-side)
     (Pair (Ref flip-side) (Ref flip-twice)))))
(: apart (Definition (Ref Section Direction Direction (Ref flip-side))
   (Ref decide-choice Void Direction (Ref flip-side)
      (fn p (Ref absurd (Id Direction Right Left) p))
      (fn eq (Ref opposite (Ref sym Direction Right Left eq)))
      (Ref two-classes) (Excluded Void (fn p p)))))
(: no (Definition (Decision Void)
   (Ref choice-decides Void Direction (Ref flip-side)
      (fn p (Ref absurd (Id Direction Right Left) p))
      (fn eq (Ref opposite (Ref sym Direction Right Left eq))) (Ref apart))))

!(type:normal (App (Fst (Ref together)) end))
!(type:normal (App (Fst (Ref apart)) Left))
!(type:normal (App (Fst (Ref apart)) Right))
!(let (Normal $T $value) (type:normal (Ref yes)) (car-atom $value))
!(let (Normal $T $value) (type:normal (Ref no)) (car-atom $value))

; This classical step uses only the equality decision for this quotient.
!(type:normal (Ref classical-at Direction (fn d (Id Direction Left d))
     (Ref retract-decides Direction Direction (Ref flip-side)
          (Fst (Ref apart)) (Snd (Ref apart)) (Ref compare-side) Left)
     Left (fn refute (App refute (Refl Left)))))

; Even with the same carrier, the projection cannot be silently changed.
!(car-atom (type:check (Ref apart) (Ref Section Direction Direction (fn x x))))
!(car-atom (type:check (Ref no) (Decision End)))
!(car-atom (type:check (Ref yes) (Decision Void)))
!(car-atom (type:infer (Ref decide-choice End Direction (Ref flip-side)
    (fn p (Refl Right)) (fn h end) (Ref two-classes) (Ref yes))))
