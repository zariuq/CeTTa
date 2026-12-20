!(import! &self relay_theory)

; The same question can be asked under different assumptions.
(= (set:no-self-members)
   (quote (proves
         (SetInduction (fn z (Implies (In z z) Falsehood))
            (fn x (Assume (All (fn y (Implies (In y x) (Implies (In y y) Falsehood))))
              (fn ih (Assume (In x x) (fn h (Apply (Apply (Specialize ih x) h) h)))))))
         (All (fn x (Implies (In x x) Falsehood))))))

; The edge v→v is the Kuratowski pair {{v},{v,v}}.
(= (set:singleton-term $v) (PairSet $v $v))
(= (set:point-proof $v) (PairIntro $v $v $v (Left (Reflexive $v) (Same $v $v))))
(= (set:loop-claim $v)
   (let* (($vertices (set:singleton-term $v)) ($edge (set:singleton-term $vertices))
          ($edges (set:singleton-term $edge)) ($node (Decorate $vertices $edges $v))
          ($point (set:point-proof $v)) ($link (set:point-proof $edge)))
      (proves (Follow $vertices $edges $v $v $point $point $link) (In $node $node))))

; The local universal class contains itself by positive comprehension.
(= (set:universal-claim)
   (let $u (Collect (fn y (Same y y)))
     (proves (Exhibit $u (fn x (Same x x)) (Reflexive $u)) (In $u $u))))

; Power n belongs to UnivOf n. Nothing assumes a universe of all sets.
(= (hotg:power-claim)
   (quote (proves
       (Generalize (fn n
         (Apply (Specialize (Apply (Specialize ClosedPower (UnivOf n)) (Specialize UniverseClosed n)) n)
                (Specialize UniverseIn n))))
       (All (fn n (In (Power n) (UnivOf n)))))))

; The motive here mentions both the endpoint and the path.
(= (identity:walk)
   (quote (computes
     (J Nat zero (fn y (fn p (Id (Id Nat zero y) p p))) (Refl (Refl zero)) zero (Refl zero))
     (Refl (Refl zero))
     (Id (Id Nat zero zero) (Refl zero) (Refl zero)))))
