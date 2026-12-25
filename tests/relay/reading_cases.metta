!(import! &self set)
!(import! &self set (hotg:power-claim))
!(import-as! &self set-reading reading)
(= (reading:requests)
    ((hotg:power-claim)
     (set:no-self-members)
     (quote (proves
       (Generalize (fn x (Assume (In x (UnivOf x)) (fn h
          (Generalize (fn y (Assume (In y x) (fn k h))))))))
       (All (fn x (Implies (In x (UnivOf x)) (All (fn y (Implies (In y x) (In x (UnivOf x))))))))))
     (quote (proves
       (Generalize (fn n
         (Apply (Specialize (Apply (Specialize ClosedUnion (UnivOf n)) (Specialize UniverseClosed n)) n)
                (Specialize UniverseIn n))))
       (All (fn n (In (Union n) (UnivOf n))))))))
(= (reading:goals)
    (map-atom (reading:requests) $q
       (reading:question (reading:present $q 5000))))
