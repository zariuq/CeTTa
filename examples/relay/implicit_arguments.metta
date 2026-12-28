; Applying an identity to a value can determine the type argument.
(: Clock (Inductive 0 (Sort 0) (Constructors (tick Clock) (tock Clock))))
(: id (Definition (Pi A (Sort 0) (Pi x A A)) (fn A (fn x x))))
!(let $t (type:infer (Ref id $A tick)) (Inferred $A $t))
!(type:normal (Ref id tick))
!(type:infer (Ref id Clock))
!(let (Elaborated $T $term) (type:elaborate (Ref id tick))
   (CheckedAgain $T (type:check $term $T)))

; The two types come from different arguments.
(: keep (Definition (Pi A (Sort 0) (Pi B (Sort 0) (Pi x A (Pi y B A))))
    (fn A (fn B (fn x (fn y x))))))
!(let $t (type:infer (Ref keep $A $B tick zero)) (Found $A $B $t))
!(type:normal (Ref keep (Ref id tick) (Ref id zero)))
!(let $t (type:infer (Ref keep $A $A tick zero))
   (Conflict (get-metatype $A) (car-atom $t)))
!(type:infer (Ref id Nat tick))

; A step relation and a predicate are functions on the same carrier.
(: Steps (Definition (Pi S (Sort 0) (Sort 1)) (fn S (Pi x S (Pi y S (Sort 0))))))
(: Kind (Definition (Pi S (Sort 0) (Sort 1)) (fn S (Pi x S (Sort 0)))))
(: can (Definition (Pi S (Sort 0) (Pi R (Ref Steps S) (Pi P (Ref Kind S) (Ref Kind S))))
    (fn S (fn R (fn P (fn x (Sigma y S (Sigma r (App (App R x) y) (App P y)))))))))
(: Tick-tock (Inductive 0 (Pi x Clock (Pi y Clock (Sort 0)))
   (Constructors (forth (Tick-tock tick tock)) (home (Tick-tock tock tick)))))
(: turns (Definition (Ref Steps Clock) (fn x (fn y (Tick-tock x y)))))
(: is-tock (Definition (Ref Kind Clock) (fn x (Id Clock x tock))))
(: witness (Definition (Ref can (Ref turns) (Ref is-tock) tick)
   (Pair tock (Pair forth (Refl tock)))))

!(let $t (type:infer (Ref can $S (Ref turns) (Ref is-tock) tick)) (Carrier $S $t))
; Save the short application with its solved type. A different type
; cannot pass the same check just because the goal is still a sort.
!(let* (((Typed $T) (type:infer (Ref can $S (Ref turns) (Ref is-tock) tick)))
        ($term (quote (Ref can $S (Ref turns) (Ref is-tock) tick))))
   (Replay $term (type:check $term $T)
      (car-atom (type:check (Ref can Nat (Ref turns) (Ref is-tock) tick) $T))))
!(type:normal (Fst (Ref witness)))
!(type:normal (Fst (Snd (Ref witness))))
!(car-atom (type:check (Pair tick (Pair forth (Refl tick)))
          (Ref can (Ref turns) (Ref is-tock) tick)))
