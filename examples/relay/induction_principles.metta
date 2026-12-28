; A dispatch program, its handwritten target and the same translation
; obtained from the declaration. Inspect the result before evaluating:
; the final numeral alone cannot tell whether we changed all four uses.
!(include "indexed_dispatch.metta")
!(import! &self interface)
!(import! &self principle)
!(import-as! &self mathematics math)
!(bind! &dispatch (math:freeze))
!(bind! &route (interface:translate-one &dispatch &src 5000000))
!(let* (((Translation $key $slots $input (Has $t $T) $article) &route)
        ((Has $hand $expected) &dst))
    (DispatchProof
      (map-atom $slots (Slot $label $role $type) $label)
      (== &route (interface:replay &dispatch &src &route 5000000))
      (verdict (type:equal $T $t $hand))
      (verdict (type:equal $expected $hand $t))
      (type:normal (App (Ann $T $t) (Refl Nat)))))

; A function returns an index and a child at that index. The index
; itself is data. In contrast, both sides of fork are recursive.
(: Trail (Inductive 1 (Pi A (Sort 0) (Pi count Nat (Sort 0)))
  (Constructors
    (begin (Pi A (Sort 0) (Pi x A (Trail A zero))))
    (follow (Pi A (Sort 0) (Pi pair (Sigma i Nat (Trail A i)) (Trail A (succ (Fst pair))))))
    (fork (Pi A (Sort 0) (Pi n Nat (Pi pair (Sigma l (Trail A n) (Trail A (succ n))) (Trail A n)))))
    (chain (Pi A (Sort 0) (Pi f (Pi input Nat (Sigma i Nat (Trail A i))) (Trail A zero)))))))
!(bind! &m (math:freeze))
!(let (Principle Trail $layout (Has $rec $T)) (principle:derive &m Trail 0)
     (Generated $layout (verdict (type:check $rec $T))))

!(bind! &request (quote (Has
  (fn n Nat (IndG Trail (Params Nat) (fn i (fn t Nat))
    (Cases
      (Case begin (fn x x))
      (Case follow (fn pair (fn ih (succ ih))))
      (Case fork (fn i (fn both (fn ih (Snd ih)))))
      (Case chain (fn choose (fn ih (App ih n)))))
    (Indices zero)
    (chain Nat (fn k Nat (Pair zero
      (fork Nat zero (Pair (begin Nat zero)
          (follow Nat (Pair zero (begin Nat k))))))))))
  (Pi n Nat Nat))))
!(let* (($path (interface:translate-one &m &request 5000000))
        ((Translation $key $slots $src (Has $t $T) $article) $path))
    (TrailProof
      (== $path (interface:replay &m &request $path 5000000))
      (type:normal (App (Ann $T $t) (succ (succ zero))))))

; The principle itself also runs. This instance doubles two.
!(let (Principle Nat $layout (Has $term $T)) (principle:derive &m Nat 0)
     (type:normal (App (App (App (App (Ann $T $term)
       (fn n Nat)) zero) (fn k (fn h (succ (succ h))))) (succ (succ zero)))))
