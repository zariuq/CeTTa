; Declare the parameter A, the length index and both constructor types.
(: Vec (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
     (Constructors
       (Nil (Pi A (Sort 0) (Vec A zero)))
       (Cons (Pi A (Sort 0) (Pi n Nat (Pi x A (Pi xs (Vec A n) (Vec A (succ n))))))))))

; Specialize two constructors and leave the unknown suffix for the caller.
; The recursive method is written without annotations. Inspecting $work
; reveals its inferred telescope and the residual call on suffix.
!(let (Specialized $t $work)
      (type:specialize
        (fn suffix (Vec Bool (succ zero))
          (IndG Vec (Params Bool) (fn n Nat (fn xs (Vec Bool n) (Vec Bool n)))
            (Cases (Case Nil (Nil Bool))
                   (Case Cons (fn n (fn x (fn tail (fn rest (Cons Bool n x rest)))))))
            (Indices (succ (succ (succ zero))))
            (Cons Bool (succ (succ zero)) True (Cons Bool (succ zero) False suffix)))))
   (let $last (amb True False)
     (let $input (Cons Bool zero $last (Nil Bool))
       (pair (type:normal (App $work $input)) (App $work $input)))))
