; Continue after the length-changing edit in observations/rotation.metta.
; The original definition is the reference even if the live calls change.
(= (reading (Page ((Proved (Definition $T $p))) complete))
    (Reading (car-atom (type:check $p $T))
             (car-atom (type:check $p
               (Pi x Numbers (Pi y Numbers
                 (Id Nat (len (rotate x y)) (Ref len (Ref join-lists x y)))))))))
!(reading &result)
!(remove-atom &self (= (rotate $l $r) (join-lists $l $l)))
!(add-atom &self (= (rotate $l $r) (join-lists $r $l)))
!(reading &result)
!(add-atom &self unrelated)
!(reading &result)

; Keep the proof, change the endpoint. The rotated and unrotated lists
; happen to have the same size, but this is a different proof request.
!(let (Page ((Proved (Definition $T $p))) complete) &result
   (car-atom (type:check $p
     (Pi x Numbers (Pi y Numbers
       (Id Nat (len (rotate x y)) (Ref len (Ref join-lists y x))))))))

; A definition returning the very same values writes once at each cut.
!(remove-atom &self (= (rotate $l $r) (join-lists $r $l)))
!(add-atom &self (= (rotate $l $r)
    (let $t (add-atom &self visited) (join-lists $r $l))))
!(reading &result)
!(count (reify (match &self visited yes)))
!(measure-cuts &input)
!(count (reify (match &self visited yes)))
