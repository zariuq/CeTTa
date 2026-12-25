; An occurrence can move without becoming a different occurrence
; among equal replies. Equality is supplied for this reply type.
!(import! &self trail)
!(import! &self hedberg (DecidableId Decision Excluded Found))
!(import! &self lists (cons List nil))
!(import! &self occurs (first-at Occurs past-one))

(: rank-before (Definition
   (Pi A (Sort 0) (Pi eq (Ref DecidableId A) (Pi x A
      (Pi xs (List A) (Pi p (Occurs A x xs) Nat)))))
   (fn A (fn eq (fn x (fn xs (fn p (IndG Occurs (Params A)
      (fn v (fn vs (fn path Nat)))
      (Cases (Case first-at (fn v (fn vs zero)))
        (Case past-one (fn v (fn u (fn vs (fn path (fn n
           (IndG Decision (Params (Id A v u)) (fn d Nat)
             (Cases (Case Found (fn yes (succ n))) (Case Excluded (fn no n)))
             (Indices) (App (App eq v) u)))))))))
      (Indices x xs) p))))))))

; Lift matching positions through one preceding entry.
(: later-positions (Definition
   (Pi A (Sort 0) (Pi x A (Pi y A (Pi xs (List A)
     (Pi ps (List (Occurs A x xs)) (List (Occurs A x (cons A y xs))))))))
   (fn A (fn x (fn y (fn xs (fn ps
     (IndG List (Params (Occurs A x xs)) (fn ts (List (Occurs A x (cons A y xs))))
       (Cases
         (Case nil (nil (Occurs A x (cons A y xs))))
         (Case cons (fn p (fn tail (fn rest
           (cons (Occurs A x (cons A y xs)) (past-one A x y xs p) rest))))))
       (Indices) ps))))))))

; A rank-directed scan. On an equal head only a positive rank
; visits the tail; the index in the recursive call decreases there.
(: seek-place (Definition
   (Pi A (Sort 0) (Pi eq (Ref DecidableId A) (Pi x A
      (Pi xs (List A) (Pi n Nat (List (Occurs A x xs)))))))
   (fn A (fn eq (fn x (fn xs
     (IndG List (Params A) (fn ts (Pi n Nat (List (Occurs A x ts))))
       (Cases
         (Case nil (fn n (nil (Occurs A x (nil A)))))
         (Case cons (fn y (fn ys (fn rest
           (IndG Decision (Params (Id A x y)) (fn d (Pi n Nat (List (Occurs A x (cons A y ys)))))
             (Cases
               (Case Found (fn same (fn n
                  (IndG Nat (Params) (fn i (List (Occurs A x (cons A y ys))))
                    (Cases
                      (Case zero (cons (Occurs A x (cons A y ys))
                         (J A x (fn u (fn e (Occurs A x (cons A u ys))))
                             (first-at A x ys) y same)
                         (nil (Occurs A x (cons A y ys)))))
                      (Case succ (fn i (fn earlier (Ref later-positions A x y ys (App rest i))))))
                    (Indices) n))))
               (Case Excluded (fn diff (fn n (Ref later-positions A x y ys (App rest n))))))
             (Indices) (App (App eq x) y)))))))
       (Indices) xs)))))))

; The returned claim fixes both position witnesses and checks they
; have the same rank for this equality decision. A missed candidate
; is not a refutation of membership.
(= (rank:claim $T $eq $v $xs $old $ys $new $i)
   (quote (Has (Refl $i)
             (Id Nat (Ref rank-before $T $eq $v $xs $old)
                     (Ref rank-before $T $eq $v $ys $new)))))
(= (rank:check $m (Has $term $goal))
   (module:query $m (quote (type:check $term $goal))))

(= (rank:locate $m $T $eq $v $xs $old $ys)
   (case (module:query $m (quote (type:normal (Ref rank-before $T $eq $v $xs $old))))
     (((Answers ((Normal Nat $i)))
       (case (module:query $m (quote (type:normal (Ref seek-place $T $eq $v $ys $i))))
         (((Answers ((Normal $t (cons $u $path (nil $a)))))
           (let $claim (rank:claim $T $eq $v $xs $old $ys $path $i)
             (case (rank:check $m $claim)
               (((Answers ((Checked $law))) (quote (Mapped (Give $v $path) $claim)))
                ($bad (Unresolved $bad))))))
          ((Answers ((Normal $t (nil $a)))) (NoCandidate $i))
          ($other (Unresolved $other)))))
      ($other (Unresolved $other)))))

; This interpretation compares occurrences in the receiving
; signature. The old witness must still typecheck there.
(= (rank:transfer $m $session $eq (Used $q $v $old))
   (case (module:query $m (quote (type:infer $old)))
     (((Answers ((Typed (Occurs $T $found $xs))))
        (if (== $v $found)
          (case (trail:menu $m $session $q)
            (((Menu $type $ys)
               (if (== $type $T) (rank:locate $m $T $eq $v $xs $old $ys)
                   ChangedType))
             ($other (Outside menu))))
          ChangedReply))
      ($other (Outside occurrence)))))
(= (rank:move $m $session $eq $event)
   (case (rank:transfer $m $session $eq $event)
      (((Mapped $decision $claim) $decision)
       ($bad $bad))))
