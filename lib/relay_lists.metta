; The elements are parameters, not a closed enumeration.
(: List
  (Inductive
    1
    (Pi A (Sort 0) (Sort 0))
    (Constructors
      (nil (Pi A (Sort 0) (List A)))
      (cons (Pi A (Sort 0) (Pi x A (Pi t (List A) (List A))))))))
(: (Levels List) (FromParameter 0))

(: append
  (Definition
    (Pi A (Sort 0) (Pi left (List A) (Pi right (List A) (List A))))
    (fn A (fn left (fn right
      (IndG List (Params A)
        (fn zs (List A) (List A))
        (Cases (Case nil right) (Case cons (fn x (fn tail (fn ih (cons A x ih))))))
        (Indices)
        left))))))

!(import! &self identity (cong sym trans))

; The recursive hypothesis lifts through the constructor.
(: append-nil
  (Definition
    (Pi A (Sort 0) (Pi xs (List A) (Id (List A) (Ref append A xs (nil A)) xs)))
    (fn A (fn xs
      (IndG List (Params A)
        (fn zs (List A) (Id (List A) (Ref append A zs (nil A)) zs))
        (Cases
          (Case nil (Refl (nil A)))
          (Case cons
            (fn x (fn tail (fn ih
              (Ref cong
                (List A)
                (List A)
                (fn rest (cons A x rest))
                (Ref append A tail (nil A))
                tail
                ih))))))
        (Indices)
        xs)))))

(: assoc
  (Definition
    (Pi A (Sort 0) (Pi xs (List A) (Pi ys (List A) (Pi ws (List A)
      (Id
        (List A)
        (Ref append A (Ref append A xs ys) ws)
        (Ref append A xs (Ref append A ys ws)))))))
    (fn A (fn xs (fn ys (fn ws
      (IndG List (Params A)
        (fn zs (List A)
          (Id
            (List A)
            (Ref append A (Ref append A zs ys) ws)
            (Ref append A zs (Ref append A ys ws))))
        (Cases
          (Case nil (Refl (Ref append A ys ws)))
          (Case cons
            (fn x (fn tail (fn ih
              (Ref cong
                (List A)
                (List A)
                (fn rest (cons A x rest))
                (Ref append A (Ref append A tail ys) ws)
                (Ref append A tail (Ref append A ys ws))
                ih))))))
        (Indices)
        xs)))))))

; Compare the two algorithms at the very same list type.
(: plain
  (Definition
    (Pi A (Sort 0) (Pi xs (List A) (List A)))
    (fn A (fn xs
      (IndG List (Params A)
        (fn zs (List A) (List A))
        (Cases
          (Case nil (nil A))
          (Case cons (fn x (fn tail (fn ih (Ref append A ih (cons A x (nil A))))))))
        (Indices)
        xs)))))

(: onto
  (Definition
    (Pi A (Sort 0) (Pi xs (List A) (Pi acc (List A) (List A))))
    (fn A (fn xs
      (IndG List (Params A)
        (fn zs (List A) (Pi acc (List A) (List A)))
        (Cases
          (Case nil (fn acc acc))
          (Case cons (fn x (fn tail (fn ih (fn acc (App ih (cons A x acc))))))))
        (Indices)
        xs)))))

; Induct before fixing the accumulator. The step uses the
; hypothesis at a longer accumulator and associativity in reverse.
(: onto-append
  (Definition
    (Pi A (Sort 0) (Pi xs (List A) (Pi acc (List A)
      (Id (List A) (Ref onto A xs acc) (Ref append A (Ref plain A xs) acc)))))
    (fn A (fn xs
      (IndG List (Params A)
        (fn zs (List A)
          (Pi acc (List A)
            (Id (List A) (Ref onto A zs acc) (Ref append A (Ref plain A zs) acc))))
        (Cases
          (Case nil (fn acc (Refl acc)))
          (Case cons
            (fn x (fn tail (fn ih (fn acc
              (Ref trans
                (List A)
                (Ref onto A tail (cons A x acc))
                (Ref append A (Ref plain A tail) (cons A x acc))
                (Ref append A (Ref append A (Ref plain A tail) (cons A x (nil A))) acc)
                (App ih (cons A x acc))
                (Ref sym
                  (List A)
                  (Ref append A (Ref append A (Ref plain A tail) (cons A x (nil A))) acc)
                  (Ref append A (Ref plain A tail) (cons A x acc))
                  (Ref assoc A (Ref plain A tail) (cons A x (nil A)) acc)))))))))
        (Indices)
        xs)))))

; At the empty accumulator, right identity finishes the proof.
(: reversals-agree
  (Definition
    (Pi A (Sort 0) (Pi xs (List A) (Id (List A) (Ref onto A xs (nil A)) (Ref plain A xs))))
    (fn A (fn xs
      (Ref trans
        (List A)
        (Ref onto A xs (nil A))
        (Ref append A (Ref plain A xs) (nil A))
        (Ref plain A xs)
        (Ref onto-append A xs (nil A))
        (Ref append-nil A (Ref plain A xs)))))))
