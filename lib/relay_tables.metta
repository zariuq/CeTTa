!(import! &self lists (cons List nil))
!(import! &self identity (cong trans))

; A closed lookup has a default answer and a list of exceptions.
; The first matching row wins. Neither a search failure nor a missing
; observation is a default unless the author explicitly encodes it.
(: Match (Inductive 0 (Sort 0) (Constructors (hit Match) (miss Match))))

(: Entries (Definition
  (Pi K (Sort 0) (Pi V (Sort 0) (Sort 0)))
  (fn K (fn V (List (Sigma key K V))))))

(: Table (Definition
  (Pi K (Sort 0) (Pi V (Sort 0) (Sort 0)))
  (fn K (fn V (Sigma fallback V (Ref Entries K V))))))

(: select-row (Definition
  (Pi V (Sort 0) (Pi test Match (Pi yes V (Pi no V V))))
  (fn V (fn test (fn yes (fn no
    (IndG Match (Params) (fn m V)
      (Cases (Case hit yes) (Case miss no)) (Indices) test)))))))

(: lookup (Definition
  (Pi K (Sort 0) (Pi V (Sort 0) (Pi match (Pi a K (Pi b K Match))
    (Pi table (Ref Table K V) (Pi x K V)))))
  (fn K (fn V (fn match (fn table (fn x
    (IndG List (Params (Sigma key K V)) (fn rows V)
      (Cases (Case nil (Fst table))
             (Case cons (fn row (fn tail (fn rest
               (Ref select-row V (App (App match x) (Fst row)) (Snd row) rest))))))
      (Indices) (Snd table)))))))))

(: map-table (Definition
  (Pi K (Sort 0) (Pi V (Sort 0) (Pi W (Sort 0)
    (Pi f (Pi v V W) (Pi table (Ref Table K V) (Ref Table K W))))))
  (fn K (fn V (fn W (fn f (fn table
    (Pair (App f (Fst table))
      (IndG List (Params (Sigma key K V)) (fn rows (Ref Entries K W))
        (Cases (Case nil (nil (Sigma key K W)))
               (Case cons (fn row (fn tail (fn rest
                 (cons (Sigma key K W) (Pair (Fst row) (App f (Snd row))) rest))))))
        (Indices) (Snd table))))))))))

(: select-naturality (Definition
  (Pi V (Sort 0) (Pi W (Sort 0) (Pi f (Pi v V W) (Pi test Match (Pi a V (Pi b V
    (Id W (Ref select-row W test (App f a) (App f b))
          (App f (Ref select-row V test a b)))))))))
  (fn V (fn W (fn f (fn test (fn a (fn b
    (IndG Match (Params) (fn m
      (Id W (Ref select-row W m (App f a) (App f b)) (App f (Ref select-row V m a b))))
      (Cases (Case hit (Refl (App f a))) (Case miss (Refl (App f b))))
      (Indices) test)))))))))

(: select-step (Definition
  (Pi V (Sort 0) (Pi W (Sort 0) (Pi f (Pi v V W) (Pi test Match (Pi a V
    (Pi b V (Pi u W (Pi rest (Id W u (App f b))
      (Id W (Ref select-row W test (App f a) u) (App f (Ref select-row V test a b)))))))))))
  (fn V (fn W (fn f (fn test (fn a (fn b (fn u (fn rest
    (Ref trans W (Ref select-row W test (App f a) u)
      (Ref select-row W test (App f a) (App f b))
      (App f (Ref select-row V test a b))
      (Ref cong W W (fn t (Ref select-row W test (App f a) t)) u (App f b) rest)
      (Ref select-naturality V W f test a b))))))))))))

; For all input keys, predicates and transformations. No uniqueness
; of a row or decidable equality of keys is required.
(: map-lookup (Definition
  (Pi K (Sort 0) (Pi V (Sort 0) (Pi W (Sort 0) (Pi f (Pi v V W)
    (Pi match (Pi a K (Pi b K Match)) (Pi table (Ref Table K V) (Pi x K
      (Id W (Ref lookup K W match (Ref map-table K V W f table) x)
            (App f (Ref lookup K V match table x))))))))))
  (fn K (fn V (fn W (fn f (fn match (fn table (fn x
    (IndG List (Params (Sigma key K V))
      (fn rows (Id W
          (Ref lookup K W match (Ref map-table K V W f (Pair (Fst table) rows)) x)
          (App f (Ref lookup K V match (Pair (Fst table) rows) x))))
      (Cases (Case nil (Refl (App f (Fst table))))
        (Case cons (fn row (fn tail (fn rest
          (Ref select-step V W f (App (App match x) (Fst row)) (Snd row)
            (Ref lookup K V match (Pair (Fst table) tail) x)
            (Ref lookup K W match (Ref map-table K V W f (Pair (Fst table) tail)) x)
            rest))))))
      (Indices) (Snd table)))))))))))
