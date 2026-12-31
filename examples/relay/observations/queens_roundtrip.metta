; Preserve the entire route, including the particular choice of a
; repeated column and every separation witness. No proof irrelevance.
!(include "queens_equations.metta")
!(import! &self identity (cong cong2))

(: checked-again (Definition
  (Pi q Nat (Pi d Nat (Pi xs Board (Pi p (Clear q d xs) (Clear q d xs)))))
  (fn q (fn d (fn xs (fn p (Ref scan-sound q xs d (Ref scan-complete q d xs p))))))))

(: clear-back (Definition
  (Pi q Nat (Pi d Nat (Pi xs Board (Pi p (Clear q d xs)
    (Id (Clear q d xs) (Ref checked-again q d xs p) p)))))
  (fn q (fn d (fn xs (fn p
    (IndG Clear (Params) (fn c (fn i (fn b (fn h
      (Id (Clear c i b) (Ref checked-again c i b h) h)))))
      (Cases
        (Case no-rows (fn c (fn i (Refl (no-rows c i)))))
        (Case pass-row (fn c (fn i (fn r (fn tail
          (fn a (fn b (fn z (fn more (fn ih
            (Ref cong (Clear c (succ i) tail) (Clear c i (cell r tail))
              (fn next (pass-row c i r tail a b z next))
              (Ref checked-again c (succ i) tail more) more ih))))))))))))
      (Indices q d xs) p)))))))

(: route-again (Definition
  (Pi cols (List Nat) (Pi k Nat (Pi xs Board (Pi ys Board
    (Pi path (Route cols k xs ys) (Route cols k xs ys))))))
  (fn cols (fn k (fn xs (fn ys (fn path
    (Ref search-sound cols k xs ys (Ref search-complete cols k xs ys path)))))))))

(: route-back (Definition
  (Pi cols (List Nat) (Pi k Nat (Pi xs Board (Pi ys Board
    (Pi path (Route cols k xs ys)
       (Id (Route cols k xs ys) (Ref route-again cols k xs ys path) path))))))
  (fn cols (fn k (fn xs (fn ys (fn path
    (IndG Route (Params cols)
      (fn i (fn start (fn stop (fn p
        (Id (Route cols i start stop) (Ref route-again cols i start stop p) p)))))
      (Cases
        (Case finish (fn start (Refl (finish cols start))))
        (Case put-row (fn i (fn q (fn a (fn b (fn pos (fn guard (fn tail (fn ih
          (Ref cong2 (Clear q 1 a) (Route cols i (cell q a) b)
             (Route cols (succ i) a b)
             (fn g (fn rest (put-row cols i q a b pos g rest)))
             (Ref checked-again q 1 a guard) guard
             (Ref route-again cols i (cell q a) b tail) tail
             (Ref clear-back q 1 a guard) ih)))))))))))
      (Indices k xs ys) path))))))))


; In the other direction the base case of a successful scan has
; type End. Its sole constructor suffices by elimination.
(: tested-again (Definition
  (Pi q Nat (Pi d Nat (Pi xs Board (Pi p (Ref Passes (Ref row-test) q d xs)
    (Ref Passes (Ref row-test) q d xs)))))
  (fn q (fn d (fn xs (fn p (Ref scan-complete q d xs (Ref scan-sound q xs d p))))))))

(: scan-back (Definition
  (Pi q Nat (Pi xs Board (Pi d Nat (Pi h (Ref Passes (Ref row-test) q d xs)
    (Id (Ref Passes (Ref row-test) q d xs) (Ref tested-again q d xs h) h)))))
  (fn q (fn xs
    (IndG Board (Params)
      (fn b (Pi d Nat (Pi h (Ref Passes (Ref row-test) q d b)
        (Id (Ref Passes (Ref row-test) q d b) (Ref tested-again q d b h) h))))
      (Cases
        (Case nil (fn d (fn h
          (IndG End (Params) (fn e (Id End end e))
            (Cases (Case end (Refl end))) (Indices) h))))
        (Case cell (fn r (fn tail (fn ih (fn d (fn h
          (Ref cong (Ref Passes (Ref row-test) q (succ d) tail)
            (Ref Passes (Ref row-test) q d (cell r tail))
            (fn next (Pair (Fst h) next))
            (Ref tested-again q (succ d) tail (Snd h)) (Snd h)
            (App (App ih (succ d)) (Snd h))))))))))
      (Indices) xs)))))

(: Run (Definition
  (Pi cols (List Nat) (Pi k Nat (Pi xs Board (Pi ys Board (Sort 0)))))
  (fn cols (fn k (fn xs (fn ys (Ref Runs Nat Board cols (Ref scan-row) (Ref place-row) k xs ys)))))))

(: run-again (Definition
  (Pi cols (List Nat) (Pi k Nat (Pi xs Board (Pi ys Board
    (Pi h (Ref Run cols k xs ys) (Ref Run cols k xs ys))))))
  (fn cols (fn k (fn xs (fn ys (fn h
    (Ref search-complete cols k xs ys (Ref search-sound cols k xs ys h)))))))))

; At zero remaining rows the execution is an identity path. Induct
; on the varying endpoint by J. No uniqueness of paths is assumed.
(: run-back (Definition
  (Pi cols (List Nat) (Pi k Nat (Pi xs Board (Pi ys Board
    (Pi h (Ref Run cols k xs ys)
       (Id (Ref Run cols k xs ys) (Ref run-again cols k xs ys h) h))))))
  (fn cols (fn k
    (IndG Nat (Params) (fn i (Pi a Board (Pi b Board
      (Pi h (Ref Run cols i a b)
        (Id (Ref Run cols i a b) (Ref run-again cols i a b h) h)))))
      (Cases
        (Case zero (fn a (fn b (fn h
          (J Board a (fn y (fn p (Id (Id Board a y) (Ref run-again cols zero a y p) p)))
             (Refl (Refl a)) b h)))))
        (Case succ (fn i (fn ih (fn a (fn b (fn h
          (Ref cong2 (Ref scan-row (Fst h) a) (Ref Run cols i (cell (Fst h) a) b)
            (Ref Run cols (succ i) a b)
            (fn g (fn rest (Pair (Fst h) (Pair (Fst (Snd h)) (Pair g rest)))))
            (Ref tested-again (Fst h) 1 a (Fst (Snd (Snd h)))) (Fst (Snd (Snd h)))
            (Ref run-again cols i (cell (Fst h) a) b (Snd (Snd (Snd h)))) (Snd (Snd (Snd h)))
            (Ref scan-back (Fst h) a 1 (Fst (Snd (Snd h))))
            (App (App (App ih (cell (Fst h) a)) b) (Snd (Snd (Snd h))))))))))))
      (Indices) k)))))


; Give clients both directions and the laws, at the same actual types.
(: Correspondence (Definition (Pi A (Sort 0) (Pi B (Sort 0) (Sort 0)))
  (fn A (fn B
    (Sigma forward (Pi a A B)
      (Sigma backward (Pi b B A)
        (Sigma left (Pi a A (Id A (App backward (App forward a)) a))
                    (Pi b B (Id B (App forward (App backward b)) b)))))))))

(: equivalent (Definition
  (Pi cols (List Nat) (Pi k Nat (Pi xs Board (Pi ys Board
    (Ref Correspondence (Ref Run cols k xs ys) (Route cols k xs ys))))))
  (fn cols (fn k (fn xs (fn ys
    (Pair (Ref search-sound cols k xs ys)
      (Pair (Ref search-complete cols k xs ys)
        (Pair (Ref run-back cols k xs ys) (Ref route-back cols k xs ys))))))))))

(= (roundtrip $source)
   (case $source
     (((Search $menu $guard $push)
       (car-atom (type:check
         (fn n (Ref equivalent (Ref choices n)))
         (Pi n Nat (Pi k Nat (Pi xs Board (Pi ys Board
           (Ref Correspondence
             (Ref Runs Nat Board (App $menu n) $guard $push k xs ys)
             (Route (Ref choices n) k xs ys)))))))))
      ($other (Outside clauses)))))
!(roundtrip (search-source &self))

; Two offers of 1, same destination. The recovered positions differ.
!(bind! &cols2 (cons Nat 1 (cons Nat 1 (lists::nil Nat))))
(= (round-at $cols $slot)
   (let* (($path (route $cols nil (cell 1 nil) (cons-atom $slot ())))
          ($back (quote (Ref route-again $cols 1 nil (cell 1 nil) $path)))
          ((Normal $_ (put-row $_a $_b $q $_c $_d $at $_e $_f)) (type:normal $back)))
     (type:normal (Ref position-of Nat $q $cols $at))))
!(round-at &cols2 0)
!(round-at &cols2 1)
