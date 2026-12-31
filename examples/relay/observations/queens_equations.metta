; The same search used in queens.metta. The proofs below quantify
; over a whole search, including boards never supplied to a test.
!(include "../queens.metta")
!(include "../board_stack.metta")
!(import! &self vectors (End end))
!(include "guarded_search.metta")

; A recursive scan, interpreted by the evidence needed to pass it.
; A successful base case has no remaining comparisons. The step
; collects one witness for this row and continues at distance d+1.
(: Passes (Definition
  (Pi test (Pi q Nat (Pi d Nat (Pi r Nat (Sort 0))))
    (Pi q Nat (Pi d Nat (Pi xs Board (Sort 0)))))
  (fn test (fn q (fn d (fn xs
    (App (IndG Board (Params) (fn b (Pi i Nat (Sort 0)))
      (Cases (Case nil (fn i End))
             (Case cell (fn r (fn tail (fn ih (fn i
                (Sigma evidence (App (App (App test q) i) r)
                       (App ih (succ i)))))))))
      (Indices) xs) d)))))))

(: row-test (Definition (Pi q Nat (Pi d Nat (Pi r Nat (Sort 0))))
  (fn q (fn d (fn r
    (Sigma twice (Sigma column (Apart q r) (Apart q (+ r d)))
      (Apart (+ q d) r)))))))

(: scan-row (Definition (Pi q Nat (Pi xs Board (Sort 0)))
   (fn q (fn xs (Ref Passes (Ref row-test) q 1 xs)))))
(: place-row (Definition (Pi q Nat (Pi xs Board Board))
   (fn q (fn xs (cell q xs)))))

; Unlike replaying a sample, this argument works for every board
; and every initial distance. Move one step of the recursive computation
; into the independently declared Clear family.
(: scan-sound (Definition
  (Pi q Nat (Pi xs Board (Pi d Nat
    (Pi h (Ref Passes (Ref row-test) q d xs) (Clear q d xs)))))
  (fn q (fn xs
    (IndG Board (Params)
      (fn b (Pi d Nat (Pi h (Ref Passes (Ref row-test) q d b) (Clear q d b))))
      (Cases
        (Case nil (fn d (fn h (no-rows q d))))
        (Case cell (fn r (fn tail (fn ih (fn d (fn h
          (pass-row q d r tail
            (Fst (Fst (Fst h))) (Snd (Fst (Fst h))) (Snd (Fst h))
            (App (App ih (succ d)) (Snd h))))))))))
      (Indices) xs)))))

(: scan-complete (Definition
  (Pi q Nat (Pi d Nat (Pi xs Board
    (Pi h (Clear q d xs) (Ref Passes (Ref row-test) q d xs)))))
  (fn q (fn d (fn xs (fn h
    (IndG Clear (Params) (fn c (fn i (fn b (fn _ (Ref Passes (Ref row-test) c i b)))))
      (Cases
        (Case no-rows (fn c (fn i end)))
        (Case pass-row (fn c (fn i (fn r (fn tail
          (fn a (fn b (fn z (fn more (fn ih (Pair (Pair (Pair a b) z) ih))))))))))))
      (Indices q d xs) h)))))))

; Instantiate the generic induction with Route. The method receives
; the same column at the guard, placement and recursive hypothesis.
(: search-sound (Definition
  (Pi cols (List Nat) (Pi k Nat (Pi xs Board (Pi ys Board
    (Pi h (Ref Runs Nat Board cols (Ref scan-row) (Ref place-row) k xs ys)
          (Route cols k xs ys))))))
  (fn cols (Ref run-induction Nat Board cols (Ref scan-row) (Ref place-row)
     (fn i (fn a (fn b (Route cols i a b))))
     (fn a (finish cols a))
     (fn i (fn q (fn a (fn b (fn pos (fn ok (fn tail
       (put-row cols i q a b pos (Ref scan-sound q a 1 ok) tail))))))))))))

; Completeness by induction on a placement derivation. The choice
; position is passed unchanged, even if the same column occurs twice.
(: search-complete (Definition
  (Pi cols (List Nat) (Pi k Nat (Pi xs Board (Pi ys Board
    (Pi path (Route cols k xs ys)
       (Ref Runs Nat Board cols (Ref scan-row) (Ref place-row) k xs ys))))))
  (fn cols (fn k (fn xs (fn ys (fn path
    (IndG Route (Params cols)
      (fn i (fn start (fn stop (fn _ (Ref Runs Nat Board cols (Ref scan-row) (Ref place-row) i start stop)))))
      (Cases
        (Case finish (fn start (Refl start)))
        (Case put-row (fn i (fn q (fn start (fn stop (fn slot (fn clear (fn tail (fn ih
          (Pair q (Pair slot (Pair (Ref scan-complete q 1 start clear) ih)))))))))))))
      (Indices k xs ys) path))))))))

; Undo is the ordinary recursive program checked in board_stack.metta.
(: board-sym (Definition (Pi x Board (Pi y Board (Pi e (Id Board x y) (Id Board y x))))
  (fn x (fn y (fn e (J Board x (fn b (fn _ (Id Board b x))) (Refl x) y e))))))

(: route-undo (Definition
  (Pi cols (List Nat) (Pi k Nat (Pi xs Board (Pi ys Board
    (Pi path (Route cols k xs ys) (Id Board (Ref undo k ys) xs))))))
  (fn cols (fn k (fn xs (fn ys (fn path
    (IndG Route (Params cols)
      (fn i (fn start (fn stop (fn _ (Id Board (Ref undo i stop) start)))))
      (Cases
        (Case finish (fn start (Refl start)))
        (Case put-row (fn i (fn q (fn start (fn stop (fn slot (fn clear (fn tail (fn ih
          (J Board (cell q start)
            (fn y (fn e (Id Board (Ref previous y) start)))
            (Refl start) (Ref undo i stop)
            (Ref board-sym (Ref undo i stop) (cell q start) ih))))))))))))
      (Indices k xs ys) path))))))))

; Interpret a failed disjunction as evidence against both arms.
(: neither (Definition
  (Pi left (Pi q Nat (Pi d Nat (Pi r Nat (Sort 0))))
    (Pi right (Pi q Nat (Pi d Nat (Pi r Nat (Sort 0))))
      (Pi q Nat (Pi d Nat (Pi r Nat (Sort 0))))))
  (fn left (fn right (fn q (fn d (fn r
    (Sigma a (App (App (App left q) d) r) (App (App (App right q) d) r)))))))))
(: check-from (Definition
  (Pi test (Pi q Nat (Pi d Nat (Pi r Nat (Sort 0))))
    (Pi d Nat (Pi q Nat (Pi xs Board (Sort 0)))))
  (fn test (fn d (fn q (fn xs (Ref Passes test q d xs)))))))

; q = r-d as an integer test is equivalent to q+d = r, even
; when r < d. Do not truncate a negative diagonal to zero.
(= (test-of $expr)
   (case $expr
     ((((Op ==) Q R)
       (Test (quote (fn q Nat (fn d Nat (fn r Nat (Apart q r)))))))
      (((Op ==) Q ((Op +) R D))
       (Test (quote (fn q Nat (fn d Nat (fn r Nat (Apart q (+ r d))))))))
      (((Op ==) Q ((Op -) R D))
       (Test (quote (fn q Nat (fn d Nat (fn r Nat (Apart (+ q d) r)))))))
      (((Op or) $a $b)
       (case ((test-of $a) (test-of $b))
         ((((Test $left) (Test $right)) (Test (quote (Ref neither $left $right))))
          ($bad Outside))))
      ($other Outside))))

(= (read-scan $rows)
   (case $rows
     ((($base $step)
        (if (== (source-row (D Q) $base) (quote ((Op Clause) ((Op safe) Q D (Op nil)) True)))
           (case (source-row (T R D Q) $step)
             ((((Op Clause) ((Op safe) Q D ((Op cell) R T))
                 ((Op if) $test False ((Op safe) Q ((Op +) D 1) T)))
                  (test-of $test))
              ($bad Outside)))
           Outside))
      ($other Outside))))

(= (extend-board $term)
   (case $term
     ((((Op cell) C B) (Push (quote (fn q Nat (fn xs Board (cell q xs))))))
      (((Op cell) C (Op nil)) (Push (quote (fn q Nat (fn xs Board (cell q nil))))))
      (B (Push (quote (fn q Nat (fn xs Board xs)))))
      ($other Outside))))

(= (search-source $sp)
   (case (read-search $sp place)
     (((LoopBody $menu ((Op $safe) C $d B) $next)
       (case ((read-scan (tel:clauses $sp $safe 3)) (extend-board $next))
         ((((Test $test) (Push $push))
           (if (or (== $d 0) (== $d 1))
             (quote (Search $menu (Ref check-from $test $d) $push)) Outside))
          ($other Outside))))
      ($other Outside))))

; Check the two maps independently against the interpretation of
; the live program. No board, size or trace is supplied as input.
(= (verify-search $source)
   (case $source
     (((Search $menu $guard $push)
       (let* (($sound (type:check
                 (fn n (Ref search-sound (Ref choices n)))
                 (Pi n Nat (Pi k Nat (Pi xs Board (Pi ys Board
                   (Pi run (Ref Runs Nat Board (App $menu n) $guard $push k xs ys)
                     (Route (Ref choices n) k xs ys))))))))
              ($complete (type:check
                 (fn n (Ref search-complete (Ref choices n)))
                 (Pi n Nat (Pi k Nat (Pi xs Board (Pi ys Board
                   (Pi evidence (Route (Ref choices n) k xs ys)
                     (Ref Runs Nat Board (App $menu n) $guard $push k xs ys))))))))
              ($restore (type:check
                 (fn n (fn k (fn xs (fn ys (fn run
                   (Ref route-undo (Ref choices n) k xs ys
                     (Ref search-sound (Ref choices n) k xs ys run)))))))
                 (Pi n Nat (Pi k Nat (Pi xs Board (Pi ys Board
                   (Pi run (Ref Runs Nat Board (App $menu n) $guard $push k xs ys)
                     (Id Board (undo k ys) xs)))))))))
         (AllSizes (Sound (car-atom $sound)) (Complete (car-atom $complete))
                   (Restores (car-atom $restore)))))
      ($other (Outside clauses)))))

; A legal board is built from its tail. It has a specified height,
; every column occurs in the menu, and no new queen shares a column
; or diagonal with an older one. This definition has no search state.
!(by-family &self (quote (Legal ((cols (List Nat))) ((n Nat) (ys Board)) (Sort 0)
  ((blank () (zero nil))
   (grow ((i q : Nat) (xs Board) (earlier (Legal cols i xs))
          (in-range (Occurs Nat q cols)) (ok (Clear q 1 xs)))
         ((succ i) (cell q xs)))))))

; A route starts at a board of arbitrary height. Carry that height
; forward through each step before specializing to the empty board.
!(develop &self (quote (
  (known Nat)
  (total-rows : Nat -> Nat -> Nat)
  (= (total-rows zero $m) $m)
  (= (total-rows (succ $i) $m) (succ (total-rows $i $m)))
  (theorem total-zero (i : Nat)
    (== (total-rows i zero) i) (induction i))
  (theorem total-step (i m : Nat)
    (== (total-rows i (succ m)) (succ (total-rows i m))) (induction i)))))

(: preserve (Definition
  (Pi cols (List Nat) (Pi k Nat (Pi xs Board (Pi ys Board
    (Pi route (Route cols k xs ys)
      (Pi m Nat (Pi initial (Legal cols m xs)
        (Legal cols (Ref total-rows k m) ys))))))))
  (fn cols (fn k (fn xs (fn ys (fn path
    (IndG Route (Params cols)
      (fn i (fn a (fn b (fn _
        (Pi m Nat (Pi start (Legal cols m a) (Legal cols (Ref total-rows i m) b)))))))
      (Cases
        (Case finish (fn a (fn m (fn start start))))
        (Case put-row (fn i (fn q (fn a (fn b (fn slot (fn clear (fn tail (fn ih
          (fn m (fn start
            (J Nat (Ref total-rows i (succ m))
              (fn j (fn eq (Legal cols j b)))
              (App (App ih (succ m)) (grow cols m q a start slot clear))
              (succ (Ref total-rows i m)) (Ref total-step i m))))))))))))))
      (Indices k xs ys) path))))))))

(: route-legal (Definition
  (Pi cols (List Nat) (Pi k Nat (Pi ys Board
    (Pi route (Route cols k nil ys) (Legal cols k ys)))))
  (fn cols (fn k (fn ys (fn path
    (J Nat (Ref total-rows k zero)
      (fn j (fn eq (Legal cols j ys)))
      (Ref preserve cols k nil ys path zero (blank cols))
      k (Ref total-zero k))))))))

; A legal board gives the moves in reverse chronological order.
; Append the newest move at the end of the earlier derivation.
(: append-move (Definition
  (Pi cols (List Nat) (Pi k Nat (Pi xs Board (Pi ys Board
    (Pi route (Route cols k xs ys)
      (Pi q Nat (Pi slot (Occurs Nat q cols) (Pi ok (Clear q 1 ys)
        (Route cols (succ k) xs (cell q ys))))))))))
  (fn cols (fn k (fn xs (fn ys (fn path
    (IndG Route (Params cols)
      (fn i (fn a (fn b (fn _
        (Pi q Nat (Pi slot (Occurs Nat q cols) (Pi ok (Clear q 1 b)
          (Route cols (succ i) a (cell q b)))))))))
      (Cases
        (Case finish (fn a (fn q (fn slot (fn ok
          (put-row cols zero q a (cell q a) slot ok (finish cols (cell q a))))))))
        (Case put-row (fn i (fn r (fn a (fn b (fn pos (fn clear (fn rest (fn ih
          (fn q (fn slot (fn ok
            (put-row cols (succ i) r a (cell q b) pos clear
              (App (App (App ih q) slot) ok)))))))))))))))
      (Indices k xs ys) path))))))))

(: legal-route (Definition
  (Pi cols (List Nat) (Pi k Nat (Pi ys Board
    (Pi legal (Legal cols k ys) (Route cols k nil ys)))))
  (fn cols (fn k (fn ys (fn legal
    (IndG Legal (Params cols) (fn i (fn b (fn _ (Route cols i nil b))))
      (Cases
        (Case blank (finish cols nil))
        (Case grow (fn i (fn q (fn a (fn prior (fn slot (fn ok (fn ih
          (Ref append-move cols i nil a ih q slot ok))))))))))
      (Indices k ys) legal)))))))

; The specification for a square board uses the interval 1..n,
; including the empty interval when n is zero.
(: standard-columns (Definition (Pi n Nat (List Nat))
  (fn n (IndG Nat (Params) (fn k (List Nat))
    (Cases (Case zero (lists::nil Nat))
           (Case succ (fn k (fn before (cons Nat (succ k) before)))))
    (Indices) n))))
(: Solution (Definition (Pi n Nat (Pi ys Board (Sort 0)))
  (fn n (fn ys (Legal (Ref standard-columns n) n ys)))))

(: sound-board (Definition
  (Pi n Nat (Pi ys Board
    (Pi run (Ref Runs Nat Board (Ref choices n) (Ref scan-row) (Ref place-row) n nil ys)
        (Ref Solution n ys))))
  (fn n (IndG Nat (Params)
    (fn w (Pi ys Board
      (Pi run (Ref Runs Nat Board (Ref choices w) (Ref scan-row) (Ref place-row) w nil ys)
        (Ref Solution w ys))))
    (Cases
      (Case zero (fn ys (fn e (J Board nil (fn y (fn p (Ref Solution zero y)))
                       (blank (lists::nil Nat)) ys e))))
      (Case succ (fn i (fn ih (fn ys (fn run
        (Ref route-legal (Ref choices (succ i)) (succ i) ys
          (Ref search-sound (Ref choices (succ i)) (succ i) nil ys run))))))))
    (Indices) n))))

(: complete-board (Definition
  (Pi n Nat (Pi ys Board (Pi legal (Ref Solution n ys)
    (Ref Runs Nat Board (Ref choices n) (Ref scan-row) (Ref place-row) n nil ys))))
  (fn n (IndG Nat (Params)
    (fn w (Pi ys Board (Pi legal (Ref Solution w ys)
      (Ref Runs Nat Board (Ref choices w) (Ref scan-row) (Ref place-row) w nil ys))))
    (Cases
      (Case zero (fn ys (fn legal
        (Ref search-complete (lists::nil Nat) zero nil ys
          (Ref legal-route (lists::nil Nat) zero ys legal)))))
      (Case succ (fn i (fn ih (fn ys (fn legal
        (Ref search-complete (Ref choices (succ i)) (succ i) nil ys
          (Ref legal-route (Ref choices (succ i)) (succ i) ys legal))))))))
    (Indices) n))))

(= (board-theorem $source)
   (case $source
     (((Search $menu $guard $push)
       (let* (($forward (type:check (Ref sound-board)
                 (Pi n Nat (Pi ys Board
                  (Pi run (Ref Runs Nat Board (App $menu n) $guard $push n nil ys)
                       (Ref Solution n ys))))))
              ($back (type:check (Ref complete-board)
                 (Pi n Nat (Pi ys Board (Pi legal (Ref Solution n ys)
                  (Ref Runs Nat Board (App $menu n) $guard $push n nil ys)))))))
         (EveryBoard (Sound (car-atom $forward)) (Complete (car-atom $back)))))
      ($other (Outside clauses)))))

!(board-theorem (search-source &self))

; A logical equivalence consists of a proof in each direction.
; Reaches is the branch judgment at the standard starting state.
(: Iff (Definition (Pi A (Sort 0) (Pi B (Sort 0) (Sort 0)))
     (fn A (fn B (Sigma forward (Pi a A B) (Pi b B A))))))
(: Reaches (Definition (Pi n Nat (Pi ys Board (Sort 0)))
     (fn n (fn ys (Ref Runs Nat Board (Ref choices n) (Ref scan-row) (Ref place-row) n nil ys)))))
