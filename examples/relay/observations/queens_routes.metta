!(import! &self lists (List cons))
!(import! &self occurs (Occurs first-at past-one position-of))
!(import-as! &self occurs hop)
!(import! &self develop (by-family))

(: Board (Inductive 0 (Sort 0)
    (Constructors (nil Board) (cell (Pi q Nat (Pi rest Board Board))))))

; A positive gap rules out equality. No subtraction appears in a judgment.
!(by-family &self (quote (Apart () ((x y : Nat)) (Sort 0)
   ((before-col ((a gap : Nat)) (a (+ a (succ gap))))
    (after-col ((a gap : Nat)) ((+ a (succ gap)) a))))))

!(by-family &self (quote (Clear () ((q d : Nat) (xs Board)) (Sort 0)
   ((no-rows ((q d : Nat)) (q d nil))
    (pass-row ((q d r : Nat) (xs Board)
               (column (Apart q r))
               (up (Apart q (+ r d)))
               (down (Apart (+ q d) r))
               (more (Clear q (succ d) xs)))
              (q d (cell r xs)))))))

; A step names a particular occurrence. Its continuation starts at the
; board made by this step and must end at the requested destination.
!(by-family &self (quote (Route ((cols (List Nat))) ((k Nat) (xs ys : Board)) (Sort 0)
   ((finish ((xs Board)) (zero xs xs))
    (put-row ((k q : Nat) (xs ys : Board)
              (choice (Occurs Nat q cols))
              (guard (Clear q (succ zero) xs))
              (rest (Route cols k (cell q xs) ys)))
             ((succ k) xs ys))))))

; The ordinary pick offers n down to 1. Route also works with repeated
; columns and records their distinct zero-based positions.
(= (columns $n)
   (foldl-atom (range-atom 1 (+ $n 1)) (lists::nil Nat) $xs $q (cons Nat $q $xs)))

; Read the proof in placement order. The ordinary answer is newest first.
(= (positions $n nil $acc) $acc)
(= (positions $n (cell $q $rest) $acc)
   (if (and (> $q 0) (<= $q $n))
     (positions $n $rest (cons-atom (- $n $q) $acc))
     (Outside $q)))

; Offer arithmetic witnesses. The checker recomputes all endpoints,
; including both diagonals, from the board. At a collision Refl witnesses
; equality and fails the required Apart judgment.
(= (gap $x $y)
   (if (< $x $y) (before-col $x (- (- $y $x) 1))
     (if (> $x $y) (after-col $y (- (- $x $y) 1)) (Refl $x))))

(= (walk-row $q $d nil) (no-rows $q $d))
(= (walk-row $q $d (cell $r $xs))
   (pass-row $q $d $r $xs (gap $q $r) (gap $q (+ $r $d)) (gap (+ $q $d) $r)
     (walk-row $q (+ $d 1) $xs)))

(= (choose-col (cons Nat $x $xs) $i)
   (if (== $i 0) $x (choose-col $xs (- $i 1))))

(= (route $cols $start $end $path)
   (if (== $path ()) (finish $cols $start)
     (let* (($i (car-atom $path)) ($is (cdr-atom $path))
            ($q (choose-col $cols $i)))
       (put-row $cols (size-atom $is) $q $start $end
         (hop:path Nat $q $cols $i) (walk-row $q 1 $start)
         (route $cols (cell $q $start) $end $is)))))

(= (judge-route $cols $k $start $end $proof)
   (car-atom (type:check $proof (Route $cols $k $start $end))))

(= (review $n $board)
   (case (positions $n $board ())
     (((Outside $q) (Outside $q))
      ($steps (let* (($choices (columns $n))
                     ($proof (route $choices nil $board $steps)))
                (judge-route $choices $n nil $board $proof))))))
