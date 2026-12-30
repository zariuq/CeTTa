; Compute a pure score at every cut of a finite list.
; Changing rotate to join the left piece to itself changes the scores.
; Keep the position next to each score so order and multiplicity are visible.

(= (cells $n) (if (== $n 0) Nil (Cons $n (cells (- $n 1)))))
(= (weigh $n) (cost (+ 19 $n)))
(= (cost $n) (if (< $n 2) $n (+ (cost (- $n 1)) (cost (- $n 2)))))

(= (cuts Nil) (Cut Nil Nil))
(= (cuts (Cons $x $xs)) (Cut Nil (Cons $x $xs)))
(= (cuts (Cons $x $xs))
   (let (Cut $l $r) (cuts $xs) (Cut (Cons $x $l) $r)))

(= (join-lists Nil $ys) $ys)
(= (join-lists (Cons $x $xs) $ys) (Cons $x (join-lists $xs $ys)))
(= (len Nil) 0)
(= (len (Cons $x $xs)) (+ 1 (len $xs)))
(= (rotate $l $r) (join-lists $r $l))
(= (measure-cuts $xs)
   (let (Cut $l $r) (cuts $xs)
     (At (len $l) (weigh (len (rotate $l $r))))))

!(measure-cuts (cells 3))
