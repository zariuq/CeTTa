; Choose subsets of positions. Equal entries still have separate positions.
(: Numbers (Inductive 0 (Sort 0)
     (Constructors (Nil Numbers) (Cons (Pi x Nat (Pi tail Numbers Numbers))))))
(: len (-> Numbers Nat))
(= (len Nil) 0)
(= (len (Cons $x $xs)) (+ 1 (len $xs)))

(: subsets (-> Numbers Nat))
(= (subsets Nil) 1)
(= (subsets (Cons $x $xs)) (* 2 (subsets $xs)))

(: power (-> Nat Nat))
(= (power zero) 1)
(= (power (succ $k)) (* 2 (power $k)))

!(include "retained_score.metta")
!(bind! &book (develop &self (quote (
  (known Nat) (known Numbers) (existing len)
  (existing power) (existing subsets))) Context))
!(bind! &goal (quote (theorem count-by-length (xs : Numbers)
  (== (subsets xs) (power (len xs))))))
