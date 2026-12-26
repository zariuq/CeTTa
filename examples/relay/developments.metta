; Definitions as equations, proofs by the name of the induction. The types
; that are left out, and the proofs, are found and then judged by the
; checker. Accepted is its verdict on the full terms.
!(import! &self develop (develop))

; Arithmetic on Relay's own numbers.
!(develop &self (quote (
  (known Nat zero (succ Nat))
  (plus : Nat -> Nat -> Nat)
  (= (plus zero $n) $n)
  (= (plus (succ $m) $n) (succ (plus $m $n)))
  (theorem plus-zero (m : Nat) (== (plus m zero) m) (induction m))
  (theorem plus-succ (m n : Nat) (== (plus m (succ n)) (succ (plus m n))) (induction m))
  (theorem plus-comm (m n : Nat) (== (plus m n) (plus n m))
    (induction m) (using plus-zero plus-succ))
  (theorem plus-assoc (k m n : Nat)
    (== (plus (plus k m) n) (plus k (plus m n))) (induction k))
  (times : Nat -> Nat -> Nat)
  (= (times zero $n) zero)
  (= (times (succ $m) $n) (plus $n (times $m $n)))
  (theorem times-over-plus (k m n : Nat)
    (== (times (plus k m) n) (plus (times k n) (times m n))) (induction k) (using plus-assoc)))))
!(type:normal (Ref times (succ (succ zero)) (succ (succ (succ zero)))))

; Lists over any type.
!(develop &self (quote (
  (given (A : Type))
  (data (List (T : Type)) nil (cons T (List T)))
  (append : List A -> List A -> List A)
  (= (append nil $ys) $ys)
  (= (append (cons $x $xs) $ys) (cons $x (append $xs $ys)))
  (theorem append-nil (xs : List A) (== (append xs nil) xs) (induction xs))
  (theorem append-assoc (xs ys zs : List A)
    (== (append (append xs ys) zs) (append xs (append ys zs))) (induction xs))
  (turn : List A -> List A)
  (= (turn nil) nil)
  (= (turn (cons $x $xs)) (append (turn $xs) (cons $x nil)))
  (theorem turn-append (xs ys : List A)
    (== (turn (append xs ys)) (append (turn ys) (turn xs))) (induction xs) (using append-nil append-assoc))
  (theorem turn-turn (xs : List A) (== (turn (turn xs)) xs) (induction xs) (using turn-append)))))
; An accepted function runs as it was written, on any data.
!(append (cons apple (cons pear nil)) (cons fig nil))
!(turn (cons 1 (cons 2 (cons 3 nil))))
; Which two lists join to (1 2)?
!(let $h (search (let (cons 1 (cons 2 nil)) (append $a $b) (Join $a $b))) (take $h 3))

; Clients that ask for an operand. Once the operand is a value, running
; the client by name, or by need, is the same as handing it the value.
!(develop &self (quote (
  (given (Q : Type) (R : Q -> Type) (X A : Type))
  (data (Asking (T : Type))
    (return T)
    stop
    (either (Asking T) (Asking T))
    (ask (q : Q) (R q -> Asking T)))
  (then : Asking X -> (X -> Asking A) -> Asking A)
  (= (then (return $x) $f) ($f $x))
  (= (then stop $f) stop)
  (= (then (either $p $q) $f) (either (then $p $f) (then $q $f)))
  (= (then (ask $q $k) $f) (ask $q (\ r (then ($k r) $f))))
  (data Client
    (give A)
    (both Client Client)
    (demand (X -> Client)))
  (supplied : X -> Client -> Asking A)
  (= (supplied $x (give $a)) (return $a))
  (= (supplied $x (both $l $r)) (either (supplied $x $l) (supplied $x $r)))
  (= (supplied $x (demand $k)) (supplied $x ($k $x)))
  (by-name : Asking X -> Client -> Asking A)
  (= (by-name $p (give $a)) (return $a))
  (= (by-name $p (both $l $r)) (either (by-name $p $l) (by-name $p $r)))
  (= (by-name $p (demand $k)) (then $p (\ x (by-name $p ($k x)))))
  (by-need : Asking X -> Client -> Asking A)
  (= (by-need $p (give $a)) (return $a))
  (= (by-need $p (both $l $r)) (either (by-need $p $l) (by-need $p $r)))
  (= (by-need $p (demand $k)) (then $p (\ x (supplied x ($k x)))))
  (theorem name-on-value (x : X) (c : Client)
    (== (by-name (return x) c) (supplied x c)) (induction c))
  (theorem need-on-value (x : X) (c : Client)
    (== (by-need (return x) c) (supplied x c)) (induction c)))))

; An operand that still chooses is no value. The answer says which case is
; open and what would have to be shown: one answer against two.
!(develop &self (quote (
  (known Nat zero (succ Nat))
  (data Bag none (one Nat) (sum Bag Bag))
  (double : Bag -> Bag)
  (= (double none) none)
  (= (double (one $n)) (sum (one $n) (one $n)))
  (= (double (sum $a $b)) (sum (double $a) (double $b)))
  (theorem nothing-changes (b : Bag) (== (double b) b) (induction b)))))
