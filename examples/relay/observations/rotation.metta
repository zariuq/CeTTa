; The program runs on its own. Search reads the same equations.
(: plus (-> Nat Nat Nat))
(= (plus zero $n) $n)
(= (plus (succ $m) $n) (succ (plus $m $n)))

(: Numbers (Inductive 0 (Sort 0)
     (Constructors (Nil Numbers) (Cons (Pi x Nat (Pi tail Numbers Numbers))))))
(: join-lists (-> Numbers Numbers Numbers))
(= (join-lists Nil $ys) $ys)
(= (join-lists (Cons $x $xs) $ys) (Cons $x (join-lists $xs $ys)))

(: len (-> Numbers Nat))
(= (len Nil) 0)
(= (len (Cons $x $xs)) (+ 1 (len $xs)))

(: rotate (-> Numbers Numbers Numbers))
(= (rotate $l $r) (join-lists $r $l))

(= (cuts Nil) (Cut Nil Nil))
(= (cuts (Cons $x $xs)) (Cut Nil (Cons $x $xs)))
(= (cuts (Cons $x $xs))
   (let (Cut $l $r) (cuts $xs) (Cut (Cons $x $l) $r)))
(= (measure-cuts $xs)
   (let (Cut $l $r) (cuts $xs)
     (At (len $l) (len (rotate $l $r)))))

!(import! &self develop (develop auto))
!(bind! &book (develop &self (quote (
  (known Nat)
  (existing plus)
  (theorem plus-zero (m : Nat) (== (plus m zero) m) (induction m))
  (theorem plus-succ (m n : Nat) (== (plus m (succ n)) (succ (plus m n))) (induction m))
  (theorem plus-comm (m n : Nat) (== (plus m n) (plus n m))
    (induction m) (using plus-zero plus-succ))
  (known Numbers)
  (existing join-lists)
  (existing len)
  (existing rotate))) Context))

; Let the search choose which list to induct on.
!(bind! &length-law (quote (theorem len-join (l r : Numbers)
   (== (len (join-lists l r)) (plus (len l) (len r))))))
!(bind! &length (auto &self &book &length-law))
!(take &length 1 1)
!(bind! &lemma
   (let (Page ((Proved (Definition $T $p))) complete) (take &length 4 2000000) $p))
!(let $p &lemma (car-atom (type:check $p
    (Pi l Numbers (Pi r Numbers
      (Id Nat (len (join-lists l r)) (plus (len l) (len r))))))))

; Use the proof itself, together with the declared law of commutativity.
!(bind! &claim (let* (($p &lemma) ($law &length-law))
   (quote (theorem len-rotate (l r : Numbers)
     (== (len (rotate l r)) (len (join-lists l r))) (using (by $law $p) plus-comm)))))
!(bind! &job (auto &self &book &claim))
!(take &job 1 1)
!(bind! &result (take &job 4 3000000))

; Ask about the saved proposition and the current program independently.
(= (review (Page ((Proved (Definition $T $p))) complete))
   (Evidence (car-atom (type:check $p $T))
             (car-atom (type:check $p
                (Pi l Numbers (Pi r Numbers (Id Nat (len (rotate l r)) (len (join-lists l r)))))))))
!(review &result)
!(car-atom (type:infer (Ref len-rotate)))

!(measure-cuts (Cons zero (Cons zero (Cons zero Nil))))

; Keep the caller fixed and change its helper. Only the old judgment survives.
!(remove-atom &self (= (rotate $l $r) (join-lists $r $l)))
!(add-atom &self (= (rotate $l $r) (join-lists $l $l)))
!(review &result)
!(take (auto &self &book &claim) 4 3000000)
!(measure-cuts (Cons zero (Cons zero (Cons zero Nil))))
