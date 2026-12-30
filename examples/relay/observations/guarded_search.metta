; A guarded search over an ordered menu. Names remain scoped in
; the input clauses. The choice type, state type, admission family
; and state update are parameters of the mathematical reading.
!(import! &self lists (List cons))
!(import! &self occurs (Occurs first-at past-one position-of))
!(import! &self family-equations (tel:clauses))

; A successful step records the exact offer and its guard evidence.
; At zero the result must be the current state.
(: Runs (Definition
  (Pi A (Sort 0) (Pi S (Sort 0) (Pi cols (List A)
    (Pi guard (Pi q A (Pi xs S (Sort 0)))
      (Pi push (Pi q A (Pi xs S S))
        (Pi k Nat (Pi xs S (Pi ys S (Sort 0)))))))))
  (fn A (fn S (fn cols (fn guard (fn push (fn k
    (IndG Nat (Params) (fn i (Pi xs S (Pi ys S (Sort 0))))
      (Cases
        (Case zero (fn xs (fn ys (Id S xs ys))))
        (Case succ (fn i (fn ih (fn xs (fn ys
          (Sigma q A
            (Sigma where (Occurs A q cols)
              (Sigma allowed (App (App guard q) xs)
                (App (App ih (App (App push q) xs)) ys))))))))))
      (Indices) k)))))))))

; Prove an indexed property of every successful branch by supplying
; the zero case and a method for one permitted step. The final state
; can be open, so the zero case needs equality transport.
(: run-induction (Definition
  (Pi A (Sort 0) (Pi S (Sort 0) (Pi cols (List A)
    (Pi guard (Pi q A (Pi x S (Sort 0)))
    (Pi push (Pi q A (Pi x S S))
    (Pi P (Pi k Nat (Pi x S (Pi y S (Sort 0))))
    (Pi base (Pi x S (App (App (App P zero) x) x))
    (Pi step (Pi i Nat (Pi q A (Pi x S (Pi y S
       (Pi slot (Occurs A q cols) (Pi ok (App (App guard q) x)
       (Pi ih (App (App (App P i) (App (App push q) x)) y)
              (App (App (App P (succ i)) x) y))))))))
    (Pi k Nat (Pi x S (Pi y S (Pi run (Ref Runs A S cols guard push k x y)
      (App (App (App P k) x) y)))))))))))))
  (fn A (fn S (fn cols (fn guard (fn push (fn P (fn base (fn step (fn k
    (IndG Nat (Params)
      (fn i (Pi x S (Pi y S (Pi h (Ref Runs A S cols guard push i x y)
                       (App (App (App P i) x) y)))))
      (Cases
        (Case zero (fn x (fn y (fn e
          (J S x (fn z (fn _ (App (App (App P zero) x) z))) (App base x) y e)))))
        (Case succ (fn i (fn ih (fn x (fn y (fn h
          (App (App (App (App (App (App (App step i) (Fst h)) x) y)
                  (Fst (Snd h))) (Fst (Snd (Snd h))))
               (App (App (App ih (App (App push (Fst h)) x)) y)
                    (Snd (Snd (Snd h))))))))))))
      (Indices) k))))))))))))

; The interval 1..n has one occurrence per column. For a positive
; input the recursive pick branch stops at 1. Calling pick 0 alone
; would return 0 from its first equation. a zero-depth loop never asks for it.
(: positive-menu (Definition (Pi emit (Pi x Nat Nat) (Pi n Nat (List Nat)))
  (fn emit (fn n (IndG Nat (Params) (fn k (List Nat))
    (Cases (Case zero (lists::nil Nat))
           (Case succ (fn k (fn earlier (cons Nat (App emit (succ k)) earlier)))))
    (Indices) n)))))
(: menu (Definition (Pi emit (Pi x Nat Nat) (Pi n Nat (List Nat)))
  (fn emit (fn n (IndG Nat (Params) (fn k (List Nat))
    (Cases (Case zero (cons Nat (App emit zero) (lists::nil Nat)))
           (Case succ (fn k (fn earlier (Ref positive-menu emit (succ k))))))
    (Indices) n)))))
(: choices (Definition (Pi n Nat (List Nat)) (fn n (Ref menu (fn i i) n))))

; Inspect the scoped clauses. A bound slot is never interchangeable
; with a symbol of the same spelling. Only the displayed grammar of
; structural calls and fresh single-name bindings is admitted.
(= (source-node $names $site)
   (case (scope:view $site)
     (((Bound $i) (index-atom $names $i))
      ((Children $xs) (map-atom $xs $x (source-node $names $x)))
      ((Leaf $v) (if (== (get-metatype $v) Symbol) (Op $v) $v))
      ($other Outside))))

(= (source-row $names $site)
   (let (Contextual $n $_) $site
     (if (== (size-atom $names) $n) (source-node $names $site) Outside)))

(= (pick-body $body)
   (case $body
     ((N (Emit (quote (fn i Nat i))))
      (((Op +) N 1) (Emit (quote (fn i Nat (succ i)))))
      ($other Outside))))

(= (read-menu $name $rows)
   (case $rows
     ((($first $again)
        (let $rule (source-row (N) $again)
          (if (== $rule (quote ((Op Clause) ((Op $name) N)
                 ((Op if) ((Op >) N 1) ((Op $name) ((Op -) N 1)) ((Op empty))))))
            (case (source-row (N) $first)
              ((((Op Clause) ((Op $head) N) $body)
                (if (== $head $name) (pick-body $body) Outside))
               ($bad Outside)))
            Outside)))
      ($other Outside))))

; A let introduces C in the body alone. Its producer may refer to
; the incoming width N. Refuse an escaped slot or a reused parameter.
(= (bound-choice $expr)
   (case $expr
     ((((Op let) C ((Op $generator) N) $body) (Binding $generator $body))
      (((Op chain) ((Op $generator) N) C $body) (Binding $generator $body))
      ($other Outside))))

(= (loop-tests $name $base $step)
   (case ($base $step)
     (((B ((Op if) $guard ((Op $again) ((Op -) K 1) N $next) ((Op empty))))
        (if (== $again $name) (Every $guard $next) Outside))
      ((((Op if) $guard B ((Op empty))) ((Op $again) ((Op -) K 1) N $next))
        (if (== $again $name) (Last $guard $next) Outside))
      ($other Outside))))

(= (read-loop $name $rows)
   (case $rows
     ((($site)
       (case (source-row (C B N K) $site)
         ((((Op Clause) ((Op $head) K N B) ((Op if) ((Op ==) K 0) $base $expr))
            (case (bound-choice $expr)
              (((Binding $choices $body)
                (if (== $head $name)
                  (Loop $choices (loop-tests $name $base $body)) Outside))
               ($bad Outside))))
          ($bad Outside))))
      ($other Outside))))

; Resolve the producer named in the loop. Each client interprets
; the guard and state operation in its own signature.
(= (read-search $sp $name)
   (case (read-loop $name (tel:clauses $sp $name 3))
     (((Loop $choices $step)
       (case (read-menu $choices (tel:clauses $sp $choices 1))
         (((Emit $head)
           (case $step
             (((Every $test $next) (quote (LoopBody (Ref menu $head) $test $next)))
              ((Last $test $next) (quote (FinalBody (Ref menu $head) $test $next)))
              ($bad Outside))))
          ($bad Outside))))
      ($other Outside))))

; What is left when the observer keeps the ordered choices but
; forgets permission witnesses? Each step retains its own slot.
!(import! &self identity (cong))
(: Plan (Inductive 4
  (Pi A (Sort 0) (Pi S (Sort 0) (Pi cols (List A)
    (Pi push (Pi q A (Pi x S S)) (Pi k Nat (Pi x S (Pi y S (Sort 0))))))))
  (Constructors
    (stay (Pi A (Sort 0) (Pi S (Sort 0) (Pi cols (List A)
      (Pi push (Pi q A (Pi x S S)) (Pi x S (Plan A S cols push zero x x)))))))
    (move (Pi A (Sort 0) (Pi S (Sort 0) (Pi cols (List A)
      (Pi push (Pi q A (Pi x S S)) (Pi i Nat (Pi q A (Pi x S (Pi y S
        (Pi pos (Occurs A q cols)
          (Pi rest (Plan A S cols push i (App (App push q) x) y)
            (Plan A S cols push (succ i) x y)))))))))))))))

(: forget-tests (Definition
  (Pi A (Sort 0) (Pi S (Sort 0) (Pi cols (List A)
   (Pi guard (Pi q A (Pi x S (Sort 0))) (Pi push (Pi q A (Pi x S S))
   (Pi k Nat (Pi x S (Pi y S (Pi run (Ref Runs A S cols guard push k x y)
      (Plan A S cols push k x y))))))))))
  (fn A (fn S (fn cols (fn guard (fn push
   (Ref run-induction A S cols guard push
      (fn i (fn x (fn y (Plan A S cols push i x y))))
      (stay A S cols push)
      (fn i (fn q (fn x (fn y (fn pos (fn ok (fn rest
        (move A S cols push i q x y pos rest))))))))))))))))

; A postcondition can be checked after each step or once at the
; end. The forward implication requires an initially valid state
; because a zero-step run makes no checks.
(: post (Definition
  (Pi A (Sort 0) (Pi S (Sort 0) (Pi push (Pi q A (Pi x S S))
    (Pi P (Pi x S (Sort 0)) (Pi q A (Pi x S (Sort 0)))))))
  (fn A (fn S (fn push (fn P (fn q (fn x (App P (App (App push q) x))))))))))

(: final-state (Definition
  (Pi A (Sort 0) (Pi S (Sort 0) (Pi cols (List A)
   (Pi push (Pi q A (Pi x S S)) (Pi P (Pi x S (Sort 0))
   (Pi k Nat (Pi x S (Pi y S
     (Pi run (Ref Runs A S cols (Ref post A S push P) push k x y)
       (Pi initial (App P x) (App P y)))))))))))
  (fn A (fn S (fn cols (fn push (fn P
   (Ref run-induction A S cols (Ref post A S push P) push
      (fn i (fn x (fn y (Pi _ (App P x) (App P y)))))
      (fn x (fn initial initial))
      (fn i (fn q (fn x (fn y (fn pos (fn ok (fn ih (fn initial
        (App ih ok)))))))))))))))))

!(car-atom (type:infer (Ref forget-tests)))
!(car-atom (type:infer (Ref final-state)))

; The reverse direction needs a reason why a good later state cannot
; hide an earlier violation. It reconstructs a checked run, retaining
; an equality at the original plan, not just at its final state.
(: Restored (Definition
  (Pi A (Sort 0) (Pi S (Sort 0) (Pi cols (List A)
   (Pi push (Pi q A (Pi x S S)) (Pi P (Pi x S (Sort 0))
   (Pi k Nat (Pi x S (Pi y S (Pi plan (Plan A S cols push k x y) (Sort 0))))))))))
  (fn A (fn S (fn cols (fn push (fn P (fn k (fn x (fn y (fn plan
    (Sigma initial (App P x)
      (Sigma run (Ref Runs A S cols (Ref post A S push P) push k x y)
        (Id (Plan A S cols push k x y)
            (Ref forget-tests A S cols (Ref post A S push P) push k x y run)
            plan))))))))))))))

(: restore-step (Definition
  (Pi A (Sort 0) (Pi S (Sort 0) (Pi cols (List A)
   (Pi push (Pi q A (Pi x S S)) (Pi P (Pi x S (Sort 0))
   (Pi earlier (Pi q A (Pi x S (Pi ok (App P (App (App push q) x)) (App P x))))
   (Pi i Nat (Pi q A (Pi x S (Pi y S (Pi pos (Occurs A q cols)
   (Pi rest (Plan A S cols push i (App (App push q) x) y)
   (Pi saved (Ref Restored A S cols push P i (App (App push q) x) y rest)
     (Ref Restored A S cols push P (succ i) x y
       (move A S cols push i q x y pos rest)))))))))))))))
  (fn A (fn S (fn cols (fn push (fn P (fn earlier (fn i (fn q (fn x (fn y (fn pos (fn rest (fn saved
    (Pair (App (App (App earlier q) x) (Fst saved))
      (Pair (Pair q (Pair pos (Pair (Fst saved) (Fst (Snd saved)))))
        (Ref cong (Plan A S cols push i (App (App push q) x) y)
          (Plan A S cols push (succ i) x y)
          (move A S cols push i q x y pos)
          (Ref forget-tests A S cols (Ref post A S push P) push
            i (App (App push q) x) y (Fst (Snd saved)))
          rest (Snd (Snd saved))))))))))))))))))))

(: restore-tests (Definition
  (Pi A (Sort 0) (Pi S (Sort 0) (Pi cols (List A)
   (Pi push (Pi q A (Pi x S S)) (Pi P (Pi x S (Sort 0))
   (Pi earlier (Pi q A (Pi x S (Pi ok (App P (App (App push q) x)) (App P x))))
   (Pi k Nat (Pi x S (Pi y S (Pi plan (Plan A S cols push k x y)
    (Pi last (App P y) (Ref Restored A S cols push P k x y plan))))))))))))
  (fn A (fn S (fn cols (fn push (fn P (fn earlier (fn k (fn x (fn y (fn plan
    (IndG Plan (Params A S cols push)
      (fn i (fn a (fn b (fn path
        (Pi last (App P b) (Ref Restored A S cols push P i a b path))))))
      (Cases
        (Case stay (fn a (fn last
           (Pair last (Pair (Refl a) (Refl (stay A S cols push a)))))))
        (Case move (fn i (fn q (fn a (fn b (fn pos (fn tail (fn ih (fn last
          (Ref restore-step A S cols push P earlier i q a b pos tail (App ih last))))))))))))
      (Indices k x y) plan)))))))))))))

!(car-atom (type:infer (Ref restore-step)))
!(car-atom (type:infer (Ref restore-tests)))
