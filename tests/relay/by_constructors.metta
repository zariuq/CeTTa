!(import! &self develop (auto))

(= (verdict $m $page)
   (case $page
      (((Page ((Proved (Definition $T $p))) complete)
         (let (Answers ($row)) (module:query $m (quote (type:check $p $T)))
             (car-atom $row)))
       ((Page () complete) exhausted)
       ((Page ((Residual $why)) complete) (Residual $why))
       ((Page ((Residual $why $_asked)) complete) (Residual $why))
       ($other $other))))
(= (try-goal $m $goal)
   (verdict $m (take (auto $m ByConstructors $goal) 2 3000000)))
!(bind! &naturals (module:install (quote (Source))))
!(try-goal &naturals (quote (Pi n Nat (Id Nat n n))))
!(try-goal &naturals (quote (Pi n Nat (Id Nat (succ n) n))))
!(try-goal &naturals (quote (theorem good (n : Nat) (== n n))))
!(try-goal &naturals (quote (theorem bad (n : Nat) (== (succ n) n))))
!(try-goal &naturals (quote (theorem bad (n : Nat) (== n (succ n)))))
!(try-goal &naturals (quote (theorem bad (a a : Nat) (== a a))))
!(try-goal &naturals (quote (theorem bad (n : Nat) (== $free n))))
!(try-goal &naturals (quote (theorem bad (n : Nat) (== n n) (using invisible))))
!(try-goal &naturals (quote Nat))
!(try-goal &naturals (quote (Pi n Nat (Id Nat (Ref missing n) n))))

; A branch can use three independent hypotheses.
!(import-as! &self family-equations ind)
!(bind! &tree (module:install (quote (Source
  (Record (: Tree (Inductive 0 (Sort 0) (Constructors
    (oak (Pi k Nat Tree)) (fork (Pi l Tree (Pi mid Tree (Pi r Tree Tree))))))))))))
!(bind! &flip (ind:install &tree Tree (quote (Source
  (Record (: rec.turn (Pi t Tree Tree)))
  (Record (= (rec.turn (oak $k)) (oak $k)))
  (Record (= (rec.turn (fork $l $m $r))
     (fork (rec.turn $r) (rec.turn $m) (rec.turn $l))))))))
!(try-goal &flip (quote (theorem again (t : Tree) (== (rec.turn (rec.turn t)) t))))
!(try-goal &flip (quote (theorem once (t : Tree) (== (rec.turn t) t))))

; The parameter and index of a vector stay visible in the proof.
!(include "../indexed_equations.metta")
!(try-goal &m (quote (theorem id-map (A : (Sort 0)) (n : Nat) (xs : Vec A n)
       (== (Ref rec.map A A (fn x A x) n xs) xs))))
!(try-goal &m (quote (theorem erase (n : Nat) (xs : Vec Nat n)
       (== (Ref rec.map Nat Nat (fn x Nat zero) n xs) xs))))
!(try-goal &m (quote (theorem id-map (n : Nat) (xs : Vec Nat n)
       (== (Ref rec.map Nat Nat (fn x Nat x) n xs) xs))))
