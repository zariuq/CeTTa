!(import! &self nat (zero-apart pred))
!(import! &self identity (sym cong trans))
!(import! &self empty (Void))
!(import! &self vector-index (Fin first-index next-index))

; A receipt records a size, a label and a clock. Waiting changes only
; the clock. A representative chosen from the size cannot commute with waiting.
(: Tag (Inductive 0 (Sort 0) (Constructors (left Tag) (right Tag))))
(: Receipt (Definition (Sort 0) (Sigma n Nat (Sigma b Tag Nat))))
(: clock (Definition (Pi x (Ref Receipt) Nat) (fn x (Snd (Snd x)))))
(: advance (Definition (Pi x (Ref Receipt) (Ref Receipt))
   (fn x (Pair (Fst x) (Pair (Fst (Snd x)) (succ (Ref clock x)))))))
(: moving (Definition (Pi k Nat (Pi e (Id Nat k (succ k)) Void))
   (fn k (IndG Nat (Params) (fn i Nat (Pi e (Id Nat i (succ i)) Void))
     (Cases (Case zero (Ref zero-apart zero))
            (Case succ (fn i (fn ih (fn e (App ih
                (Ref cong Nat Nat (Ref pred) (succ i) (succ (succ i)) e)))))))
     (Indices) k))))
(: Stationary (Definition (Pi pick (Pi n Nat (Ref Receipt)) (Sort 0))
   (fn pick (Pi n Nat (Id (Ref Receipt) (App pick n) (Ref advance (App pick n)))))))
(: no-pick (Definition
   (Pi pick (Pi n Nat (Ref Receipt)) (Pi fixed (Ref Stationary pick) Void))
   (fn pick (fn fixed
     (Ref moving (Ref clock (App pick zero))
       (Ref cong (Ref Receipt) Nat (Ref clock)
         (App pick zero) (Ref advance (App pick zero)) (App fixed zero)))))))

; A dependent answer may still descend to the size. Its two tests are
; invariance under one tick and agreement of the two labels at time zero.
(: Answer (Definition (Pi B (Pi n Nat (Sort 0)) (Sort 0))
   (fn B (Pi n Nat (Pi b Tag (Pi t Nat (App B n)))))))
(: Stable (Definition (Pi B (Pi n Nat (Sort 0)) (Pi f (Ref Answer B) (Sort 0)))
   (fn B (fn f (Pi n Nat (Pi b Tag (Pi t Nat
     (Id (App B n) (App (App (App f n) b) t) (App (App (App f n) b) (succ t))))))))))
(: Agrees (Definition (Pi B (Pi n Nat (Sort 0)) (Pi f (Ref Answer B) (Sort 0)))
   (fn B (fn f (Pi n Nat
     (Id (App B n) (App (App (App f n) left) zero) (App (App (App f n) right) zero)))))))
(: Factors (Definition
   (Pi B (Pi n Nat (Sort 0)) (Pi f (Ref Answer B) (Pi g (Pi n Nat (App B n)) (Sort 0))))
   (fn B (fn f (fn g (Pi n Nat (Pi b Tag (Pi t Nat
     (Id (App B n) (App g n) (App (App (App f n) b) t))))))))))
(: descend (Definition
   (Pi B (Pi n Nat (Sort 0)) (Pi f (Ref Answer B)
     (Pi stable (Ref Stable B f) (Pi same (Ref Agrees B f)
       (Sigma g (Pi n Nat (App B n)) (Ref Factors B f g))))))
   (fn B (fn f (fn stable (fn same
     (Pair (fn n (App (App (App f n) left) zero))
       (fn n (fn b (fn t
         (IndG Nat (Params) (fn i Nat
           (Id (App B n) (App (App (App f n) left) zero) (App (App (App f n) b) i)))
           (Cases
             (Case zero
               (IndG Tag (Params) (fn l
                 (Id (App B n) (App (App (App f n) left) zero) (App (App (App f n) l) zero)))
                 (Cases (Case left (Refl (App (App (App f n) left) zero)))
                        (Case right (App same n))) (Indices) b))
             (Case succ (fn i (fn ih
               (Ref trans (App B n) (App (App (App f n) left) zero)
                  (App (App (App f n) b) i) (App (App (App f n) b) (succ i))
                  ih (App (App (App stable n) b) i))))))
           (Indices) t)))))))))))
(: necessary (Definition
   (Pi B (Pi n Nat (Sort 0)) (Pi f (Ref Answer B)
    (Pi g (Pi n Nat (App B n)) (Pi law (Ref Factors B f g)
      (Sigma stable (Ref Stable B f) (Ref Agrees B f))))))
   (fn B (fn f (fn g (fn law
     (Pair
       (fn n (fn b (fn t
         (Ref trans (App B n) (App (App (App f n) b) t) (App g n) (App (App (App f n) b) (succ t))
           (Ref sym (App B n) (App g n) (App (App (App f n) b) t) (App (App (App law n) b) t))
           (App (App (App law n) b) (succ t))))))
       (fn n (Ref trans (App B n) (App (App (App f n) left) zero) (App g n)
           (App (App (App f n) right) zero)
           (Ref sym (App B n) (App g n) (App (App (App f n) left) zero)
             (App (App (App law n) left) zero))
           (App (App (App law n) right) zero))))))))))
(: unique (Definition
   (Pi B (Pi n Nat (Sort 0)) (Pi f (Ref Answer B)
    (Pi g (Pi n Nat (App B n)) (Pi law (Ref Factors B f g)
     (Pi n Nat (Id (App B n) (App g n) (App (App (App f n) left) zero)))))))
   (fn B (fn f (fn g (fn law (fn n (App (App (App law n) left) zero))))))))

; A position depends on the retained size. The last position survives.
; Looking at the lost label or the clock defeats a different premise.
(: Positions (Definition (Pi n Nat (Sort 0)) (fn n (Ref Fin (succ (succ n))))))
(: last-index (Definition (Pi n Nat (Ref Fin (succ n)))
   (fn n (IndG Nat (Params) (fn m Nat (Ref Fin (succ m)))
     (Cases (Case zero (Ref first-index zero))
            (Case succ (fn m (fn ih (Ref next-index (succ m) ih))))) (Indices) n))))
(: last (Definition (Ref Answer (Ref Positions))
  (fn n (fn b (fn t (Ref last-index (succ n)))))))
(: result (Definition
   (Sigma g (Pi n Nat (Ref Positions n)) (Ref Factors (Ref Positions) (Ref last) g))
   (Ref descend (Ref Positions) (Ref last)
     (fn n (fn b (fn t (Refl (Ref last-index (succ n))))))
     (fn n (Refl (Ref last-index (succ n)))))))
(: by-tag (Definition (Ref Answer (Ref Positions))
   (fn n (fn b (fn t
     (IndG Tag (Params) (fn l (Ref Positions n))
       (Cases (Case left (Ref first-index (succ n))) (Case right (Ref last-index (succ n))))
       (Indices) b))))))
(: by-clock (Definition (Ref Answer (fn n Nat)) (fn n (fn b (fn t t)))))

; Each proposed factor would identify zero with its successor.
(: tag-lost (Definition
   (Pi g (Pi n Nat (Ref Positions n))
     (Pi law (Ref Factors (Ref Positions) (Ref by-tag) g) Void))
   (fn g (fn law
     (Ref zero-apart zero
       (Ref cong (Ref Positions zero) Nat (fn i (Fst i))
         (Ref by-tag zero left zero) (Ref by-tag zero right zero)
         (App (Snd (Ref necessary (Ref Positions) (Ref by-tag) g law)) zero)))))))
(: clock-lost (Definition
   (Pi g (Pi n Nat Nat) (Pi law (Ref Factors (fn n Nat) (Ref by-clock) g) Void))
   (fn g (fn law
     (Ref zero-apart zero
       (App (App (App (Fst (Ref necessary (fn n Nat) (Ref by-clock) g law)) zero) left) zero))))))

!(car-atom (type:infer (Ref no-pick)))
!(car-atom (type:infer (Ref necessary)))
!(car-atom (type:infer (Ref unique)))
!(car-atom (type:infer (Ref tag-lost)))
!(car-atom (type:infer (Ref clock-lost)))
!(car-atom (type:check (fn n (Refl (Pair n (Pair left zero))))
     (Ref Stationary (fn n (Pair n (Pair left zero))))))
!(car-atom (type:check (fn n (fn b (fn t (Refl (Ref by-tag n b t)))))
     (Ref Stable (Ref Positions) (Ref by-tag))))
!(car-atom (type:check (fn n (Refl (Ref first-index (succ n))))
     (Ref Agrees (Ref Positions) (Ref by-tag))))
!(car-atom (type:check (fn n (Refl zero)) (Ref Agrees (fn n Nat) (Ref by-clock))))
!(car-atom (type:check (fn n (fn b (fn t (Refl t)))) (Ref Stable (fn n Nat) (Ref by-clock))))
!(type:normal (Fst (App (Fst (Ref result)) 3)))
!(car-atom (type:check (App (App (App (Snd (Ref result)) 3) right) 4)
      (Id (Ref Positions 3) (App (Fst (Ref result)) 3) (Ref last 3 right 4))))
!(car-atom (type:check (App (App (App (Snd (Ref result)) 3) right) 4)
      (Id (Ref Positions 3) (App (Fst (Ref result)) 3) (Ref first-index 4))))
!(count (collapse (amb (type:normal (Ref last 3 left 0))
                      (type:normal (Ref last 3 right 4)))))

; Two stations relay one reading. Check the index against the actual
; receipt before using it. The station is part of the proof. Only the
; reported index, and never an arbitrary proof, may forget the station.
!(import-as! &self evidence ev)
!(import-as! &self revision rev)
!(import! &self nat)
!(import! &self stock)
(= (station $n $b $t $index)
   (case (type:check (App (App (App (Snd (Ref result)) $n) $b) $t)
            (Id (Ref Positions $n) $index (Ref last $n $b $t)))
     (((Checked $goal)
       (let (Normal Nat $j) (type:normal (Fst (Ref last $n $b $t)))
         (Report $b (Last $n (nat:read $j)) (Via $b (Given reading)) (STV 3/4 1/2))))
      ($other (car-atom $other)))))
(= (together (Report $a $topic $p $x) (Report $b $topic $q $y)) (Either $p $q))
!(bind! &a (station 3 left 0 (App (Fst (Ref result)) 3)))
!(bind! &b (station 3 right 4 (App (Fst (Ref result)) 3)))
!(station 3 left 0 (Ref first-index 4))
!(bind! &paths (together &a &b))
!(bind! &pool (&a &b (Report lab (Last 3 4) (Given direct) (STV 1 1/2))))
!(bind! &world (new-space))
!(ev:assert &world reading shared)
!(ev:assert &world left &a)
!(ev:assert &world right &b)
!(ev:assert &world direct independent)
!(ev:survives &paths (ev:live &world))
(= (view $paths $ids)
   (Read (ev:count $paths $ids) (ev:holds $paths $ids) (stock:observe $paths $ids 60000)))
!(view &paths (ev:live &world))
!(view (Either &paths &paths) (ev:live &world))
!(stock:replace &paths (Either &paths &paths) 60000)
!(stock:replace (Either &paths &paths) &paths 60000)
!(bind! &plan (rev:compile (Last 3 4) 800 &pool))
!(rev:at &plan (ev:live &world))
!(bind! &west (Estimate (sort-atom (lab left)) (sort-atom (direct left reading)) (STV 7/8 2/3)))
!(rev:confirm (Last 3 4) 800 &pool (ev:live &world) &west)
!(rev:confirm (Last 3 4) 800 &pool (ev:live &world)
     (Estimate (sort-atom (lab left right)) (sort-atom (direct left reading right)) (STV 5/6 3/4)))
!(ev:withdraw &world reading)
!(view &paths (ev:live &world))
!(rev:at &plan (ev:live &world))
!(rev:confirm (Last 3 4) 800 &pool (ev:live &world) &west)
