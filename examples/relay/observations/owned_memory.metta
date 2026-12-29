; Intrinsically typed memory ownership in Relay.
; Pointers (p) and loans (l) are native Relay fn-bound variables polymorphic
; over an abstract Name : Sort 0, never fixed constants.

!(import! &self lists (List nil cons append))
!(import! &self vectors (End end))
!(import! &self occurs (Occurs first-at past-one))
!(import! &self identity (cong sym trans))
!(import-as! &self numerals nat)
!(import! &self develop (by-family by-cases by-term))

; Empty memory has a unique inhabitant end : End.
(: end-unique (Definition (Pi e End (Id End e end))
  (fn e (IndG End (Params) (fn u (Id End u end))
    (Cases (Case end (Refl end))) (Indices) e))))

; 1. Cell states, 1-hole context zippers, computed Mem G, and typed Prog G H.
!(by-family &self (quote (State ((N (Sort 0))) () (Sort 0)
  ((owned ((p N)) ()) (lent ((p l : N)) ())))))

!(by-family &self (quote (Slot ((A (Sort 0)))
  ((x A) (G (List A)) (F (Pi y A (List A)))) (Sort 0)
  ((slot0 ((x A) (G (List A))) (x (cons x G) (fn y (cons y G))))
   (slotS ((x z : A) (G (List A)) (F (Pi y A (List A))) (s (Slot x G F)))
          (x (cons z G) (fn y (cons z (App F y)))))))))

!(by-family &self (quote (Drop ((A (Sort 0))) ((x A) (G G2 : (List A))) (Sort 0)
  ((drop0 ((x A) (G (List A))) (x (cons x G) G))
   (dropS ((x z : A) (G G2 : (List A)) (d (Drop x G G2)))
          (x (cons z G) (cons z G2)))))))

; Mem Name G computes a Sigma-telescope of Nat cell payloads indexed by G.
(: Mem (Definition (Pi Name (Sort 0) (Pi G (List (State Name)) (Sort 0)))
  (fn Name (fn G
    (IndG List (Params (State Name)) (fn xs (Sort 0))
      (Cases (Case nil End)
             (Case cons (fn s (fn tail (fn ih (Sigma val Nat ih))))))
      (Indices) G)))))

!(by-cases &self (quote (mem-restate
  ((N (Sort 0)) (x y : (State N)) (G (List (State N)))
   (F (Pi u (State N) (List (State N)))) (s (Slot (State N) x G F)) (m (Ref Mem G)))
  s (Ref Mem (App F y))
  ((slot0 (a tail m) m)
   (slotS (a z tail FF ss ih m) (Pair (Fst m) (App ih (Snd m))))))))

!(by-cases &self (quote (mem-write
  ((N (Sort 0)) (x (State N)) (G (List (State N))) (pos (Occurs (State N) x G))
   (v Nat) (m (Ref Mem G)))
  pos (Ref Mem G)
  ((first-at (a tail m) (Pair v (Snd m)))
   (past-one (a z tail pp ih m) (Pair (Fst m) (App ih (Snd m))))))))

!(by-cases &self (quote (mem-drop
  ((N (Sort 0)) (x (State N)) (G H : (List (State N))) (d (Drop (State N) x G H))
   (m (Ref Mem G)))
  d (Ref Mem H)
  ((drop0 (a tail m) (Snd m))
   (dropS (a z tail other dd ih m) (Pair (Fst m) (App ih (Snd m))))))))

; H is bound outside new and lend, so local cells and loans cannot escape.
!(by-family &self (quote (Prog ((N (Sort 0))) ((G H : (List (State N)))) (Sort 0)
  ((done ((G (List (State N)))) (G G))
   (new ((G H : (List (State N))) (v Nat)
         (k (Pi p N (Prog (cons (owned p) G) H)))) (G H))
   (lend ((G H : (List (State N))) (p N) (F (Pi y (State N) (List (State N))))
          (s (Slot (owned p) G F)) (k (Pi l N (Prog (App F (lent p l)) H)))) (G H))
   (back ((G H : (List (State N))) (p l : N) (F (Pi y (State N) (List (State N))))
          (s (Slot (lent p l) G F)) (k (Prog (App F (owned p)) H))) (G H))
   (write ((G H : (List (State N))) (p N) (pos (Occurs (owned p) G))
           (v Nat) (k (Prog G H))) (G H))
   (free ((G G2 H : (List (State N))) (p N) (d (Drop (owned p) G G2)) (k (Prog G2 H)))
         (G H))))))

; 2. Total evaluator exec (run) by induction on Prog, plus closed specialization.
!(by-cases &self (quote (exec
  ((N (Sort 0)) (tick N) (G H : (List (State N))) (prog (Prog N G H)) (m (Ref Mem G)))
  prog (Ref Mem H)
  ((done (A m) m)
   (new (A B v k ih m) (App (App ih tick) (Pair v m)))
   (lend (A B p F s k ih m) (App (App ih tick) (Ref mem-restate (lent N p tick) s m)))
   (back (A B p l F s k ih m) (App ih (Ref mem-restate (owned N p) s m)))
   (write (A B p pos v k ih m) (App ih (Ref mem-write pos v m)))
   (free (A A2 B p d k ih m) (App ih (Ref mem-drop d m)))))))

!(by-term &self (quote (exec-closed
  ((Name (Sort 0)) (tick Name) (G (List (State Name)))
   (prog (Prog Name G (nil (State Name)))) (m (Ref Mem Name G)))
  (Ref Mem Name (nil (State Name)))
  (Ref exec tick prog m))))

; 3. Small-step relation Step on (program, memory) pairs, reaches-done, progress.
!(by-family &self (quote (Cfg ((N (Sort 0))) ((H (List (State N)))) (Sort 0)
  ((cfg ((H G : (List (State N))) (p (Prog G H)) (m (Ref Mem G))) (H))))))

!(by-family &self (quote (Step
  ((N (Sort 0)) (H (List (State N))) (tick N)) ((c1 c2 : (Cfg H))) (Sort 0)
  ((step-new ((G (List (State N))) (v Nat) (k (Pi p N (Prog (cons (owned p) G) H)))
              (m (Ref Mem G)))
     ((cfg G (new v k) m)
      (cfg (cons (owned tick) G) (App k tick) (Pair v m))))
   (step-lend ((G (List (State N))) (p N) (F (Pi y (State N) (List (State N))))
               (s (Slot (owned p) G F)) (k (Pi l N (Prog (App F (lent p l)) H))) (m (Ref Mem G)))
     ((cfg G (lend p F s k) m)
      (cfg (App F (lent p tick)) (App k tick) (Ref mem-restate (lent p tick) s m))))
   (step-back ((G (List (State N))) (p l : N) (F (Pi y (State N) (List (State N))))
               (s (Slot (lent p l) G F)) (k (Prog (App F (owned p)) H)) (m (Ref Mem G)))
     ((cfg G (back p l F s k) m)
      (cfg (App F (owned p)) k (Ref mem-restate (owned p) s m))))
   (step-write ((G (List (State N))) (p N) (pos (Occurs (owned p) G))
                (v Nat) (k (Prog G H)) (m (Ref Mem G)))
     ((cfg G (write p pos v k) m) (cfg G k (Ref mem-write pos v m))))
   (step-free ((G G2 : (List (State N))) (p N) (d (Drop (owned p) G G2))
               (k (Prog G2 H)) (m (Ref Mem G)))
     ((cfg G (free p d k) m) (cfg G2 k (Ref mem-drop d m))))))))

!(by-family &self (quote (Star
  ((N (Sort 0)) (H (List (State N))) (tick N)) ((c1 c2 : (Cfg H))) (Sort 0)
  ((star-refl ((c (Cfg H))) (c c))
   (star-step ((a b c : (Cfg H)) (s (Step N H tick a b)) (rest (Star N H tick b c)))
              (a c))))))

!(by-family &self (quote (Either ((A B : (Sort 0))) () (Sort 0)
  ((inl ((x A)) ()) (inr ((y B)) ())))))

!(by-term &self (quote (Progress
  ((Name (Sort 0)) (H (List (State Name))) (tick Name) (c (Cfg Name H)))
  (Sort 0)
  (Either
    (Sigma m (Ref Mem H) (Id (Cfg Name H) c (cfg Name H H (done Name H) m)))
    (Sigma next (Cfg Name H) (Step Name H tick c next))))))

; Induct on prog. Each case takes its own memory m at the new index.
!(by-cases &self (quote (reaches-done
  ((Name (Sort 0)) (tick Name) (G H : (List (State Name)))
   (prog (Prog Name G H)) (m (Ref Mem G)))
  prog (Star Name H tick (cfg Name H G prog m)
         (cfg Name H H (done Name H) (Ref exec tick prog m)))
  ((done (A m) star-refl)
   (new (A B v k ih m)
     (star-step step-new
       (App (App ih tick) (Pair v m))))
   (lend (A B p F s k ih m)
     (star-step step-lend
       (App (App ih tick) (Ref mem-restate (lent p tick) s m))))
   (back (A B p l F s k ih m)
     (star-step step-back
       (App ih (Ref mem-restate (owned p) s m))))
   (write (A B p pos v k ih m)
     (star-step step-write
       (App ih (Ref mem-write pos v m))))
   (free (A A2 B p d k ih m)
     (star-step step-free
       (App ih (Ref mem-drop d m))))))))

!(by-term &self (quote (reaches-empty
  ((Name (Sort 0)) (tick Name) (G (List (State Name)))
   (prog (Prog Name G (nil (State Name)))) (m (Ref Mem G)))
  (Star Name (nil (State Name)) tick
    (cfg Name (nil (State Name)) G prog m)
    (cfg Name (nil (State Name)) (nil (State Name)) (done Name (nil (State Name))) end))
  (J End (Ref exec tick prog m)
    (fn u (fn eq
      (Star Name (nil (State Name)) tick
        (cfg G prog m)
        (cfg (nil (State Name)) done u))))
    (Ref reaches-done tick prog m)
    end
    (Ref end-unique (Ref exec tick prog m))))))

!(by-cases &self (quote (progress
  ((Name (Sort 0)) (tick Name) (H (List (State Name))) (c (Cfg Name H)))
  c (Ref Progress tick c)
  ((cfg (B A pr m)
     (split pr
       ((done (X mm) (inl (Pair mm (Refl (cfg X done mm)))))
        (new (X Y v k ih mm) (inr (Pair step-new)))
        (lend (X Y p F s k ih mm) (inr (Pair step-lend)))
        (back (X Y p l F s k ih mm) (inr (Pair step-back)))
        (write (X Y p pos v k ih mm) (inr (Pair step-write)))
        (free (X X2 Y p d k ih mm) (inr (Pair step-free))))))))))

!(by-term &self (quote (no-reachable-stuck
  ((Name (Sort 0)) (tick Name) (H (List (State Name))) (c1 c2 : (Cfg Name H))
   (path (Star Name H tick c1 c2)))
  (Ref Progress tick c2)
  (Ref progress tick c2))))

; 4. Extend one program by an independent memory. Running either side
; first gives the same final pair of cells.
!(by-cases &self (quote (mappend
  ((Name (Sort 0)) (A B : (List (State Name))) (m1 (Ref Mem A))
   (m2 (Ref Mem B)))
  A (Ref Mem (Ref append A B))
  ((nil (m1 m2) m2)
   (cons (s tail ih m1 m2) (Pair (Fst m1) (App (App ih (Snd m1)) m2)))))))

!(by-cases &self (quote (msplit
  ((Name (Sort 0)) (A B : (List (State Name)))
   (m (Ref Mem (Ref append A B))))
  A (Sigma m1 (Ref Mem A) (Ref Mem B))
  ((nil (m) (Pair end m))
   (cons (s tail ih m) (Pair (Pair (Fst m) (Fst (App ih (Snd m)))) (Snd (App ih (Snd m)))))))))

!(by-cases &self (quote (msplit-mappend
  ((Name (Sort 0)) (A B : (List (State Name))) (m1 (Ref Mem A))
   (m2 (Ref Mem B)))
  A (Id
      (Sigma x (Ref Mem A) (Ref Mem B))
      (Ref msplit A B (Ref mappend A B m1 m2)) (Pair m1 m2))
  ((nil (m1 m2)
     (Ref cong (Sigma x End (Ref Mem B)) (fn u (Pair u m2)) (Ref sym (Ref end-unique m1))))
   (cons (s tail ih m1 m2)
     (Ref cong
       (Sigma x (Ref Mem (cons (State Name) s tail)) (Ref Mem B))
       (fn r (Pair (Pair (Fst m1) (Fst r)) (Snd r)))
       (App (App ih (Snd m1)) m2)))))))

!(by-term &self (quote (mswap
  ((Name (Sort 0)) (A B : (List (State Name))) (m (Ref Mem (Ref append A B))))
  (Ref Mem (Ref append B A))
  (Ref mappend B A (Snd (Ref msplit A B m)) (Fst (Ref msplit A B m))))))

!(by-term &self (quote (mswap-mappend
  ((Name (Sort 0)) (A B : (List (State Name))) (m1 (Ref Mem A)) (m2 (Ref Mem B)))
  (Id (Ref Mem (Ref append B A)) (Ref mswap A B (Ref mappend A B m1 m2)) (Ref mappend B A m2 m1))
  (Ref cong (fn r (Ref mappend B A (Snd r) (Fst r)))
    (Ref msplit-mappend A B m1 m2)))))

!(by-cases &self (quote (slot-right
  ((A (Sort 0)) (x A) (G (List A)) (F (Pi y A (List A))) (D (List A)) (s (Slot A x G F)))
  s (Slot A x (Ref append G D) (fn y (Ref append (App F y) D)))
  ((slot0 (a tail) (slot0 A a (Ref append tail D)))
   (slotS (a z tail FF ss ih)
     (slotS A a z (Ref append tail D) (fn y (Ref append (App FF y) D)) ih))))))

!(by-cases &self (quote (occurs-right
  ((A (Sort 0)) (x A) (G D : (List A)) (pos (Occurs A x G)))
  pos (Occurs A x (Ref append G D))
  ((first-at (a tail) (first-at A a (Ref append tail D)))
   (past-one (a z tail pp ih) (past-one A a z (Ref append tail D) ih))))))

!(by-cases &self (quote (drop-right
  ((A (Sort 0)) (x A) (G G2 D : (List A)) (d (Drop A x G G2)))
  d (Drop A x (Ref append G D) (Ref append G2 D))
  ((drop0 (a tail) (drop0 A a (Ref append tail D)))
   (dropS (a z tail tail2 dd ih) (dropS A a z (Ref append tail D) (Ref append tail2 D) ih))))))

!(by-cases &self (quote (mem-restate-append
  ((Name (Sort 0)) (x y : (State Name)) (G (List (State Name)))
   (F (Pi u (State Name) (List (State Name)))) (D (List (State Name)))
   (s (Slot (State Name) x G F)) (m1 (Ref Mem G)) (m2 (Ref Mem D)))
  s (Id
      (Ref Mem (Ref append (App F y) D))
      (Ref mem-restate y
        (Ref slot-right D s)
        (Ref mappend G D m1 m2))
      (Ref mappend (App F y) D (Ref mem-restate y s m1) m2))
  ((slot0 (a tail m1 m2) (Refl (Pair (Fst m1) (Ref mappend tail D (Snd m1) m2))))
   (slotS (a z tail FF ss ih m1 m2)
     (Ref cong
       (Ref Mem (cons (State Name) z (Ref append (App FF y) D))) (fn r (Pair (Fst m1) r))
       (App (App ih (Snd m1)) m2)))))))

!(by-cases &self (quote (mem-write-append
  ((Name (Sort 0)) (x (State Name)) (G D : (List (State Name)))
   (pos (Occurs (State Name) x G)) (v Nat) (m1 (Ref Mem G)) (m2 (Ref Mem D)))
  pos (Id
        (Ref Mem (Ref append G D))
        (Ref mem-write
          (Ref occurs-right D pos) v
          (Ref mappend G D m1 m2))
        (Ref mappend G D (Ref mem-write pos v m1) m2))
  ((first-at (a tail m1 m2) (Refl (Pair v (Ref mappend tail D (Snd m1) m2))))
   (past-one (a z tail pp ih m1 m2)
     (Ref cong
       (Ref Mem (cons (State Name) z (Ref append tail D))) (fn r (Pair (Fst m1) r))
       (App (App ih (Snd m1)) m2)))))))

!(by-cases &self (quote (mem-drop-append
  ((Name (Sort 0)) (x (State Name)) (G G2 : (List (State Name)))
   (D (List (State Name))) (d (Drop (State Name) x G G2)) (m1 (Ref Mem G))
   (m2 (Ref Mem D)))
  d (Id
      (Ref Mem (Ref append G2 D))
      (Ref mem-drop
        (Ref drop-right D d)
        (Ref mappend G D m1 m2))
      (Ref mappend G2 D (Ref mem-drop d m1) m2))
  ((drop0 (a tail m1 m2) (Refl (Ref mappend tail D (Snd m1) m2)))
   (dropS (a z tail tail2 dd ih m1 m2)
     (Ref cong
       (Ref Mem (cons (State Name) z (Ref append tail2 D))) (fn r (Pair (Fst m1) r))
       (App (App ih (Snd m1)) m2)))))))

!(by-cases &self (quote (frameR
  ((Name (Sort 0)) (G H D : (List (State Name)))
   (prog (Prog Name G H)))
  prog (Prog Name (Ref append G D) (Ref append H D))
  ((done (A) done)
   (new (A B v k ih) (new v ih))
   (lend (A B p F s k ih) (lend p (fn y (Ref append (App F y) D)) (Ref slot-right D s) ih))
   (back (A B p l F s k ih) (back p l (fn y (Ref append (App F y) D)) (Ref slot-right D s) ih))
   (write (A B p pos v k ih) (write p (Ref occurs-right D pos) v ih))
   (free (A A2 B p d k ih)
     (free p (Ref drop-right D d) ih))))))

!(by-cases &self (quote (frameR-sound
  ((Name (Sort 0)) (tick Name) (G H : (List (State Name)))
   (D (List (State Name))) (prog (Prog Name G H)) (m1 (Ref Mem G)) (m2 (Ref Mem D)))
  prog (Id
         (Ref Mem (Ref append H D))
         (Ref exec tick
           (Ref frameR D prog)
           (Ref mappend G D m1 m2))
         (Ref mappend H D (Ref exec tick prog m1) m2))
  ((done (A m1 m2) (Refl (Ref mappend A D m1 m2)))
   (new (A B v k ih m1 m2) (App (App (App ih tick) (Pair v m1)) m2))
   (lend (A B p F s k ih m1 m2)
     (Ref trans
       (Ref cong (fn mm (Ref exec tick (Ref frameR D (App k tick)) mm))
         (Ref mem-restate-append (lent Name p tick) D s m1 m2))
       (App (App (App ih tick) (Ref mem-restate (lent Name p tick) s m1)) m2)))
   (back (A B p l F s k ih m1 m2)
     (Ref trans
       (Ref cong (fn mm (Ref exec tick (Ref frameR D k) mm))
         (Ref mem-restate-append (owned Name p) D s m1 m2))
       (App (App ih (Ref mem-restate (owned Name p) s m1)) m2)))
   (write (A B p pos v k ih m1 m2)
     (Ref trans
       (Ref cong (fn mm (Ref exec tick (Ref frameR D k) mm))
         (Ref mem-write-append D pos v m1 m2))
       (App (App ih (Ref mem-write pos v m1)) m2)))
   (free (A A2 B p d k ih m1 m2)
     (Ref trans
       (Ref cong (fn mm (Ref exec tick (Ref frameR D k) mm))
         (Ref mem-drop-append D d m1 m2))
       (App (App ih (Ref mem-drop d m1)) m2)))))))

!(by-term &self (quote (run-left
  ((Name (Sort 0)) (tick Name) (G1 H1 D : (List (State Name))) (p (Prog Name G1 H1))
   (m (Ref Mem (Ref append G1 D))))
  (Ref Mem (Ref append H1 D))
  (Ref exec tick (Ref frameR D p) m))))

!(by-term &self (quote (run-right
  ((Name (Sort 0)) (tick Name) (D G2 H2 : (List (State Name))) (q (Prog Name G2 H2))
   (m (Ref Mem (Ref append D G2))))
  (Ref Mem (Ref append D H2))
  (Ref mswap H2 D
    (Ref exec tick (Ref frameR D q) (Ref mswap D G2 m))))))

!(by-term &self (quote (run-right-sound
  ((Name (Sort 0)) (tick Name) (D G2 H2 : (List (State Name))) (q (Prog Name G2 H2))
   (m1 (Ref Mem D)) (m2 (Ref Mem G2)))
  (Id
    (Ref Mem (Ref append D H2))
    (Ref run-right tick D q (Ref mappend D G2 m1 m2))
    (Ref mappend D H2 m1 (Ref exec tick q m2)))
  (Ref trans
    (Ref cong (fn r (Ref mswap H2 D r))
      (Ref trans
        (Ref cong (fn mm (Ref exec tick (Ref frameR D q) mm))
          (Ref mswap-mappend D G2 m1 m2))
        (Ref frameR-sound tick D q m2 m1)))
    (Ref mswap-mappend H2 D (Ref exec tick q m2) m1)))))

!(by-term &self (quote (separate-commute
  ((Name (Sort 0)) (tick Name) (G1 H1 G2 H2 : (List (State Name))) (p (Prog Name G1 H1))
   (q (Prog Name G2 H2)) (m1 (Ref Mem G1)) (m2 (Ref Mem G2)))
  (Id
    (Ref Mem (Ref append H1 H2))
    (Ref run-right tick H1 q (Ref run-left tick G2 p (Ref mappend G1 G2 m1 m2)))
    (Ref run-left tick H2 p (Ref run-right tick G1 q (Ref mappend G1 G2 m1 m2))))
  (Ref trans
    (Ref trans
      (Ref cong (fn mm (Ref run-right tick H1 q mm))
        (Ref frameR-sound tick G2 p m1 m2))
      (Ref run-right-sound tick H1 q (Ref exec tick p m1) m2))
    (Ref sym
      (Ref trans
        (Ref cong (fn mm (Ref run-left tick H2 p mm))
          (Ref run-right-sound tick G1 q m1 m2))
        (Ref frameR-sound tick H2 p m1 (Ref exec tick q m2))))))))

; The removal proof determines the intermediate context of free. Here
; we keep the input list explicit to record it without a computed call.
(: prog-right (Definition
  (Pi Name (Sort 0) (Prog Name nil nil))
  (fn Name
    (new 0 (fn p
      (lend p (fn y (cons y nil)) slot0 (fn l
        (back p l (fn y (cons y nil)) slot0
          (write p first-at 2
            (free Name (cons (owned p) nil) nil nil p drop0 done))))))))))

(: prog-left-mut (Definition
  (Pi Name (Sort 0) (Pi p Name
    (Prog Name (cons (owned p) nil) (cons (owned p) nil))))
  (fn Name (fn p
    (write p first-at 3
      (new 0 (fn q
        (free q drop0 done))))))))

(: prog-right-mut (Definition
  (Pi Name (Sort 0) (Pi q Name
    (Prog Name (cons (owned q) nil) (cons (owned q) nil))))
  (fn Name (fn q
    (lend q (fn y (cons y nil)) slot0 (fn l
      (back q l (fn y (cons y nil)) slot0
        (write q first-at 5 done))))))))

(= (verdict $res)
   (case $res
     (((Checked $T) Checked)
      ((Rejected $why $where) (Rejected $why))
      ($other $other))))

; The type of done determines the name type and the entire memory
; context. Finishing cannot create a new live cell.
!(let $t (type:check (done $A $G) (Prog Unit nil nil))
   (FromGoal $A $G $t (Replay (type:check (done $A $G) (Prog Unit nil nil)))))
!(let $t (type:check (done $A $G) (Prog Unit nil (cons (owned Unit ()) nil)))
   (DifferentMemories (get-metatype $A) (get-metatype $G) (car-atom $t)))

; Check the five results at independently written types.
!(Theorems
   (ExecClosed (verdict (type:check (Ref exec-closed)
     (Pi Name (Sort 0) (Pi tick Name (Pi G (List (State Name))
       (Pi prog (Prog Name G (nil (State Name))) (Pi m (Ref Mem Name G) (Ref Mem Name (nil (State Name)))))))))))
   (ReachesEmpty (verdict (type:check (Ref reaches-empty)
     (Pi Name (Sort 0) (Pi tick Name (Pi G (List (State Name))
       (Pi prog (Prog Name G (nil (State Name))) (Pi m (Ref Mem Name G)
         (Star Name (nil (State Name)) tick
           (cfg Name (nil (State Name)) G prog m)
           (cfg Name (nil (State Name)) (nil (State Name)) (done Name (nil (State Name))) end))))))))))
   (NoReachableStuck (verdict (type:check (Ref no-reachable-stuck)
     (Pi Name (Sort 0) (Pi tick Name (Pi H (List (State Name))
       (Pi c1 (Cfg Name H) (Pi c2 (Cfg Name H) (Pi path (Star Name H tick c1 c2)
         (Ref Progress Name H tick c2))))))))))
   (FrameSound (verdict (type:check (Ref frameR-sound)
     (Pi Name (Sort 0) (Pi tick Name (Pi G (List (State Name)) (Pi H (List (State Name)) (Pi D (List (State Name))
       (Pi prog (Prog Name G H) (Pi m1 (Ref Mem Name G) (Pi m2 (Ref Mem Name D)
         (Id (Ref Mem Name (Ref append (State Name) H D))
             (Ref exec Name tick (Ref append (State Name) G D) (Ref append (State Name) H D)
                  (Ref frameR Name G H D prog) (Ref mappend Name G D m1 m2))
             (Ref mappend Name H D (Ref exec Name tick G H prog m1) m2)))))))))))))
   (SeparateCommute (verdict (type:check (Ref separate-commute)
     (Pi Name (Sort 0) (Pi tick Name
       (Pi G1 (List (State Name)) (Pi H1 (List (State Name))
         (Pi G2 (List (State Name)) (Pi H2 (List (State Name))
           (Pi p (Prog Name G1 H1) (Pi q (Prog Name G2 H2)
             (Pi m1 (Ref Mem Name G1) (Pi m2 (Ref Mem Name G2)
               (Id (Ref Mem Name (Ref append (State Name) H1 H2))
                   (Ref run-right Name tick H1 G2 H2 q
                     (Ref run-left Name tick G1 H1 G2 p (Ref mappend Name G1 G2 m1 m2)))
                   (Ref run-left Name tick G1 H1 H2 p
                     (Ref run-right Name tick G1 G2 H2 q (Ref mappend Name G1 G2 m1 m2))))))))))))))))))

; Execute the proved programs directly via type:normal.
!(Execution
   (ClosedRight (type:normal (Ref exec-closed () (Ref prog-right Unit) end)))
   (Order1
     (case (type:normal
       (Ref run-right ()
         (cons (State Unit) (owned Unit ()) (nil (State Unit)))
         (Ref prog-right-mut Unit ())
         (Ref run-left ()
           (cons (State Unit) (owned Unit ()) (nil (State Unit)))
           (Ref prog-left-mut Unit ())
           (Pair zero (Pair (succ zero) end)))))
       (((Normal $T (Pair $a (Pair $b end))) (Cells (nat:read $a) (nat:read $b)))
        ($other $other))))
   (Order2
     (case (type:normal
       (Ref run-left ()
         (cons (State Unit) (owned Unit ()) (nil (State Unit)))
         (Ref prog-left-mut Unit ())
         (Ref run-right ()
           (cons (State Unit) (owned Unit ()) (nil (State Unit)))
           (Ref prog-right-mut Unit ())
           (Pair zero (Pair (succ zero) end)))))
       (((Normal $T (Pair $a (Pair $b end))) (Cells (nat:read $a) (nat:read $b)))
        ($other $other)))))

; 5. Each program should start and finish with an empty memory.
!(MistakesRefused
   (FreedTooEarly (verdict (type:check
     (fn Name
       (new 0 (fn p
         (lend p (fn y (cons y nil)) slot0 (fn l
           (free Name (cons (owned p) nil) nil nil p drop0 done))))))
     (Pi Name (Sort 0) (Prog Name nil nil)))))
   (ChangedWhileLent (verdict (type:check
     (fn Name
       (new 0 (fn p
         (lend p (fn y (cons y nil)) slot0 (fn l
           (write p first-at 1
             (back p l (fn y (cons y nil)) slot0
               (free Name (cons (owned p) nil) nil nil p drop0 done))))))))
     (Pi Name (Sort 0) (Prog Name nil nil)))))
   (Forgotten (verdict (type:check
     (fn Name
       (new 0 (fn p
         (new 1 (fn q
           (free Name (cons (owned q) (cons (owned p) nil)) (cons (owned p) nil) nil
             q drop0 done))))))
     (Pi Name (Sort 0) (Prog Name nil nil)))))
   (WrongLoan (verdict (type:check
     (fn Name
       (new 0 (fn p
         (new 0 (fn q
           (lend q (fn y (cons y (cons (owned p) nil))) slot0 (fn lq
             (lend p (fn y (cons (lent q lq) (cons y nil)))
               (slotS (fn y (cons y nil)) slot0) (fn lp
               (back p lq (fn y (cons (lent q lq) (cons y nil)))
                 (slotS (fn y (cons y nil)) slot0)
                 (back q lq (fn y (cons y (cons (owned p) nil))) slot0
                   (free Name (cons (owned q) (cons (owned p) nil)) (cons (owned p) nil) nil q drop0
                     (free Name (cons (owned p) nil) nil nil p drop0 done)))))))))))))
     (Pi Name (Sort 0) (Prog Name nil nil)))))
   (ShadowLeak (verdict (type:check
     (fn Name
       (new 0 (fn p
         (new 1 (fn p
           (free Name (cons (owned p) (cons (owned p) nil)) (cons (owned p) nil) nil p drop0
             (free Name (cons (owned p) nil) nil nil p drop0 done)))))))
     (Pi Name (Sort 0) (Prog Name nil nil))))))
