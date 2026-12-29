; Rho parallel composition through Relay's native-binder transform:step and
; transform:order ports, paired with checked dependent preservation and
; proof-distinction theorems on an inhabited finite fragment and a BagSwap region.
!(import! &self empty (Void))
!(import! &self identity (sym))
!(import! &self vectors (End end))
!(import! &self region)

; 1. Native-binder rho Send/Get interaction with binding, substitution,
;    and an outer Scope context to observe captured bound dependencies.
!(bind! &rho (quote (
  (step one) (native-binder lam) (context Scope 0 body)
  (rewrite comm
    (Par (bag (Send $n $v) (Get $n (x. (@apply $k x))) (@rest $r)))
    ~> (Par (bag (@apply $k $v) (@rest $r)))))))

; Read successors directly from transform:step without conflating
; distinct successor states with proof or occurrence counts.
(= (rho:bag-successors $state)
   (let* (($rows (transform:step &rho "" (cons-atom $state ())))
          ($status (index-atom $rows (- (size-atom $rows) 1)))
          ($succs (foldl-atom $rows () $acc $row
                    (case $row
                      (((successor $next) (union-atom $acc (cons-atom $next ())))
                       ($other $acc))))))
     (case $status
       (((stepped (successors $n) (finished true))
         (if (== (size-atom $succs) $n)
           (Stepped $n $succs)
           (Outside count)))
        ((stepped $_n (finished false)) (Pending step))
        ($other (Outside step))))))

; Delegate all bag ordering and native alpha-equivalence checks directly
; to Relay's transform:order port (no second sorter or alpha-checker).
(= (rho:order $members $open) (transform:order $members $open))

(= (rho:ordered-members $members $open)
   (case (transform:order $members $open)
     (((CollectionOrder $perm) (map-atom $perm $i (index-atom $members $i)))
      ($other $other))))

(= (rho:alpha-tie $a $b $open)
   (and (== (transform:order (cons-atom $a (cons-atom $b ())) $open)
            (CollectionOrder (0 1)))
        (== (transform:order (cons-atom $b (cons-atom $a ())) $open)
            (CollectionOrder (0 1)))))

(= (rho:bag-members $term)
   (case $term
     (((Par $bag) (cdr-atom $bag))
      ($other (Outside bag)))))

(= (rho:status $r)
   (case $r
     (((Rejected $why $term) (Rejected $why))
      ($other (car-atom $other)))))

; 2. Five process families compared on syntax (==), native order permutation,
;    ordered carrier view, alpha-equivalence, and transform:step outcomes.
!(bind! &bag-a (quote (Par (bag (Send red y) (Get red (x. (Done env x))) z))))
!(bind! &bag-b (quote (Par (bag z (Get red (x. (Done env x))) (Send red y)))))
!(bind! &bag-alpha (quote (Par (bag (Send red y) (Get red (w. (Done env w))) z))))
!(bind! &bag-cap-a (quote (Par (bag (Send red y) (Get red (x. (Get blue (y. (Pair env x y))))) z))))
!(bind! &bag-cap-b (quote (Par (bag (Send red y) (Get red (w. (Get blue (u. (Pair env w u))))) z))))
!(bind! &bag-rep-a (quote (Par (bag (Send red y) (Send red y) (Get red (x. (Done env x))) z))))
!(bind! &bag-rep-b (quote (Par (bag (Send red y) z (Get red (x. (Done env x))) (Send red y)))))
!(bind! &bag-two-vals (quote (Par (bag (Send red y) (Send red t) (Get red (x. (Done env x))) z))))
!(bind! &bag-mismatch (quote (Par (bag (Send blue y) (Get red (x. (Done env x))) z))))
!(bind! &bag-alt-env (quote (Par (bag (Send red y) (Get red (x. (Done alt x))) z))))
!(bind! &scope-a (quote (Scope (e. (Par (bag (Send red y) (Get red (x. (Done e x))) z))))))
!(bind! &scope-b (quote (Scope (d. (Par (bag z (Get red (w. (Done d w))) (Send red y)))))))
!(bind! &scope-alt (quote (Scope (e. (Par (bag (Send red y) (Get red (x. (Done alt x))) z))))))

; Permuted bags: same step outcome and same carrier-ordered members,
; distinct raw syntax and distinct carrier-order permutations (slot provenance).
!(PermutedBags
   (== &bag-a &bag-b)
   (rho:order (rho:bag-members &bag-a) 0)
   (rho:order (rho:bag-members &bag-b) 0)
   (== (rho:ordered-members (rho:bag-members &bag-a) 0)
       (rho:ordered-members (rho:bag-members &bag-b) 0))
   (rho:bag-successors &bag-a)
   (== (rho:bag-successors &bag-a) (rho:bag-successors &bag-b)))

; Alpha variants and capture-avoiding substitution: raw syntax differs,
; native transform:order ties them, and transform:step preserves alpha equivalence
; while renaming inner y. -> y_1. to avoid capturing the sent value y.
!(let* (((Stepped $n1 ($next1)) (rho:bag-successors &bag-cap-a))
        ((Stepped $n2 ($next2)) (rho:bag-successors &bag-cap-b)))
   (AlphaAndCapture
     (== &bag-a &bag-alpha)
     (rho:alpha-tie (quote (Get red (x. (Done env x))))
                    (quote (Get red (w. (Done env w)))) 0)
     (== (rho:bag-successors &bag-a) (rho:bag-successors &bag-alpha))
     $next1
     $next2
     (== $next1 $next2)
     (rho:alpha-tie $next1 $next2 0)))

; Repeated sends vs distinct sends:
; Two identical (Send red y) occurrences yield 1 canonical successor state in
; transform:step (not 2!), while transform:order retains both distinct slots
; (indices 0 and 1 in bag-rep-a; indices 0 and 3 in bag-rep-b).
; Two distinct values (y vs t) yield 2 distinct successor states.
!(RepeatedSends
   (rho:bag-successors &bag-rep-a)
   (== (rho:bag-successors &bag-rep-a) (rho:bag-successors &bag-rep-b))
   (rho:order (rho:bag-members &bag-rep-a) 0)
   (rho:order (rho:bag-members &bag-rep-b) 0)
   (== (rho:ordered-members (rho:bag-members &bag-rep-a) 0)
       (rho:ordered-members (rho:bag-members &bag-rep-b) 0))
   (rho:bag-successors &bag-two-vals))

; Negative controls: mismatched channel (0 steps) and changed captured
; dependencies (free env -> alt, and bound Scope variable e -> free alt).
!(let* (((Stepped $na ($sa)) (rho:bag-successors &bag-a))
        ((Stepped $nb ($sb)) (rho:bag-successors &bag-alt-env))
        ((Stepped $n1 ($sc1)) (rho:bag-successors &scope-a))
        ((Stepped $n2 ($sc2)) (rho:bag-successors &scope-b))
        ((Stepped $n3 ($sc3)) (rho:bag-successors &scope-alt)))
   (MismatchAndCapturedDep
     (rho:bag-successors &bag-mismatch)
     (rho:bag-successors &bag-alt-env)
     (rho:alpha-tie $sa $sb 0)
     (rho:alpha-tie (quote (Get red (x. (Done env x))))
                    (quote (Get red (x. (Done alt x)))) 0)
     $sc1
     $sc2
     $sc3
     (== $sc1 $sc2)
     (rho:alpha-tie $sc1 $sc2 0)
     (rho:alpha-tie $sc1 $sc3 0)
     (rho:alpha-tie (quote (e. (Get red (x. (Done e x)))))
                    (quote (d. (Get red (w. (Done d w))))) 1)
     (rho:alpha-tie (quote (e. (Get red (x. (Done e x)))))
                    (quote (e. (Get red (x. (Done alt x))))) 1)))

; 3. Checked dependent preservation, proof-distinction, and BagSwap region
;    on an inhabited finite fragment of Send/Get parallel bags.
(: Chan (Inductive 0 (Sort 0) (Constructors (red Chan) (blue Chan))))
(: Val (Inductive 0 (Sort 0) (Constructors (val-y Val) (val-t Val))))
(: Env (Inductive 0 (Sort 0) (Constructors (env-main Env) (env-alt Env))))
(: Proc (Inductive 0 (Sort 0)
   (Constructors
     (send (Pi c Chan (Pi v Val Proc)))
     (get (Pi c Chan (Pi e Env Proc)))
     (done (Pi e Env (Pi v Val Proc))))))

(: Par2 (Inductive 0 (Sort 0)
   (Constructors (par (Pi l Proc (Pi r Proc Par2))))))
(: Par3 (Inductive 0 (Sort 0)
   (Constructors (par3 (Pi a Proc (Pi b Proc (Pi c Proc Par3)))))))

; Bag swap is a checked unary involution on Par2.
(: swap (Definition (Pi b Par2 Par2)
   (fn b (IndG Par2 (Params) (fn x Par2)
     (Cases (Case par (fn l (fn r (par r l))))) (Indices) b))))

(: swap-invol (Definition (Pi b Par2 (Id Par2 (Ref swap (Ref swap b)) b))
   (fn b (IndG Par2 (Params) (fn x (Id Par2 (Ref swap (Ref swap x)) x))
     (Cases (Case par (fn l (fn r (Refl (par l r)))))) (Indices) b))))

; Two-slot communication preserves slot-orientation proof distinctions (comm-lr vs comm-rl).
(: Comm (Inductive 0 (Pi b Par2 (Pi out Proc (Sort 0)))
   (Constructors
     (comm-lr (Pi c Chan (Pi v Val (Pi e Env
       (Comm (par (send c v) (get c e)) (done e v))))))
     (comm-rl (Pi c Chan (Pi v Val (Pi e Env
       (Comm (par (get c e) (send c v)) (done e v)))))))))

; Bag-swap preservation lemma: swapping a parallel bag preserves communication
; to the exact same substituted result while flipping the orientation proof.
(: swap-comm (Definition
   (Pi b Par2 (Pi out Proc (Pi p (Comm b out) (Comm (Ref swap b) out))))
   (fn b (fn out (fn p
     (IndG Comm (Params)
       (fn s (fn o (fn r (Comm (Ref swap s) o))))
       (Cases
         (Case comm-lr (fn c (fn v (fn e (comm-rl c v e)))))
         (Case comm-rl (fn c (fn v (fn e (comm-lr c v e))))))
       (Indices b out) p))))))

(: swap-comm-invol (Definition
   (Pi b Par2 (Pi out Proc (Pi p (Comm b out)
     (Id (Comm (Ref swap (Ref swap b)) out)
         (Ref swap-comm (Ref swap b) out (Ref swap-comm b out p))
         (J Par2 b (fn s Par2 (fn h (Id Par2 b s) (Comm s out)))
            p (Ref swap (Ref swap b)) (Ref sym Par2 (Ref swap (Ref swap b)) b (Ref swap-invol b)))))))
   (fn b (fn out (fn p
     (IndG Comm (Params)
       (fn s (fn o (fn r
         (Id (Comm (Ref swap (Ref swap s)) o)
             (Ref swap-comm (Ref swap s) o (Ref swap-comm s o r))
             (J Par2 s (fn u Par2 (fn h (Id Par2 s u) (Comm u o)))
                r (Ref swap (Ref swap s)) (Ref sym Par2 (Ref swap (Ref swap s)) s (Ref swap-invol s)))))))
       (Cases
         (Case comm-lr (fn c (fn v (fn e (Refl (comm-lr c v e))))))
         (Case comm-rl (fn c (fn v (fn e (Refl (comm-rl c v e)))))))
       (Indices b out) p))))))

; Repeated identical sends in a 3-slot bag yield the SAME post-step bag state
; via TWO provably distinct firing proofs (fire-first != fire-second).
(: Comm3 (Inductive 0 (Pi s Par3 (Pi out Par2 (Sort 0)))
   (Constructors
     (fire-first (Pi c Chan (Pi v Val (Pi w Val (Pi e Env
       (Comm3 (par3 (send c v) (send c w) (get c e))
              (par (done e v) (send c w))))))))
     (fire-second (Pi c Chan (Pi v Val (Pi w Val (Pi e Env
       (Comm3 (par3 (send c v) (send c w) (get c e))
              (par (done e w) (send c v)))))))))))

(: rep-bag3 (Definition Par3
   (par3 (send red val-y) (send red val-y) (get red env-main))))
(: rep-out2 (Definition Par2
   (par (done env-main val-y) (send red val-y))))
(: first-send-proof (Definition (Comm3 (Ref rep-bag3) (Ref rep-out2))
   (fire-first red val-y val-y env-main)))
(: second-send-proof (Definition (Comm3 (Ref rep-bag3) (Ref rep-out2))
   (fire-second red val-y val-y env-main)))

(: only-first-send (Definition (Pi p (Comm3 (Ref rep-bag3) (Ref rep-out2)) (Sort 0))
   (fn p (IndG Comm3 (Params) (fn s (fn o (fn r (Sort 0))))
     (Cases (Case fire-first (fn c (fn v (fn w (fn e End)))))
            (Case fire-second (fn c (fn v (fn w (fn e Void))))))
     (Indices (Ref rep-bag3) (Ref rep-out2)) p))))

(: distinct-send-proofs (Definition
   (Pi h (Id (Comm3 (Ref rep-bag3) (Ref rep-out2))
             (Ref first-send-proof) (Ref second-send-proof)) Void)
   (fn h (J (Comm3 (Ref rep-bag3) (Ref rep-out2)) (Ref first-send-proof)
     (fn p (Comm3 (Ref rep-bag3) (Ref rep-out2))
       (fn e (Id (Comm3 (Ref rep-bag3) (Ref rep-out2)) (Ref first-send-proof) p)
         (Ref only-first-send p)))
     end (Ref second-send-proof) h))))

; Constructive refutation of the mismatched-channel neighbour (blue vs red).
(: blue-ne-red (Definition (Pi p (Id Chan blue red) Void)
   (fn p (J Chan blue
     (fn c Chan (fn h (Id Chan blue c)
       (IndG Chan (Params) (fn x (Sort 0))
         (Cases (Case red Void) (Case blue End)) (Indices) c)))
     end red p))))

(: send-chan (Definition (Pi p Proc Chan)
   (fn p (IndG Proc (Params) (fn x Chan)
     (Cases (Case send (fn c (fn v c)))
            (Case get (fn c (fn e c)))
            (Case done (fn e (fn v red))))
     (Indices) p))))

(: par-left (Definition (Pi b Par2 Proc)
   (fn b (IndG Par2 (Params) (fn x Proc)
     (Cases (Case par (fn l (fn r l)))) (Indices) b))))

(: par-right (Definition (Pi b Par2 Proc)
   (fn b (IndG Par2 (Params) (fn x Proc)
     (Cases (Case par (fn l (fn r r)))) (Indices) b))))

(: mismatch-impossible (Definition
   (Pi p (Comm (par (send blue val-y) (get red env-main)) (done env-main val-y)) Void)
   (fn p (App
     (IndG Comm (Params)
       (fn s (fn o (fn r (Pi h (Id Par2 s (par (send blue val-y) (get red env-main))) Void))))
       (Cases
         (Case comm-lr (fn c (fn v (fn e (fn h
           (Ref blue-ne-red
             (J Par2 (par (send c v) (get c e))
               (fn u Par2 (fn k (Id Par2 (par (send c v) (get c e)) u)
                 (Id Chan (Ref send-chan (Ref par-left u)) (Ref send-chan (Ref par-right u)))))
               (Refl c) (par (send blue val-y) (get red env-main)) h)))))))
         (Case comm-rl (fn c (fn v (fn e (fn h
           (Ref blue-ne-red
             (J Par2 (par (get c e) (send c v))
               (fn u Par2 (fn k (Id Par2 (par (get c e) (send c v)) u)
                 (Id Chan (Ref send-chan (Ref par-left u)) (Ref send-chan (Ref par-right u)))))
               (Refl c) (par (send blue val-y) (get red env-main)) h))))))))
       (Indices (par (send blue val-y) (get red env-main)) (done env-main val-y)) p)
     (Refl (par (send blue val-y) (get red env-main)))))))

!(DependentFragment
   (type:normal (Ref swap-comm (par (send red val-y) (get red env-main))
                     (done env-main val-y) (comm-lr red val-y env-main)))
   (type:normal (Ref swap-comm-invol (par (send red val-y) (get red env-main))
                     (done env-main val-y) (comm-lr red val-y env-main)))
   (rho:status (type:equal (Comm3 (Ref rep-bag3) (Ref rep-out2))
                 (Ref first-send-proof) (Ref second-send-proof)))
   (rho:status (type:check (Refl (Ref first-send-proof))
                 (Id (Comm3 (Ref rep-bag3) (Ref rep-out2))
                     (Ref first-send-proof) (Ref second-send-proof))))
   (car-atom (type:infer (Ref distinct-send-proofs)))
   (car-atom (type:infer (Ref mismatch-impossible)))
   ; Refused neighbours: mismatched channel, changed captured env, unswapped proof, single swap
   (rho:status (type:check (comm-lr red val-y env-main)
                 (Comm (par (send blue val-y) (get red env-main)) (done env-main val-y))))
   (rho:status (type:check (comm-lr red val-y env-main)
                 (Comm (par (send red val-y) (get red env-main)) (done env-alt val-y))))
   (rho:status (type:check (comm-lr red val-y env-main)
                 (Comm (Ref swap (par (send red val-y) (get red env-main))) (done env-main val-y))))
   (rho:status (type:check (Refl (par (send red val-y) (get red env-main)))
                 (Id Par2 (par (send red val-y) (get red env-main))
                          (Ref swap (par (send red val-y) (get red env-main)))))))

; 4. Proof-local region licensing double bag-swap while refusing a single swap.
!(bind! &mod (region:freeze))
!(bind! &bag-region (region:open &mod BagSwap Par2 (quote (swap-invol))))
!(BagSwapRegion
   (car-atom &bag-region)
   (let (Derived $res $prf)
        (region:derive &mod &bag-region
          (quote (type:normal (fn b Par2 (Ref swap (Ref swap b))))))
     $res)
   (let (Derived $res $prf)
        (region:derive &mod &bag-region
          (quote (type:check (fn b Par2 (Refl b))
                    (Pi b Par2 (Id Par2 (Ref swap (Ref swap b)) b)))))
     (car-atom $res))
   (region:derive &mod &bag-region
     (quote (type:check (fn b Par2 (Refl b))
               (Pi b Par2 (Id Par2 (Ref swap b) b))))))

; Two proofs can inhabit the same fibre after transport. Even there
; an equality between them would give a proof of Void.
!(let* (((Derived (Checked $goal) $move)
         (region:derive &mod &bag-region
           (quote (type:transport (fn s Par2 (Comm3 (Ref rep-bag3) s))
                    (fn b Par2 b) (fn b Par2 (Ref swap (Ref swap b)))))))
        ($at (quote (App $move (Ref rep-out2))))
        ($left (quote (App $at (Ref first-send-proof))))
        ($right (quote (App $at (Ref second-send-proof))))
        ($target (quote (Comm3 (Ref rep-bag3) (Ref swap (Ref swap (Ref rep-out2)))))))
   (CarriedSends
     (car-atom (type:check $move $goal))
     (index-atom (type:normal $left) 2)
     (index-atom (type:normal $right) 2)
     (car-atom (type:check (Ref distinct-send-proofs) (Pi h (Id $target $left $right) Void)))
     (rho:status (type:check (Refl $left) (Id $target $left $right)))))

; 5. Install the input before offering an output. A single step
; consumes both. Compare it with the direct COMM rule on the same pair.
; The process inside the quote contains a binder. Changing its spelling
; preserves the channel. Moving the bound variable changes the channel.
(= (rho:pair-step $channel $destination $payload $reply)
   (let* (($get (quote (Get $channel $reply)))
          ($send (quote (Send $destination $payload)))
          ($activate (quote (await (name. (k. (clauses (take (Get name k))
                       (make (await (p. (clauses (take (Send name p)) (make (@apply k p))))))))))))
          (($how (successor $waiting) $done)
           (transform:step (quote ((step one))) "" (quote ($activate $get))))
          ($one (rho:bag-successors (quote (Par (bag $get $send idle)))))
          ($two (transform:step (quote ((step one))) "" (quote ($waiting $send idle)))))
     (case ($one $two)
       ((((Stepped 1 ((Par (bag idle $direct))))
          ($info (successor $delivered idle) (stepped (successors 1) (finished true))))
         (if (rho:alpha-tie $direct $delivered 0) (Communicated $direct) (Disagree $direct $delivered)))
        (((Stepped 0 ()) ($info (stepped (successors 0) (finished true)))) Quiet)
        ($other (Undecided $other))))))

!(rho:pair-step (quote (@ (Get (@ Nil) (x. (Send (@ x) Nil)))))
                (quote (@ (Get (@ Nil) (z. (Send (@ z) Nil)))))
                (quote (Send (@ Nil) Nil))
                (quote (y. (Send (@ y) y))))
!(rho:pair-step (quote (@ (Get (@ Nil) (x. (Send (@ x) Nil)))))
                (quote (@ (Get (@ Nil) (z. (Send (@ Nil) z)))))
                (quote (Send (@ Nil) Nil))
                (quote (y. (Send (@ y) y))))
