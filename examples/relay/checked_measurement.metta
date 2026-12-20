; Two different kinds of response. A switch is a persistent vote.
; A measurement is a consumable natural with a checked predecessor.
!(import! &self relay_sessions)
!(import! &self relay_gates)

(: Channel (Inductive 0 (Sort 0) (Constructors (ready Channel) (reading Channel))))
(: Positive (Definition (Pi x Nat (Sort 0))
   (fn x (Sigma n Nat (Id Nat (succ n) x)))))
(: Sample (Definition (Sort 0) (Sigma x Nat (Ref Positive x))))
(: Answer (Definition (Pi c Channel (Sort 0))
   (fn c (IndG Channel (Params) (fn _ (Sort 0))
     (Cases (Case ready Vote) (Case reading (Ref Sample))) (Indices) c))))
(: reply-type (Definition (Pi q (Access Channel) (Sort 0))
   (fn q (Ref Answer (Ref key-of Channel q)))))
(: possible (Definition (Pi c Channel (List (Ref Answer c)))
   (fn c (IndG Channel (Params) (fn k (List (Ref Answer k)))
     (Cases
       (Case ready (cons Vote pass (cons Vote veto (nil Vote))))
       (Case reading (cons (Ref Sample)
          (Pair (succ zero) (Pair zero (Refl (succ zero))))
          (nil (Ref Sample)))))
     (Indices) c))))

(: measure (Definition (Program (Access Channel) (Ref reply-type) Nat)
   (AskFor (Access Channel) (Ref reply-type) Nat (spend Channel reading)
     (fn observation (Return (Access Channel) (Ref reply-type) Nat (Fst observation))))))
(: follow (Definition (Pi v Vote (Program (Access Channel) (Ref reply-type) Nat))
   (fn v (IndG Vote (Params) (fn w (Program (Access Channel) (Ref reply-type) Nat))
     (Cases (Case pass (Ref measure)) (Case veto (Fail (Access Channel) (Ref reply-type) Nat)))
     (Indices) v))))
(: trial (Definition (Program (Access Channel) (Ref reply-type) Nat)
   (AskFor (Access Channel) (Ref reply-type) Nat (look Channel ready) (Ref follow))))
(: always-positive (Definition
   (Ref AllResults (Access Channel) (Ref reply-type) Nat (Ref Positive) (Ref trial))
   (fn v (IndG Vote (Params)
     (fn w (Ref AllResults (Access Channel) (Ref reply-type) Nat (Ref Positive) (Ref follow w)))
     (Cases (Case pass (fn observation (Snd observation))) (Case veto ()))
     (Indices) v))))

(= (experiment $menu)
   (quote (Session Channel (Ref Answer) Nat (Ref Positive) $menu (Ref trial) (Ref always-positive))))

!(car-atom (type:infer (Ref always-positive)))
!(let (Requires $obligation $rule) (session:compile lab (experiment (quote (Ref possible)))) $rule)
!(bind! &desk (world:new (quote ((Start lab) (Reply lab ready pass)
     (Reply lab reading (Pair (succ zero) (Pair zero (Refl (succ zero)))))))))
!(bind! &grant (session:grant &desk lab (experiment (quote (Ref possible)))))
!(let (Offers $p) (propose &grant) (commit &grant $p))
!(world:facts &desk)
; A zero measurement would require a predecessor of zero. The first
; projection alone is not evidence that the observation is positive.
!(car-atom (type:check (Pair zero (Pair zero (Refl zero))) (Ref Sample)))
!(bind! &bad (world:new (quote ((Start lab) (Reply lab ready pass)
     (Reply lab reading (Pair zero (Pair zero (Refl zero))))))))
!(bind! &no (session:grant &bad lab (experiment (quote (Ref possible)))))
!(propose &no)
!(world:facts &bad)

; A second observation includes the evidence as part of the output.
!(bind! &archive (world:new (quote ((Start lab) (Reply lab ready pass)
     (Reply lab reading (Pair (succ zero) (Pair zero (Refl (succ zero)))))))))
!(bind! &save (session:grant &archive lab
     (session:with-reasons (experiment (quote (Ref possible))))))
!(let (Offers $p) (propose &save) (commit &save $p))
!(let ((Reply lab ready pass) (Returned lab 0 (Pair $n $h))) (world:facts &archive)
     (car-atom (type:check $h (Ref Positive $n))))
