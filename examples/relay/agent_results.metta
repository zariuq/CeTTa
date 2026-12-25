!(import! &self policy)
!(import! &self policy (approve decide here pass veto Vote))
!(import! &self results (AllResults certify-results))
!(import! &self formation (kernel:review))
!(import! &self empty (Void))
!(import! &self hedberg (Excluded Found))
!(import! &self lists (cons List nil))
!(import! &self effects (AskFor Choose handle Program Return))

(: Action (Inductive 0 (Sort 0) (Constructors (draft Action) (revise Action) (send Action))))
(: local-only (Definition (Pi x Action Vote)
  (fn x (IndG Action (Params) (fn a Vote)
    (Cases (Case draft pass) (Case revise pass) (Case send veto)) (Indices) x))))
(: rules (Definition (List (Pi s Action Vote))
  (cons (Pi s Action Vote) (Ref local-only) (nil (Pi s Action Vote)))))
(: AllowedAction (Definition (Pi a Action (Sort 0))
  (fn a (Id Vote (Ref decide Action a (Ref rules)) pass))))

; An outside answer can affect the decision. It cannot grant an exception.
(: suggest (Definition (Pi feedback Vote Action)
  (fn feedback (IndG Vote (Params) (fn v Action)
    (Cases (Case pass draft) (Case veto revise)) (Indices) feedback))))
(: plan (Definition (Program Nat (fn i Vote) Action)
  (Choose Nat (fn i Vote) Action
    (Return Nat (fn i Vote) Action draft)
    (AskFor Nat (fn i Vote) Action zero
      (fn reply (Return Nat (fn i Vote) Action (Ref suggest reply)))))))
(: reasons (Definition
  (Ref AllResults Nat (fn i Vote) Action (Ref AllowedAction) (Ref plan))
  (Pair (Refl pass)
    (fn v (IndG Vote (Params) (fn answer (Ref AllowedAction (Ref suggest answer)))
      (Cases (Case pass (Refl pass)) (Case veto (Refl pass))) (Indices) v)))))
(: reviewed-plan (Definition
  (Program Nat (fn i Vote) (Sigma a Action (Ref AllowedAction a)))
  (Ref certify-results Nat (fn i Vote) Action (Ref AllowedAction) (Ref plan) (Ref reasons))))

; Asking the same question twice. The constant responders below
; both return draft, but independent replies also reach send.
(: combine (Definition (Pi x Vote (Pi y Vote Action))
  (fn x (fn y (IndG Vote (Params) (fn v Action)
    (Cases
      (Case pass (IndG Vote (Params) (fn w Action)
        (Cases (Case pass draft) (Case veto send)) (Indices) y))
      (Case veto (IndG Vote (Params) (fn w Action)
        (Cases (Case pass send) (Case veto draft)) (Indices) y)))
    (Indices) x)))))
(: ask-twice (Definition (Program Nat (fn i Vote) Action)
  (AskFor Nat (fn i Vote) Action zero (fn x
    (AskFor Nat (fn i Vote) Action zero (fn y
      (Return Nat (fn i Vote) Action (Ref combine x y))))))))

; A counterexample to the universal claim, not a failed search for a proof.
(: mixed-refutation (Definition
  (Pi all (Ref AllResults Nat (fn i Vote) Action (Ref AllowedAction) (Ref ask-twice))
      (Pi A (Sort 0) A))
  (fn all (App (Snd (Ref approve Action send (Ref rules) (App (App all pass) veto)))
           (here Action send (Ref local-only) (nil (Pi s Action Vote)) (Refl veto))))))
(= (feedback zero) (amb pass veto))
!(handle feedback (quote (Ref plan)))
!(handle feedback (quote (Ref reviewed-plan)))
!(handle missing (quote (Ref reviewed-plan)))

(= (always-yes zero) pass)
(= (always-no zero) veto)
!(handle always-yes (quote (Ref ask-twice)))
!(handle always-no (quote (Ref ask-twice)))
!(handle feedback (quote (Ref ask-twice)))
!(type:normal (Ref decide Action (Ref combine pass veto) (Ref rules)))
!(case (type:infer (Ref mixed-refutation))
   (((Typed $T) Refuted) ($other $other)))

; The search may propose a result. Only the owner can issue a grant.
(= (allow-local $owner (Result (Pair $a $yes)))
   (world:grant $owner (policy:with-proof Action $a (quote (Ref rules)) $yes
     (quote (Rule (take (Open)) (Chosen $a))))))
!(bind! &queue (world:new (quote ((Open)))))
!(bind! &options (search (handle feedback (quote (Ref reviewed-plan)))))
!(bind! &grant (let (Page ($choice) $status) (take &options 1)
                  (allow-local &queue $choice)))
!(commit &grant (propose &grant))
!(take &options 3)
!(case (allow-local &queue (quote (Result (Pair send (Refl pass)))))
    (((Rejected $why $q) (Refused $why)) ($other $other)))
!(world:facts &queue)

; The host may install an independent checker. Keep the two claims
; separate, ignoring the producer's suggested type in each answer.
(= (ask-kernel $subject $proof $T)
  (case (kernel:review host:relay-kernel "kernel" (quote ((Has $proof $T))))
    (((Audited $who ((Receipt $id $result))) (Reviewed $subject $result))
     ($other $other))))
(= (submit-plan $name)
  (let $claim (quote (Ref AllResults Nat (fn i Vote) Action (Ref AllowedAction) (Ref $name)))
    (case (policy:audit Nat Action (quote (Ref rules)) (quote (Ref $name)))
      (((Found $T $proof) (ask-kernel (AllLocal $name) $proof $claim))
       ((Excluded $T $proof) (ask-kernel (Refutation $name) $proof (quote (Pi all $claim Void))))
       ($other (NotEstablished $other))))))
!(submit-plan plan)
!(submit-plan ask-twice)
