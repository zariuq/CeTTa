!(import! &self policy)
!(import! &self policy (pass veto Vote))
!(import! &self lists (cons nil))
; Both the policy and the outgoing record use the same request.
(: Request (Inductive 0 (Sort 0) (Constructors (draft Request) (send Request))))
(: review (Definition (Pi x Request Vote) (fn x pass)))
!(bind! &board (world:recorded (quote ((Waiting send)))))
!(bind! &policy (quote (cons (Pi s Request Vote) (fn s pass)
                 (cons (Pi s Request Vote) (Ref review) (nil (Pi s Request Vote))))))
(= (delegate $owner $request)
   (policy:grant $owner Request $request &policy
     (quote (Rule (take (Waiting $request)) (Sent $request)))))

!(policy:review Request send &policy)
!(bind! &permit (delegate &board send))
!(bind! &pending (propose &permit))
!(preview &pending)

; A new interpretation forbids sending. The private queue did not change.
!(remove-atom &self (quote (: review (Definition (Pi x Request Vote) (fn x pass)))))
!(add-atom &self (quote (: review (Definition (Pi x Request Vote) (fn x veto)))))
!(policy:review Request send &policy)
!(commit &permit &pending)
!(world:facts &board)
!(case (delegate &board send) (((Rejected $reason $premise) (NoGrant $reason))))

; Restoring the original text does not renew the old permit.
!(remove-atom &self (quote (: review (Definition (Pi x Request Vote) (fn x veto)))))
!(add-atom &self (quote (: review (Definition (Pi x Request Vote) (fn x pass)))))
!(policy:review Request send &policy)
!(commit &permit &pending)
!(bind! &fresh (delegate &board send))
!(commit &fresh &pending)
!(bind! &next (propose &fresh))
!(add-atom &self (quote (Note draft)))
!(commit &fresh &next)
!(commit &fresh &next)
!(world:facts &board)
