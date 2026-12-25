!(import! &self policy)
!(import! &self policy (decide locate pass veto veto-holds Vote))
!(import! &self lists (cons nil))

; A private draft is allowed, but sending it requires consent.
(: Request (Inductive 0 (Sort 0) (Constructors (draft Request) (send Request))))
(: consent (Definition (Pi x Request Vote)
  (fn x (IndG Request (Params) (fn s Vote)
         (Cases (Case draft pass) (Case send veto)) (Indices) x))))

!(bind! &gates (quote
  (cons (Pi s Request Vote) (fn s pass)
    (cons (Pi s Request Vote) (Ref consent) (nil (Pi s Request Vote))))))
!(bind! &changed (quote
  (cons (Pi s Request Vote) (fn s veto)
    (cons (Pi s Request Vote) (fn s pass) (nil (Pi s Request Vote))))))

!(let $gs &gates (Ref decide Request draft $gs))
!(let $gs &gates (Ref decide Request send $gs))
!(policy:review Request draft &gates)
!(policy:review Request send &gates)
!(policy:review Request send &changed)

; A witness at the wrong index must fail even though both policies veto.
!(let $gs &gates (bind! &saved (Ref locate Request send $gs (Refl veto))))
!(policy:replay Request send &gates &saved)
!(policy:replay Request draft &gates &saved)
!(policy:replay Request send &changed &saved)
!(policy:review Request draft (quote (nil (Pi s Request Vote))))
!(let* (($gs &gates) ($reason &saved)) (type:normal (Ref veto-holds Request send $gs $reason)))
