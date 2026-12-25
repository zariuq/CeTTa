; The second opinion is needed only if the first observer declines.
; The rule is a checked program, not a list of manually written paths.
!(import! &self session)
!(import! &self session (Access spend))
!(import! &self policy)
!(import! &self policy (decide pass veto Vote))
!(import! &self trail)
!(import! &self hedberg (Excluded Found))
!(import! &self lists (cons List nil))
!(import-as! &self mathematics math)
!(import! &self effects (AskFor Program Return))
(: Choice (Inductive 0 (Sort 0)
     (Constructors (use-first Choice) (use-other Choice) (wait-here Choice) (send-away Choice))))
(: keep-local (Definition (Pi x Choice Vote)
   (fn x (IndG Choice (Params) (fn a Vote)
     (Cases (Case use-first pass) (Case use-other pass) (Case wait-here pass) (Case send-away veto))
     (Indices) x))))
(: safety (Definition (List (Pi s Choice Vote))
   (cons (Pi s Choice Vote) (Ref keep-local) (nil (Pi s Choice Vote)))))
(: allowed (Definition (Pi x Choice (Sort 0))
   (fn x (Id Vote (Ref decide Choice x (Ref safety)) pass))))
(: replies (Definition (Pi k Nat (List Vote))
   (fn k (cons Vote pass (cons Vote veto (nil Vote))))))
(: ask-other (Definition (Program (Access Nat) (fn q Vote) Choice)
   (AskFor (Access Nat) (fn q Vote) Choice (spend Nat (succ zero)) (fn w
      (IndG Vote (Params) (fn v (Program (Access Nat) (fn q Vote) Choice))
       (Cases
         (Case pass (Return (Access Nat) (fn q Vote) Choice use-other))
         (Case veto (Return (Access Nat) (fn q Vote) Choice wait-here)))
       (Indices) w)))))
(: local-plan (Definition (Program (Access Nat) (fn q Vote) Choice)
   (AskFor (Access Nat) (fn q Vote) Choice (spend Nat zero) (fn v
      (IndG Vote (Params) (fn w (Program (Access Nat) (fn q Vote) Choice))
        (Cases (Case pass (Return (Access Nat) (fn q Vote) Choice use-first))
               (Case veto (Ref ask-other)))
        (Indices) v)))))

; A menu cannot hide the possibility of sending. This plan has
; an ordinary return type but no proof of the local-only policy.
(: open-plan (Definition (Program (Access Nat) (fn q Vote) Choice)
   (AskFor (Access Nat) (fn q Vote) Choice (spend Nat zero) (fn v
      (IndG Vote (Params) (fn w (Program (Access Nat) (fn q Vote) Choice))
        (Cases (Case pass (Return (Access Nat) (fn q Vote) Choice use-first))
               (Case veto (Return (Access Nat) (fn q Vote) Choice send-away)))
        (Indices) v)))))

(= (try-local $plan $options)
   (case (policy:audit (quote (Access Nat)) Choice (quote (Ref safety)) $plan)
      (((Found $t $proof) (quote (Session Nat (fn i Vote) Choice (Ref allowed) $options $plan $proof)))
       ((Excluded $t $why) (quote (Excluded $t $why)))
       ($other (NotDecided $other)))))
(= (local-session) (try-local (quote (Ref local-plan)) (quote (Ref replies))))

!(car-atom (try-local (quote (Ref open-plan)) (quote (fn k (cons Vote pass (nil Vote))))))
!(let (Requires $reason (Transform $rules $view)) (session:compile task (local-session))
      (cdr-atom $rules))

; A decline alone consumes nothing; the next question has no reply.
!(bind! &desk (world:recorded (quote ((Start task) (Reply task zero veto)))))
!(bind! &handle (session:grant &desk task (local-session)))
!(propose &handle)
!(world:facts &desk)
!(bind! &arrival (world:grant &desk
    (quote (Rule (read (Start task)) (Reply task (succ zero) pass)))))
!(commit &arrival (propose &arrival))
!(bind! &offer (let (Offers $p) (propose &handle) $p))
!(preview &offer)
!(world:revoke &desk &handle)
!(commit &handle &offer)
!(world:facts &desk)
!(bind! &fresh (session:grant &desk task (local-session)))
!(commit &fresh &offer)
!(let (Offers $p) (propose &fresh) (commit &fresh $p))
!(world:facts &desk)

; A selected route: keep a copyable, typed prefix and supply
; choices at the prompt. No world is needed to explore either side.
!(bind! &session (local-session))
!(bind! &schema (math:freeze))
!(bind! &first (trail:start &schema &session))
!(trail:pending &first)
!(let (Complete $path $events $answer) (trail:finish (trail:advance &first (At 0))) $answer)
!(bind! &later (trail:advance &first (At 1)))
!(trail:pending &later)
!(bind! &chosen (trail:finish (trail:advance &later (At 0))))
!(let (Complete $path $events $answer) &chosen $answer)
!(let (Complete $path $events $answer) (trail:finish (trail:advance &later (At 1))) $answer)
!(trail:finish (trail:resume &first (quote ((At 0) (At 1)))))

; A path can become an offer only against the live messages.
!(bind! &field (world:new (quote ((Start task) (Reply task zero veto)
                                 (Reply task (succ zero) pass)))))
!(bind! &permit (let (Complete $p $events $answer) &chosen (trail:grant &field task &session $p)))
!(let (Offers $p) (propose &permit) (commit &permit $p))
!(propose &permit)
