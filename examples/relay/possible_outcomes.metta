; Three routes can return zero. Looking at a message leaves it
; available, so doing nothing already covers both extra readings.
!(import! &self outcome)
!(import! &self policy (pass veto Vote))
!(import! &self lists (cons nil))
!(import! &self effects (AskFor Choose Return))
!(import! &self session)
!(import! &self session (Access look spend))
(= (permitted $client $choices)
   (quote (Session Nat (fn i Vote) Nat (fn value (Id Nat value zero)) $choices $client
             (Pair (Refl zero) (fn v (Refl zero))))))
!(bind! &safe (quote (Return (Access Nat) (fn q Vote) Nat zero)))
!(bind! &ping (let $p &safe (quote
   (AskFor (Access Nat) (fn q Vote) Nat (look Nat zero) (fn r $p)))))
!(bind! &menu (quote (fn k (cons Vote pass (cons Vote veto (nil Vote))))))
!(bind! &combined (let* (($early &safe) ($later &ping))
   (permitted (quote (Choose (Access Nat) (fn q Vote) Nat $early $later)) &menu)))
!(let (Requires $p (Transform $body $projection)) (session:compile task &combined) $body)
!(let (Requires $p (Transform $body $projection)) (outcome:compile task &combined) $body)
!(bind! &w (world:new (quote ((Start task) (Reply task zero pass) (Reply task zero veto)))))
!(bind! &g (session:grant &w task &combined))
!(bind! &small (outcome:grant &w task &combined))
!(let $offers (propose &g) (map-atom (cdr-atom $offers) $p (preview $p)))
!(let (Offers $p) (propose &small) (commit &small $p))
!(world:facts &w)

; Consumption changes the residual bag even though it returns the
; same visible number. All three possibilities must now survive.
!(bind! &consuming (let $p &safe (quote
   (AskFor (Access Nat) (fn q Vote) Nat (spend Nat zero) (fn r $p)))))
!(bind! &alternative (let* (($early &safe) ($later &consuming))
   (permitted (quote (Choose (Access Nat) (fn q Vote) Nat $early $later)) &menu)))
!(let (Requires $p (Transform $body $projection)) (outcome:compile task &alternative)
   (Candidates (size-atom (cdr-atom $body))))
