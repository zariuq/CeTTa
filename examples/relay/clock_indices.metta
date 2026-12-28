; A clock indexed by a function and a proof about that very function.
; The case uses the function at zero. The requested first step must
; keep the application, not evaluate it at its present implementation.
!(import! &self interface)

(= (workshop $next)
   (module:install (quote (Source
     (Record (: Clock
       (Inductive 0 (Pi tick (Pi i Nat Nat)
                      (Pi witness (Id (Pi i Nat Nat) tick tick) (Sort 0)))
          (Constructors (start (Pi tick (Pi i Nat Nat)
                                 (Clock tick (Refl tick))))))))
     (Record (: pace (Definition (Pi i Nat Nat) $next)))
     (Record (: twin (Definition (Pi i Nat Nat) (fn i (succ i)))))))))

!(bind! &today (workshop (quote (fn i (succ i)))))
!(bind! &later (workshop (quote (fn i (succ (succ i))))))
(= (read-clock $tick)
   (quote (IndG Clock (Params) (fn f (fn p (fn c Nat)))
     (Cases (Case start (fn f (App f zero))))
     (Indices $tick (Refl $tick))
     (start (Ref pace)))))

!(bind! &call (read-clock (quote (fn i Nat (App (Ref pace) i)))))
!(bind! &other (read-clock (quote (fn i Nat (App (Ref twin) i)))))
!(bind! &proof (interface:layer &today &call (Using ()) 2000000))

; A change to pace preserves the step, but not the reading.
!(let* (((Layer $sig $term $T $out $reason) &proof)
        ($again (interface:carry-layer &today &later &call &proof 2000000))
        ($q (quote (type:normal $term))))
   (ClockStep $out (== &proof (interface:replay-layer &today &call &proof 2000000))
     (car-atom $again) (module:query &today $q) (module:query &later $q)))

; Today the two definitions agree. Unlike eta, this comparison needs
; their bodies. Tomorrow even the source application is ill typed.
!(let* (($hidden (interface:layer &today &other (Using ()) 2000000))
        ($one (interface:layer &today &other (Using (pace)) 2000000))
        ($both (interface:layer &today &other (Using (pace twin)) 2000000))
        ($carry (interface:carry-layer &today &later &other $both 2000000)))
   (Bodies (car-atom $hidden) (car-atom $one) (car-atom $both) (car-atom $carry)))

; The rule itself is provable without disclosing the reading.
!(let* (($call &call)
        ($q (quote (Has (Refl (App (Ref pace) zero)) (Id Nat $call (App (Ref pace) zero)))))
        ($p (interface:translate-one &today $q (Using ()) 4000000)))
   (Law (car-atom $p)
     (== $p (interface:replay &today $q $p 4000000))))
