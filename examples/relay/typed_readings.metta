(: warmer (-> Nat Nat))
(= (warmer $x) (+ $x 1))

!(warmer 7)
!(type:infer (warmer 7))
!(type:check (warmer 7) Bool)

(temperature north 8)
(temperature south 5)
(temperature east 8)

!(match &self (temperature $place $value) $value)
!(transform &self (temperature $place $value) (warmer $value))

; So far we know how to correct a reading of 8.
(= (calibrate 8) 9)

(: report (-> Nat Atom))
(= (report $value) (reading $value))
(= (report $value) (audit $value))

!(report (calibrate 8))
; The caller has a contract, but calibrate has no declared result yet.
!(bind! &job (work:live
    (let* (($_ (add-atom &self started))
           ($known (calibrate 8))
           ($held (calibrate 3))
           ($out (report (calibrate 5))))
        (Samples $known $held $out))))
!(take &job 4)

; Adding a different conversion leaves the job at the same step.
!(bind! &front (work:view &job))
(= (fahrenheit $c) (+ (/ (* $c 9) 5) 32))
!(take &job 4)
!(== &front (work:view &job))

; This one changes calibrate, but leaves all three observations intact.
(= (calibrate 1) 2)
!(take &job 4)

(: calibrate (-> Nat Nat))
!(take &job 4)
!(count (reify (match &self started yes)))
!(type:check (calibrate 5) Nat)

(= (calibrate 5) 6)
!(report (calibrate 5))
