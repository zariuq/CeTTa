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
