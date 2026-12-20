; Two accounts use the same observations. Which could replace which?
!(import! &self relay_stocks)
(= (paired) (Either (Both (Given A) (Given B)) (Both (Given C) (Given D))))
(= (crossed) (Either (Both (Given A) (Given C)) (Both (Given B) (Given D))))
!(stock:replay (paired) (crossed) (Withdraw ()))
!(stock:replay (paired) (crossed) (Withdraw (A B)))
!(stock:observe (paired) (C D) 5000)
!(stock:observe (crossed) (C D) 5000)
!(let $edit (stock:replace (paired) (crossed) 5000)
    (Experiment $edit (stock:replay (paired) (crossed) $edit)))
!(let $edit (stock:replace (crossed) (paired) 5000)
    (Experiment $edit (stock:replay (crossed) (paired) $edit)))

; A new dependency changes the result of withdrawing just that link.
(= (calibrated) (Via calibration (paired)))
!(stock:replace (paired) (calibrated) 5000)
!(stock:replace (calibrated) (paired) 5000)
!(stock:replay (paired) (calibrated) (Withdraw (calibration)))

; Two paths are not two independent observations.
(= (twice-reported) (Either (paired) (paired)))
!(stock:replace (paired) (twice-reported) 5000)
!(stock:replace (twice-reported) (paired) 5000)
!(stock:replay (paired) (twice-reported) (Withdraw ()))

; Incomplete information and a depleted search budget.
!(stock:replace (paired) (Given B) 0)
!(stock:replace (paired) (Unfinished B) 5000)
