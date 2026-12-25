; The test writes missing.metta after the first attempt.
(Started)
(= (unfinished:before) 1)
!(import! &self missing)
(= (unfinished:after) (missing:from-missing))
