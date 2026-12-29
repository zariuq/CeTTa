!(include "ownership.metta")

(Block right ((new p = 0) (lend p as l) (back l) (write p 2) (free p)))

!(run-memory right)
