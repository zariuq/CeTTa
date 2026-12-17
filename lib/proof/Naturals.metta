; Bound the size of the result before evaluating a power. A client
; supplies its own accounting function. Base zero and base one cost
; no work proportional to the exponent.
!(import! &self integer)

(= (proof:power $base $exponent $charge)
   (if (== $exponent 0) 1
       (if (<= $base 1) $base
           (let true ($charge (* $exponent (integer:bit-length $base)))
             (pow-math $base $exponent)))))
