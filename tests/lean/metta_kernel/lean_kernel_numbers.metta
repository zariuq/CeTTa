; The values of the operations on literals against Lean's own. The operands are listed with
; the last one first, as in a step.
!(import! &self "lean_kernel_writer.metta")
!(start)

(= (value-from-lean $name $operands $value)
   (let $found (kernel:value $name $operands)
     (verdict ($name $operands) (== $found $value))))
!(import! &self "data/random_numbers.metta")

!(refused "an operation that is none" (collapse (kernel:value pred (1 2))))
!(refused "a logarithm of two numbers" (collapse (kernel:value log2 (1 2))))
!(refused "an addition of one number" (collapse (kernel:value add (1))))
!(refused "an addition of three" (collapse (kernel:value add (1 2 3))))
!(holds "a shift that leaves nothing, by more places than any number has"
  (collapse (== (kernel:value shiftRight (100000000000000000000 5)) (lit 0))))
!(holds "decimal digits" (collapse (== (kernel:decimal 1234567890) "1234567890")))
!(holds "the digit zero" (collapse (== (kernel:decimal 0) "0")))
!(summary numbers)
