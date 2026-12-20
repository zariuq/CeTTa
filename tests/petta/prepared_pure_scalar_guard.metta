; A source-authored scalar guard may refine overlapping equations before the
; deterministic prepared body runs.  The exact equation owns zero; the guarded
; recursive equation owns every positive integer.
(= (guarded-count 0) done)
(= (guarded-count $n)
   (if (> $n 0)
       (guarded-count (- $n 1))
       (empty)))
!(guarded-count 1000)

; The symmetric orientation is equally admissible: a false condition selects
; the nonzero branch when the authored true branch is choice zero.
(= (guarded-nonpositive $n)
   (if (> $n 0) (empty) nonpositive))
!(guarded-nonpositive 0)
; A refuted sole equation has no answer.  It must not turn choice zero into data.
!(guarded-nonpositive 1)

; Two surviving guarded equations remain nondeterministic.  Whole-program
; fallback preserves equal occurrence multiplicity rather than committing one.
(= (guarded-duplicate $n) (if (> $n 0) same (empty)))
(= (guarded-duplicate $n) (if (> $n 0) same (empty)))
!(guarded-duplicate 1)

; A nested pattern is outside the scalar-guard certificate.  The canonical
; matcher remains authoritative and still returns the correct binding.
(= (guarded-nested (Box $n))
   (if (> $n 0) $n (empty)))
!(guarded-nested (Box 2))

; Computed guard operands are likewise outside the bounded slot observer.
; Canonical evaluation remains exact.
(= (guarded-computed $n)
   (if (> (+ $n 0) 0) computed (empty)))
!(guarded-computed 1)

; A missing element gives no answer, even inside a predicate. A present
; element that differs from the key still selects the false branch.
(= (guarded-index $xs $i) (index-atom $xs $i))
(= (guarded-equal $xs $i $v) (== $v (index-atom $xs $i)))
(= (guarded-lookup $xs $i $v)
   (if (== $v (index-atom $xs $i)) found different))
(= (guarded-use $xs $i $v) (if (== $v (guarded-index $xs $i)) found different))
!(collapse (guarded-index (32 41) -1))
!(collapse (guarded-index (32 41) 2))
!(collapse (guarded-equal (32 41) 2 41))
!(collapse (guarded-lookup (32 41) -1 41))
!(collapse (guarded-use () 0 41))
!(collapse (guarded-lookup (32 41) 1 41))
!(collapse (guarded-lookup (32 41) 0 41))
!(collapse (guarded-use (32 41) 1 41))
!(collapse (guarded-use (32 41) 0 41))
!(collapse (guarded-index (() 41) 0))
!(collapse (guarded-index (false 41) 0))
!(collapse (superpose ((guarded-index (32 41) 1) (guarded-index (32 41) 2)
                       (guarded-index (32 41) 1))))
