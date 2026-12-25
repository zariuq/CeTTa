; The agent collects two samples per round. Once it starts processing
; one per round the backlog still grows. An early prefix is not a proof.
!(import! &self orbit)
!(import! &self relation)
!(bind! &queue (fn q (if (<= q 2) (+ q 2) (+ (- q 1) 2))))
!(bind! &worker (method:prepare &queue))
!(orbit:find &queue 0 2)
!(bind! &model (orbit:find &queue 0 3))
!(orbit:review &worker 0 &model)
!(orbit:contains &model Visited 3 8)
!(orbit:contains &model Visited 1000000000000000000000 0)
!(orbit:check &queue 0 (Orbit (0 1) 4 1 1))
!(bind! &question (orbit:article &queue &worker 0 &model))
!(orbit:audit host:integer-region "integer" &question)

; Each pending hypothesis is replaced by two successors, and one new
; hypothesis arrives. The frontier sizes are 0,1,3,7,15,..., not all Nat.
!(bind! &branch (fn n (+ (* n 2) 1)))
!(bind! &grow (method:prepare &branch))
!(bind! &sizes (orbit:find &branch 0 1))
!(orbit:review &grow 0 &sizes)
!(orbit:contains &sizes Carrier 2 4)
!(orbit:contains &sizes Visited 2 4)
!(orbit:contains &sizes Visited 7 1)
!(orbit:contains &sizes Visited 7 4)
!(bind! &sample (orbit:sample &grow 0 &sizes 4 100))
!(relation:at &sample 3 7)
!(relation:at &sample 4 15)
!(App &grow 7)
!(App &grow 9223372036854775807)
!(orbit:audit host:integer-region "integer" (orbit:article &branch &grow 0 &sizes))

; Neither a long trend nor a program with a different threshold may
; inherit a prior proof. A change to a primitive can stale the method too.
!(bind! &reset (fn n (if (< n 1000) (+ n 1) 0)))
!(orbit:find &reset 0 64)
!(orbit:check &reset 0 (Orbit () 0 1 1))
!(bind! + -)
!(orbit:review &grow 0 &sizes)
