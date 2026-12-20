!(import! &self relay_skill)
!(bind! &idea (skill:fit (quote (1 1 2 3 5 8 13 21)) 4))
!(bind! &theory (skill:admit &idea))
!(skill:query &theory 8)
!(skill:revise &theory 35)
!(skill:evidence &theory)
!(bind! &procedure (skill:prepare &theory))
!(skill:apply &procedure 30)
!(skill:stats &procedure)
!(let $img (skill:image &theory) (module:query (image:load $img) (quote (sequence 10))))
!(let (Continues $progress) (skill:revise &theory 34) (skill:evidence $progress))

; The same local name in the invoking theory still has its own meaning.
(= (sequence $n) (Personal $n))
!(sequence 8)
!(skill:query &theory 8)
!(skill:apply &procedure 8)
!(skill:admit (Candidate (quote (1 1 2 3 5)) (Recurrence (quote (1 1)) (quote (0 1 2)))))
!(skill:fit (quote (1 3 2 4 3 6 2 4 1 4 7 11 3 7 11 8)) 4)
!(learn:fit (quote (32 16 8 4 2)) 1)

; Four initial zeroes then four ones do not determine the ninth
; observation for arbitrary affine rules of order four.
(= (sample) (quote (0 0 0 0 1 1 1 1)))
(= (echo $slope) (Recurrence (quote (0 0 0 0)) (1 $slope 0 0 0)))
!(learn:check (echo 0) (sample))
!(learn:check (echo 1) (sample))
!(learn:forecast (echo 0) (sample) 1)
!(learn:forecast (echo 1) (sample) 1)
