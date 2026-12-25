; A large proposed experiment need not be run to completion. Build a
; compact study with 2^30 samples, answer the first request, inspect
; the next one on the same path and cancel without asking for more.
!(import! &self study)
!(import! &self study (again reported sample))
!(import! &self consult)
!(bind! &p (study:plan))
!(bind! &script (foldl-atom (range-atom 0 30) (quote (sample zero))
                    $t $i (quote (again $t))))
!(bind! &j (study:open-stream &p &script))
!(bind! &q1 (consult:pull &j Unbounded))
!(consult:describe &q1)
!(bind! &d (consult:offer &q1 north (quote (reported zero zero))
                  (quote (Has (Refl zero) (Id Nat zero zero)))))
!(consult:submit &j &q1 (consult:letter &d))
!(consult:decide &j (consult:pull &j Unbounded) Continue)
!(bind! &q2 (consult:pull &j Unbounded))
!(consult:describe &q2)
!(work:cancel &j)
