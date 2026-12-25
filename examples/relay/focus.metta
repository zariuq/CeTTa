; Take one fair computation step to reveal two pending occurrences.
; The scoring function here is ordinary Relay, not a scheduler opcode.
!(import! &self relay (focus prefer))
!(bind! &w (search (amb red blue)))
!(work:schedule &w dfs)
!(take &w 1 1)
!(focus &w (prefer blue))
!(take &w 1)
!(take &w 1)
!(focus &w (prefer blue))

; A strategy may also edit one still unopened branch. The first occurrence
; stays red. The owner is needed in addition to the non-executable ticket.
!(bind! &again (search (amb red red)))
!(take &again 1 1)
!(let ((Open $first red) (Open $second red)) (work:choices &again)
   (work:replace &again $second (+ 7 9)))
!(take &again 3)

; Suspend on a missing input and wake the same frame.
!(let* (($h (search (+ $x 2))) ($a (take $h 1)) ($n (work:input $h $x 40)) ($b (take $h 1))) (Both $a $n $b))
