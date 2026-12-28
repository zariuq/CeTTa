; An agent has been away, and thousands of letters are waiting for it.
;
; A take finds, of the letters that fit, the one that has been there longest, however many
; there are and whatever the pattern asks for.  A letter that is put back is the newest
; then.
;
; What this means for all that is taken in the end is proved in MeTTapedia:
; InteractionLaws/Order.
!(import! &self waiting)
!(bind! &box (new-space))
(= (sender $n) (if (== (% $n 1000) 0) bob ann))
(= (arrive $n $to)
   (if (> $n $to)
       done
       (let* (($who (sender $n)) ($a (add-atom &box (letter $n (from $who)))) ($m (+ $n 1))) (arrive $m $to))))
!(arrive 1 5000)

; There is time for three.
(= (answer-one) (choose (transform &box (take (letter $n (from $who))) (answered $n $who))))
!(println! ((answer-one) (answer-one) (answer-one)))

; Bob's are urgent.
(= (answer-bob) (choose (transform &box (take (letter $n (from bob))) (answered $n))))
!(println! (urgent (answer-bob) (answer-bob)))

; This one can wait: it goes to the end, and all others come before it.
!(once (transform &box (take (letter $n $from)) (letter $n $from) &box))
!(println! ((answer-one) (answer-one)))
(= (all-of-bob) (collapse (transform &box (take (letter $n (from bob))) $n)))
!(println! (bobs-others (all-of-bob)))

; A memory with room for four: what is new comes in, and what is oldest is forgotten.
!(bind! &memory (new-space))
!(whenever (transform &memory (, (take (new $thing)) (let $all (collapse (match &memory (knows $x) $x))))
             (let $_ (add-atom &memory (knows $thing))
               (if (< (size-atom $all) 4)
                   ()
                   (once (transform &memory (take (knows $oldest)) (println! (forgets $oldest))))))))
!(add-atom &memory (new milk))
!(add-atom &memory (new bread))
!(add-atom &memory (new (a walk)))
!(add-atom &memory (new tea))
!(add-atom &memory (new honey))
!(add-atom &memory (new rain))
!(println! (remembers (collapse (match &memory (knows $x) $x))))
