; What a step does outside it does once, however often it starts again.  Where an answer goes
; is part of the program: it counts as often as the step does, which is once.
!(import! &self waiting)
!(import! &self io)
!(bind! &door (new-space))
!(bind! &here (new-space))
!(add-atom &here (count 0))
; Every step reads and changes this, so that the others start again.
(= (counted)
   (let* (($c (match &here (count $c) $c)) ($gone (remove-atom &here (count $c))) ($d (+ $c 1)))
     (add-atom &here (count $d))))
(= (ended $who)
   (transaction (let* (((io:pending $id) (io:submit (timer:after 3600000) &door)) ($said (io:cancel $id &door)) ($c (counted)))
                  (add-atom &here (ended $said)))))
(= (taken-back $who)
   (let* (((io:pending $id) (io:submit (timer:after 0) &door)) ($slept (io:sleep 1)))
     (transaction (let* (($said (io:cancel $id &door)) ($c (counted))) (add-atom &here (taken-back $said))))))
(= (sent-on $who)
   (let* (((io:pending $id) (io:submit (timer:after 0) &door)) ($slept (io:sleep 1)))
     (transaction (let* (($said (io:forward $id &hall)) ($c (counted))) (add-atom &here (sent-on $id))))))
; The space for the answer is one that the step has made.
(= (asked $who)
   (transaction (let* (($reply (new-space)) ((io:pending $id) (io:submit (timer:after 0) $reply)) ($c (counted)))
                  (add-atom &here (asked $id $reply)))))
(= (work $who $m)
   (if (== $m 0) $who
       (let* (($a (ended $who)) ($b (taken-back $who)) ($c (sent-on $who)) ($d (asked $who))) (work $who (- $m 1)))))
(= (how-many $list) (length $list))
!(println! (all (msort (collapse (hyperpose ((work a 10) (work b 10) (work c 10) (work d 10)))))))
!(println! (steps (collapse (match &here (count $c) $c))))
!(println! (requests-ended (how-many (collapse (match &here (ended ()) x)))))
!(println! (answers-taken-back (how-many (collapse (match &here (taken-back ()) x)))))
!(println! (answers-sent-on (how-many (collapse (match &here (sent-on $id) (match &hall (io:event $id $_) x))))))
!(println! (answers-where-they-were-asked-for
     (how-many (collapse (match &here (asked $id $reply) (match $reply (io:event $id $_) x))))))
!(println! (left (collapse (get-atoms &door))))

; A transaction that fails undoes what it has written.  What it has begun outside has begun,
; and the answer comes to the space it named, also where it was the first to name it.
(= (gives-up $who)
   (transaction (let* (((io:pending $id) (io:submit (timer:after 0) &letters)) ($w (add-atom &here (undone $id)))) (empty))))
!(println! (gave-up (collapse (hyperpose ((gives-up a) (gives-up b) (gives-up c))))))
!(println! (written (collapse (match &here (undone $id) $id))))
!(println! (letters (how-many (collapse (match &letters (io:event $_ $what) $what)))))

; A rule's question that says no is asked in the step of the look once more: it begins its request once.
!(bind! &work (new-space))
!(bind! &bell (new-space))
(= (rings) (let $_ (io:submit (timer:after 0) &bell) no))
!(whenever (transform &work (, (read (job $n)) (let yes (rings))) (println! never)))
!(add-atom &work (job 1))
!(io:sleep 1)
!(println! (rang (how-many (collapse (get-atoms &bell)))))
