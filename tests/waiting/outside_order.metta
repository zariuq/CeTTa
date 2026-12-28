; Delivery to a space with a real clock. Only if the four submissions
; took less than 50 ms do their delays determine the order of deadlines.
; test_waiting_timers.c also exercises pauses and exact deadline ties.
!(import! &self waiting)
!(import! &self io)
!(import! &self proc)
!(bind! &door (new-space))
(= (due-in $ms) (io:submit (timer:after $ms) &door))
(= (busy $seconds) (proc:run ("sleep" $seconds) "." (("PATH" "/usr/bin:/bin")) 60000 1000))
!(let* (((io:pending $a) (due-in 150)) ($b (due-in 50)) ($c (due-in 200)) ($d (due-in 100))
        ((timer:status $state $age) (io:status $a))
        ($slept (busy "0.25")))
   (let $_ (if (< $age 50) ok (println! (submission-age $age))) (add-atom &door (asked-for))))
!(let $due (collapse (match &door (io:event $id (timer:fired $ms)) $ms)) (println! (due $due)))

!(bind! &hall (new-space))
!(let* (((io:pending $a) (io:submit (timer:after 1) &hall))
        ((io:pending $b) (io:submit (timer:after 1) &hall))
        ((io:pending $c) (io:submit (timer:after 1) &hall))
        ($slept (busy "0.05")))
   (add-atom &hall (asked-for ($a $b $c))))
!(match &hall (asked-for $ids)
    (let $came (collapse (match &hall (io:event $id $_) $id))
       (println! (together (if (== $came $ids) in-their-order (came $came and-not $ids))))))
