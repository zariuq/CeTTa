; What a transaction takes with (io:poll) from the requests of others it takes once.  When
; it has to begin again, it is given the same answer again, and it does not rest on what
; other requests come and go meanwhile.
!(import! &self waiting)
!(import! &self io)

(= (begin $n) (if (> $n 0) (let $_ (io:submit (timer:after 0)) (begin (- $n 1))) begun))
(= (left $n) (case (io:poll) (((io:idle) $n) ((io:event $_1 $_2) (left (+ $n 1))))))
(= (fib $n) (if (< $n 2) $n (+ (fib (- $n 1)) (fib (- $n 2)))))

; What it has read changes after it has taken an answer, and for more than a second nobody
; may change that.
!(bind! &read (new-space))
!(add-atom &read (v 1))
(= (takes) (transaction (let* (($v (once (match &read (v $x) $x)))
                               ((io:event $id $_1) (io:poll))
                               ($_2 (io:sleep 1300)))
                          (took $id))))
(= (changes) (let $_ (io:sleep 200) (transaction (progn (remove-atom &read (v 1)) (add-atom &read (v 2)) changed))))
!(begin 10)
!(io:sleep 100)
!(println! (late (msort (collapse (hyperpose ((takes) (changes))))) left (left 0)))

; Four take the answers of all.
(= (handles) (transaction (case (io:poll) (((io:idle) idle)
                                           ((io:event $id $_1) (let $_2 (fib 15) (handled $id)))))))
(= (works) (case (handles) ((idle done) ((handled $id) (progn (add-atom &handled $id) (works))))))
!(begin 200)
!(io:sleep 100)
!(collapse (hyperpose ((works) (works) (works) (works))))
!(println! (handled (length (collapse (get-atoms &handled)))
            once-each (length (unique-atom (collapse (get-atoms &handled)))) left (left 0)))

; One asks whether any answer has come, while another begins requests and cancels them.
(= (polls) (transaction (let* (($now (io:poll)) ($_ (fib 30))) $now)))
(= (looks) (transaction (let* (($now (io:wait-ready 0)) ($_ (fib 30))) $now)))
(= (asked $what $found) (progn (add-atom &asked $what) $found))
(= (uses $what $n) (if (== $n 0) for-nothing
                       (if (== (collapse (match &asked $what $what)) ())
                           (let* (((io:pending $id) (io:submit (timer:after 600000))) ($_ (io:cancel $id)))
                             (uses $what (- $n 1)))
                           asked-meanwhile)))
!(println! (poll (collapse (hyperpose ((asked poll (polls)) (uses poll 400000))))))
!(println! (wait-ready (collapse (hyperpose ((asked wait-ready (looks)) (uses wait-ready 400000))))))

; Who has found none has taken none: the next time it may go another way.
!(bind! &way (new-space))
!(add-atom &way (go on))
(= (goes) (transaction (case (once (match &way (go $x) $x))
                         ((on (let* (($_1 (println! goes-on)) ($found (io:poll)) ($_2 (io:sleep 1300))) (went $found)))
                          (home (progn (println! goes-home) at-home))))))
(= (calls) (let $_ (io:sleep 200) (transaction (progn (remove-atom &way (go on)) (add-atom &way (go home)) called))))
!(println! (another-way (msort (collapse (hyperpose ((calls) (goes)))))))
