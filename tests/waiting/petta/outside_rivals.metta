; A request ends once: of two transactions that cancel it at the same time one does, and the other finds
; it gone.  The same holds where one sends its answer elsewhere.  And what a transaction has only put off
; it has not done: when it starts again, it may go another way.
!(import! &self waiting)
!(import! &self io)
!(bind! &door (new-space))
!(bind! &elsewhere (new-space))
!(bind! &go (new-space))
!(bind! &said (new-space))
!(bind! &phase (new-space))
(= (asked) (let (io:pending $id) (io:submit (timer:after 600000) &door) $id))
(= (heard ()) done)
(= (heard (io:unknown $_)) gone)
(= (known $id) (case (io:status $id) (((io:unknown $_) gone) ($_ goes-on))))
(= (tell $who $id $reply) (let $r (heard $reply) (add-atom &said (told $id $who $r))))

(= (cancels $who)
   (whenever (transform &go (take ($who $id))
                        (tell $who $id (transaction (let* (($c (io:cancel $id &door)) ($rest (io:sleep 30))) $c))))))
(= (sends-on $who)
   (whenever (transform &go (take ($who $id))
                        (let $rest (io:sleep 10) (tell $who $id (transaction (io:forward $id &elsewhere)))))))
!(cancels one)
!(cancels two)
!(cancels here)
!(sends-on there)

; Two cancel.
(= (both-cancel) (let $id (asked) (progn (add-atom &go (one $id)) (add-atom &go (two $id)) $id)))
!(add-atom &self (= (first) (quote $id)))
!(let $ids (collapse (let $n (superpose (1 2 3 4 5)) (both-cancel))) (add-atom &said (asked-for $ids)))
(= (replies $id) (msort (collapse (match &said (told $id $_ $r) $r))))
!(let $ids (match &said (asked-for $i) $i)
   (println! (two-cancel (collapse (let $id (superpose $ids) ((replies $id) (known $id)))))))

; One cancels it where it was to come, the other sends it on: it has ended, or it goes on elsewhere.
!(let $ids (collapse (let* (($n (superpose (1 2 3))) ($id (asked)) ($a (add-atom &go (here $id))) ($b (add-atom &go (there $id)))) $id))
   (add-atom &said (sent-for $ids)))
(= (fits $id)
   (let* (($here (match &said (told $id here $r) $r)) ($there (match &said (told $id there $r2) $r2)))
     (case ($here $there (known $id)) (((done gone gone) fits) ((gone done goes-on) fits) ($else $else)))))
!(let $ids (match &said (sent-for $i) $i) (println! (one-cancels-one-sends-on (collapse (fits (superpose $ids))))))

; One has cancelled a request and is told, before it is done, that what it rests on has changed: it starts
; again and goes another way, and the request goes on.  The phase changes in one step.
; If removal and addition were separate, the other transaction could find neither phase.
!(add-atom &phase (phase 1))
!(whenever (transform &go (take (turns $gate))
   (let* (($rest (io:sleep 30))
          ($now (transaction (let $_ (remove-atom &phase (phase 1)) (add-atom &phase (phase 2))))))
     (io:cancel $gate))))
!(whenever (transform &go (take (looks $id $gate))
   (let $r (catch (transaction (let $p (match &phase (phase $p) $p)
                     (if (== $p 1) (let* (($c (io:cancel $id &door)) ($rest (io:wait-ready $gate 30000))) (cancelled $c)) skipped))))
     (add-atom &said (another-way $r)))))
!(let* (($id (asked)) ($gate (asked)))
   (progn (add-atom &said (its $id)) (add-atom &go (turns $gate)) (add-atom &go (looks $id $gate))))
!(let $id (match &said (its $i) $i) (println! (another-way (collapse (match &said (another-way $r) $r)) (known $id))))

; Inside: what an inner transaction puts off the outer one decides.
(= (inside $id $ends)
   (catch (transaction (let* (($c (transaction (io:cancel $id &door))) ($s (known $id))) (if (== $ends stands) ($c $s) (/ 1 0))))))
!(let $id (asked) (add-atom &said (outer $id)))
!(let* (($id (match &said (outer $i) $i)) ($r (inside $id fails))) (println! (outer-fails (known $id))))
!(let* (($id (match &said (outer $i) $i)) ($r (inside $id stands))) (println! (outer-stands $r (known $id))))
!(let $ended (collapse (let $id (superpose (1 2 3 4 5 6 7 8 9 10 11 12)) (io:cancel $id))) (println! (left (io:ids))))
