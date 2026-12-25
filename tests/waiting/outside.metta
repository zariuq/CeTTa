; What a request brings is told to the space that was named for it, once, and is an atom there
; like any other.
!(import! &self waiting)
!(import! &self io)
!(bind! &door (new-space))
!(bind! &known (new-space))
(= (left $label) (let $there (collapse (get-atoms &door)) (println! ($label $there))))

; It lies there when the next expression begins, whether a rule waits for it or not.
!(let (io:pending $id) (io:submit (timer:after 0) &door) (add-atom &known (first $id)))
!(left it-lies-there)

; Cancelling takes it back as long as nobody has taken it, ...
!(match &known (first $id) (let $said (io:cancel $id &door) (println! (taken-back $said))))
!(left nothing)
!(match &known (first $id) (let $said (io:cancel $id &door) (println! (once-more $said))))
; ... and before it has come it ends the request.
!(let (io:pending $id) (io:submit (timer:after 3600000) &door)
    (let $said (io:cancel $id &door) (println! (ended $said))))

; A request that waits to be read can be given a space, before it is done and afterwards.
!(let (io:pending $id) (io:submit (timer:after 0)) (let $said (io:forward $id &door) (println! (sent-on $said))))
!(left one)
!(let (io:pending $id) (io:submit (timer:after 0))
    (let $ready (io:wait-ready $id 60000) (let $said (io:forward $id &door) (println! (sent-on $said)))))
!(left two)
!(let (io:pending $id) (io:submit (timer:after 0))
    (let $read (io:wait $id 60000) (let $said (io:forward $id &door) (println! (read-already $said)))))
!(let $all (collapse (transform &door (take (io:event $id $answer)) $id)) (println! (all-taken $all)))

; Only the space that it goes to ends it or takes it back.  One that waits to be read goes to none.
!(let (io:pending $id) (io:submit (timer:after 3600000) &door)
    (let* (($elsewhere (io:cancel $id &known)) ($there (io:cancel $id &door)))
      (println! (cancelled-elsewhere $elsewhere and-there $there))))
!(let (io:pending $id) (io:submit (timer:after 0))
    (let* (($said (io:cancel $id &door)) ($read (io:wait $id 60000))) (println! (waits-to-be-read $said $read))))

; What could not be begun, for no fault of the program's, is told there too.
!(let (io:pending $id) (io:submit (fs:changed "/no/such/folder") &door)
    (await (transform &door (take (io:event $id (io:refused $why))) (println! (refused $why)))))

; Nobody waits for this one, so it does not keep the program, nor does a rule that asks for something else.
!(let (io:pending $id) (io:submit (timer:after 3600000) &door) ())
!(whenever (transform &door (take (job $n)) (println! (job $n))))

; A hundred requests, and a rule for each.  Those that count wait for one another.
!(add-atom &known (count 0))
(= (ask $n)
   (let* (($soon (% $n 7)) ((io:pending $id) (io:submit (timer:after $soon) &door)))
     (await (transform &door (, (take (io:event $id $_)) (take &known (count $c)))
               (let $d (+ $c 1) (add-atom &known (count $d)))))))
(= (from $n) (if (== $n 0) done (let $a (ask $n) (from (- $n 1)))))
!(from 100)

; The program ends once nothing is due that a rule waits for: after a hundred answers comes another, and
; then a process has ended.
(= (then)
   (let (io:pending $id) (io:submit (timer:after 30) &door)
      (await (transform &door (take (io:event $id (timer:fired $late))) (last)))))
(= (last)
   (let (io:pending $id)
        (io:submit (proc:request ("sh" "-c" "sleep 0.05; exit 3") "." (("PATH" "/usr/bin:/bin")) 60000
                                 "/dev/null" "/dev/null") &door)
      (progn (println! (a-timer-was-heard))
             (await (transform &door (take (io:event $id (proc:finished $pid $how $code $out $err)))
                       (add-atom &door (job (ended $how $code))))))))
!(await (transform &known (take (count 100)) (let $said (println! (hundred-answers)) (then))))
