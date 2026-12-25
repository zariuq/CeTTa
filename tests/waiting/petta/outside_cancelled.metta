; What a transaction has begun itself it ends at once and for good.  Any other request ends when the
; transaction stands, and goes on where it fails: then its answer still comes.
!(import! &self waiting)
!(import! &self io)
!(bind! &door (new-space))
(= (process) (proc:request ("sleep" "60") "." (("PATH" "/usr/bin:/bin")) 600000 "/dev/null" "/dev/null"))
(= (asked) (let (io:pending $id) (io:submit (process) &door) $id))
(= (known $id) (case (io:status $id) (((io:unknown $_) gone) ($_ goes-on))))

(= (cancel plainly $id) (io:cancel $id))
(= (cancel at-its-space $id) (io:cancel $id &door))
(= (try stands $how $id) (transaction (cancel $how $id)))
(= (try both-stand $how $id) (transaction (transaction (cancel $how $id))))
(= (try raises $how $id) (transaction (let $said (cancel $how $id) (/ 1 0))))
(= (try finds-nothing $how $id) (transaction (let $said (cancel $how $id) (empty))))
(= (try inner-one-fails $how $id) (transaction (let $caught (catch (try raises $how $id)) done)))
(= (try outer-one-fails $how $id) (transaction (let $said (transaction (cancel $how $id)) (/ 1 0))))

; Who else waits for it meanwhile goes on waiting, and is told how it ends.
(= (slowly raises $id) (catch (transaction (let* (($said (io:cancel $id)) ($rest (io:sleep 20))) (/ 1 0)))))
(= (slowly stands $id) (transaction (let* (($said (io:cancel $id)) ($rest (io:sleep 20))) $said)))
(= (kind (io:event $_ (proc:finished $pid $how $signal $out $err))) (is $how $signal))
(= (kind (io:unknown $_)) unknown)
!(let* (($how (superpose (raises stands))) ((io:pending $id) (io:submit (process)))
        ($seen (collapse (hyperpose ((let* (($tried (slowly $how $id)) ($said (io:signal $id 15))) first) (kind (io:wait $id 60000)))))))
   (println! (another-waits $how $seen)))
!(let* ((($a $b) (superpose ((raises stands) (stands raises) (stands stands) (raises raises)))) ((io:pending $id) (io:submit (process)))
        ($both (collapse (hyperpose ((let $_ (slowly $a $id) one) (let $_ (slowly $b $id) two)))))
        ($now (known $id)) ($end (collapse (catch (io:cancel $id)))))
   (println! (two-cancel $a $b $now)))

; Where it goes on, its process is ended here, and the answer comes.
(= (each $cases)
   (if (== $cases ()) (now-meanwhile)
       (let* ((($how $label) (car-atom $cases)) ($id (asked)) ($tried (collapse (catch (try $label $how $id)))) ($more (cdr-atom $cases)))
         (then (known $id) ($how $label) $id (each $more)))))
(: then (-> %Undefined% Atom Number Atom %Undefined%))
(= (then gone $case $id $next) (progn (println! ($case gone)) (eval $next)))
(= (then goes-on $case $id $next)
   (let $said (io:signal $id 15)
     (await (transform &door (take (io:event $id (proc:finished $pid $how $signal $out $err)))
                             (progn (println! ($case goes-on and-is $how $signal)) (eval $next))))))

; Meanwhile the transaction itself knows it no longer.
(= (after-it $id) (list (known $id) (== (io:poll $id) (io:unknown $id)) (== (io:wait $id 1) (io:unknown $id))
                        (== (io:cancel $id &door) (io:unknown $id)) (== (io:forward $id &door) (io:unknown $id))))
(= (now-meanwhile)
   (let* (($id (asked))
          ($tried (catch (transaction (let $said (io:cancel $id) (let $print (println! (meanwhile (after-it $id))) (/ 1 0)))))))
     (then (known $id) and-then $id (now-its-own))))

; Its own: what it began it ends, whether it stands or not.
(= (own $end $how) (transaction (let* (($id (asked)) ($kept (change-state! made $id)) ($said (cancel $how $id))) (end-with $end))))
(= (end-with stands) done)
(= (end-with raises) (/ 1 0))
(= (end-with finds-nothing) (empty))
(= (now-its-own)
   (let* (($seen (collapse (let* (($how (superpose (plainly at-its-space))) ($end (superpose (stands raises finds-nothing)))
                                  ($tried (collapse (catch (own $end $how)))))
                             (known (get-state made)))))
          ($print (println! (its-own $seen))))
     (now-to-be-read)))

; One that is there to be read.
(= (ready) (let* (((io:pending $id) (io:submit (timer:after 0))) ($rest (io:sleep 1))) $id))
(= (read-it $id) (case (io:poll $id) (((io:event $_ (timer:fired $_2)) is-there) ((io:unknown $_) gone))))
(= (now-to-be-read)
   (let* (($a (ready)) ($tried (catch (try raises plainly $a))) ($b (ready)) ($tried2 (try stands plainly $b))
          ($print (println! (to-be-read (raises (read-it $a)) (stands (read-it $b))))))
     (now-inside-another)))

; The outer one began it: the inner one ends it only by standing.
(= (outer $inner)
   (transaction (let* (((io:pending $id) (io:submit (process))) ($kept (change-state! made $id)) ($tried (catch (try $inner plainly $id))))
     (if (== (known $id) gone) gone
         (let* (($said (io:signal $id 15)) ((io:event $_ (proc:finished $pid $how $signal $out $err)) (io:wait $id 60000))) ($how $signal))))))
(= (outer-fails) (transaction (let* (($id (asked)) ($kept (change-state! made $id)) ($said (try stands plainly $id))) (/ 1 0))))
(= (now-inside-another)
   (let* (($print (println! (inner-one-stands (outer stands)))) ($print2 (println! (inner-one-raises (outer raises))))
          ($tried (catch (outer-fails))))
     (progn (println! (inner-one-stands-outer-one-raises (known (get-state made)))) (println! (left (collapse (get-atoms &door)))))))
!(each ((plainly stands) (plainly both-stand) (plainly raises) (plainly finds-nothing) (plainly inner-one-fails) (plainly outer-one-fails)
        (at-its-space stands) (at-its-space both-stand) (at-its-space raises) (at-its-space finds-nothing) (at-its-space inner-one-fails) (at-its-space outer-one-fails)))
