; Where an answer goes is part of the program: a transaction that fails undoes what it has said
; about it with the rest, and the answer goes where it went before.  What it has begun has begun,
; and is answered where it said.
!(import! &self waiting)
!(import! &self io)
!(bind! &old (new-space))
!(bind! &new (new-space))
(= (process) (proc:request ("sleep" "60") "." (("PATH" "/usr/bin:/bin")) 600000 "/dev/null" "/dev/null"))
(= (asked) (let (io:pending $id) (io:submit (process) &old) $id))

(= (try raises $id) (transaction (let $said (io:forward $id &new) (/ 1 0))))
(= (try finds-nothing $id) (transaction (let $said (io:forward $id &new) (empty))))
(= (try inner-one-fails $id) (transaction (let $caught (catch (try raises $id)) done)))
(= (try outer-one-fails $id) (transaction (let $said (transaction (io:forward $id &new)) (/ 1 0))))
(= (try both-stand $id) (transaction (transaction (io:forward $id &new))))

; Then its process is ended, and the answer comes.
(= (each $labels)
   (if (== $labels ()) (now-one-to-read)
       (let* (($label (car-atom $labels)) ($id (asked)) ($tried (collapse (catch (try $label $id))))
              ($said (io:signal $id 15)) ($more (cdr-atom $labels)))
         (comes $id $label (each $more)))))
(: comes (-> Number Atom Atom %Undefined%))
(= (comes $id $label $then)
   (await (choose (transform &old (take (io:event $id $_)) (progn (println! ($label old)) (eval $then)))
                  (transform &new (take (io:event $id $_)) (progn (println! ($label new)) (eval $then))))))

(= (now-one-to-read)
   (let* (((io:pending $id) (io:submit (process))) ($tried (catch (try raises $id))) ($said (io:signal $id 15))
          ((io:event $_ (proc:finished $pid $how $signal $out $err)) (io:wait $id 60000)))
     (progn (println! (one-that-waits-to-be-read $how $signal)) (now-in-one-that-fails))))

; What follows the request in the same transaction counts for as much as it does.
(= (now-in-one-that-fails)
   (let $failed (catch (transaction (let* (((io:pending $id) (io:submit (timer:after 0) &old)) ($said (io:forward $id &new)))
                                      (/ 1 0))))
     (comes $any begun-in-one-that-fails (now-in-one-that-stands))))
(= (now-in-one-that-stands)
   (let $id (transaction (let* (((io:pending $id) (io:submit (timer:after 0) &old)) ($said (io:forward $id &new))) $id))
     (comes $id begun-in-one-that-stands (now-cancelling))))
; Only from the space that it goes to is it cancelled.
(= (now-cancelling)
   (let $said (transaction (let* (((io:pending $id) (io:submit (timer:after 3600000) &old)) ($sent (io:forward $id &new))
                                  ($a (io:cancel $id &old)) ($b (io:cancel $id &new)) ($c (io:cancel $id &new)))
                             ((== $a (io:unknown $id)) $b (== $c (io:unknown $id)))))
     (println! (cancelled $said))))
!(each (raises finds-nothing inner-one-fails outer-one-fails both-stand))
