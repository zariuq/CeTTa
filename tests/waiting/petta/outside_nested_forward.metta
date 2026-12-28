; An io:forward's hold belongs to the transaction that took it: if an inner transaction
; fails, the request is free at once while the outer transaction goes on; if the inner
; transaction stands, the hold passes to the outer one until that is decided.
!(import! &self waiting)
!(import! &self io)

; 1. Aborted inner io:forward frees the request while the outer transaction is still running.
!(bind! &alt1 (new-space))
!(let (io:pending $id) (io:submit (timer:after 20))
   (let $seen (transaction
                (let* (($_ (collapse (catch (transaction (let $_ (io:forward $id &alt1) (/ 1 0))))))
                       ($wr (io:wait-ready $id 500)))
                  (case $wr (((io:ready ($id)) ready) ($other $other)))))
     (let $_ (collapse (io:cancel $id))
       (println! (aborted-inner $seen)))))

; 2. Committed inner io:forward keeps the hold until the outer transaction commits, then delivers to &new2.
!(bind! &new2 (new-space))
!(bind! &got2 (new-space))
!(bind! &dur2 (new-space))
!(whenever (transform &new2 (take (io:event $id $_)) (add-atom &got2 got)))
!(let (io:pending $id) (io:submit (timer:after 20))
   (let $during (transaction
                  (let* (($_ (transaction (io:forward $id &new2)))
                         ($wr (io:wait-ready $id 80)))
                    $wr))
     (add-atom &dur2 $during)))
!(println! (committed-inner (collapse (get-atoms &dur2)) (collapse (get-atoms &got2))))

; 3. Concurrent double forward: one inner abort must not unlock another live forward's hold.
!(bind! &go3 (new-space))
!(bind! &old3 (new-space))
!(bind! &alt3 (new-space))
!(bind! &win3 (new-space))
!(bind! &got3 (new-space))
!(bind! &ids3 (new-space))
!(whenever (transform &old3 (take (io:event $id $_)) (add-atom &got3 old)))
!(whenever (transform &alt3 (take (io:event $id $_)) (add-atom &got3 alt)))
!(whenever (transform &win3 (take (io:event $id $_)) (add-atom &got3 win)))
!(whenever (transform &go3 (take (live $id))
             (transaction (let* (($_ (io:forward $id &win3)) ($_ (io:sleep 120))) done))))
!(whenever (transform &go3 (take (abort-inner $id))
             (let $_ (io:sleep 15)
               (transaction (collapse (catch (transaction (let $_ (io:forward $id &alt3) (/ 1 0)))))))))
!(let (io:pending $id) (io:submit (timer:after 30) &old3) (add-atom &ids3 (id $id)))
!(match &ids3 (id $id) (progn (add-atom &go3 (live $id)) (add-atom &go3 (abort-inner $id))))
!(println! (double-forward (collapse (get-atoms &got3))))

; 4. The inner one fails, and the outer one, which has acted outside by then, has to begin again: this time
; the inner one stands, and the answer goes where it says.  The outer one waits until that has changed.
!(import! &self (library fs))
!(bind! &go4 (new-space))
!(bind! &no4 (new-space))
!(bind! &old4 (new-space))
!(bind! &new4 (new-space))
!(bind! &said4 (new-space))
!(add-atom &no4 (no))
(= (inner $id) (transaction (let $_ (io:forward $id &new4) (if (== (collapse (get-atoms &no4)) ()) stands (/ 1 0)))))
!(whenever (transform &go4 (take (yields $gate))
             (let* (($_1 (io:sleep 30)) ($_2 (remove-atom &no4 (no)))) (io:cancel $gate))))
!(whenever (transform &go4 (take (tries $id $gate))
             (let $r (transaction (let* (($in (collapse (catch (inner $id)))) ($_1 (fs:append-text "STORE_PATH/tries" "x"))
                                         ($_2 (io:wait-ready $gate 30000))) $in))
               (add-atom &said4 (came $id $r)))))
!(let* (((io:pending $id) (io:submit (timer:after 600000) &old4)) ((io:pending $gate) (io:submit (timer:after 600000))))
   (progn (add-atom &go4 (yields $gate)) (add-atom &go4 (tries $id $gate))))
!(match &said4 (came $id $r)
   (println! (begun-again $r (acted (fs:read-text "STORE_PATH/tries")) (at-the-old (collapse (get-atoms &old4)))
                          (ends-at-the-new (== (io:cancel $id &new4) ())))))

; 5. The outer step has already acted when its read changes. It begins
; again while the inner transaction still holds the reply for forwarding.
; Leave time for delivery both during that first try and before the retry
; can acquire the same hold. The write must happen just once.
!(bind! &go5 (new-space))
!(bind! &s5 (new-space))
!(bind! &old5 (new-space))
!(bind! &new5 (new-space))
!(add-atom &s5 (value 1))
!(whenever (transform &go5 (take (reader $id))
   (transaction
     (let* (($first (== (collapse (get-atoms &s5)) ((value 1))))
            ($_ (fs:append-text "STORE_PATH/acted" "x"))
            ($_ (if $first done (io:sleep 40))))
       (transaction (let $_ (io:forward $id &new5)
                      (if $first (io:sleep 1300) done)))))))
!(whenever (transform &go5 (take (invalidate))
   (progn (io:sleep 90) (remove-atom &s5 (value 1)))))
!(let (io:pending $id) (io:submit (timer:after 250) &old5)
   (progn (add-atom &go5 (reader $id)) (add-atom &go5 (invalidate))))
!(io:sleep 285)
!(println! (outer-retry (at-the-old (collapse (get-atoms &old5)))
                        (at-the-new (size-atom (collapse (get-atoms &new5))))
                        (acted (fs:read-text "STORE_PATH/acted"))))
