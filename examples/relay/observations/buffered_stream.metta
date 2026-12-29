!(import! &self stream)
!(import! &self stream (next Stream Unfold))
(: naturals (Definition (Stream Nat)
   (Unfold Nat Nat zero (fn n (Pair n (succ n))))))
!(bind! &source (stream:buffer Nat (quote (Ref naturals))))
!(bind! &receipts (new-space queue))

!(stream:deliver &source &receipts)
!(stream:emit &source)
!(stream:emit &source)
!(stream:emit &source)

; Asking twice does not spend the sample.
!(Pair (space:queue:peek &source) (space:queue:peek &source))
!(bind! &hall (world:recorded (quote ((Permit reader)))))
!(bind! &grant (world:grant &hall (quote (Rule (read (Permit reader)) (,)))))
!(bind! &ticket (propose &grant))

; The transfer finishes before the sender gets an acknowledgement.
!(let* (($job (work:live (let (Delivered $id) (stream:deliver &source &receipts)
                           (Ack $id (+ $reply 0)))))
        ($watch (work:watch $job &grant &ticket))
        ($paused (take $job 1))
        ($revoked (world:revoke &hall &grant))
        ($stopped (work:input $job $reply 1))
        ($cancel (work:cancel $job)))
   (Interrupted $watch $paused $revoked $stopped $cancel
     (Received (space:queue:peek &receipts)) (Next (space:queue:peek &source))))

; The queue owner can continue independently of the interrupted worker.
!(stream:deliver &source &receipts)
!(stream:deliver &source &receipts)
!(stream:deliver &source &receipts)
!(get-atoms &receipts)
