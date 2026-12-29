; Ordered FIFO mail queue with occurrence IDs, revocation, and interruption.
; One producer enqueues two identical messages and a third into a queue space,
; tagging each with an actual OccId from metadata:insert. A paused consumer
; loses its permission via work:watch and world:revoke without taking the head;
; a second permitted consumer receives the head and then the second in FIFO order.

!(import! &self metadata)

(= (enqueue $ledger $q $msg $source)
   (let (Inserted $occ $stored)
        (metadata:insert $ledger $msg (quote ((origin (Origin prod $source)))))
     (let $_ (add-atom $q (Envelope $occ $stored))
       (Queued $occ $stored))))

(= (receive-one $who $q)
   (let $env (space:queue:pop $q)
     (Delivered $who $env)))

(= (stage-receive $who $q)
   (receive-one $who $q))

; Producer enqueues two identical (Mail ping) messages plus (Mail pong).
!(bind! &ledger (metadata:new))
!(bind! &inbox (new-space queue))
!(bind! &q1 (enqueue &ledger &inbox (Mail ping) first))
!(bind! &q2 (enqueue &ledger &inbox (Mail ping) second))
!(bind! &q3 (enqueue &ledger &inbox (Mail pong) third))

!(let* (((Queued $id1 $m1) &q1)
        ((Queued $id2 $m2) &q2)
        ((Queued $id3 $m3) &q3))
   (Enqueued
     (Len (space-len &inbox))
     (Peek (space:queue:peek &inbox))
     (Slots (space:queue:get &inbox 0)
            (space:queue:get &inbox 1)
            (space:queue:get &inbox 2))
     (DistinctOccIds (not (== $id1 $id2)))
     (EqualPayloads (== $m1 $m2))))

; Two consumers with independent permission grants on a shared hall.
!(bind! &hall (world:recorded (quote ((Permit c1) (Permit c2)))))
!(bind! &g1 (world:grant &hall (quote (Rule (read (Permit c1)) (,)))))
!(bind! &g2 (world:grant &hall (quote (Rule (read (Permit c2)) (,)))))
!(bind! &t1 (propose &g1))
!(bind! &t2 (propose &g2))

; Consumer 1 pauses before popping, then loses permission while paused.
!(bind! &c1 (work:live (stage-receive c1 &inbox)))
!(bind! &c2 (work:live (amb (receive-one c2 &inbox) (receive-one c2 &inbox))))

!(let* (($sched (work:schedule &c2 dfs))
        ($w1 (work:watch &c1 &g1 &t1))
        ($w2 (work:watch &c2 &g2 &t2))
        ($paused (take &c1 1 (Dispatches 1)))
        ($len-paused (space-len &inbox))
        ($rev (world:revoke &hall &g1))
        ($stopped (take &c1 1))
        ($len-revoked (space-len &inbox))
        ($peek-revoked (space:queue:peek &inbox)))
   (RevokedConsumer
     (Watch $w1 $w2)
     (Paused $paused (Len $len-paused))
     (Revoke $rev)
     (AfterRevoke $stopped)
     (HeadPreserved (Len $len-revoked) (Peek $peek-revoked))))

; Consumer 2 retains permission and receives the head, then the second, in FIFO order.
!(let* (($p1 (take &c2 1))
        ($len1 (space-len &inbox))
        ($peek1 (space:queue:peek &inbox))
        ($p2 (take &c2 1))
        ($len2 (space-len &inbox))
        ($peek2 (space:queue:peek &inbox))
        ((Page ((Delivered c2 (Envelope $occ1 $msg1))) more) $p1)
        ((Page ((Delivered c2 (Envelope $occ2 $msg2))) complete) $p2)
        ($tail (space:queue:pop &inbox))
        ($len3 (space-len &inbox))
        ($done1 (work:cancel &c1))
        ($done2 (work:cancel &c2)))
   (FIFOConserved
     (First $p1 (Len $len1) (Peek $peek1))
     (Second $p2 (Len $len2) (Peek $peek2))
     (DistinctReceivedIds (not (== $occ1 $occ2)))
     (SamePayload (== $msg1 $msg2))
     (Origins (metadata:occ-channel &ledger $occ1 origin)
              (metadata:occ-channel &ledger $occ2 origin))
     (Third $tail (Len $len3))
     (Cancelled $done1 $done2)))
