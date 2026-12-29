; Queued probe observations continuation for examples/relay/observations/learned_map.metta.
; Appended after Revision: reuses &obs, &typed-checked, &ambiguous, &probe-pool,
; consistent-candidates, choose-probe, probe-input, describe, predict, and ev:*.

!(bind! &qp-answer-1 (quote (5)))
!(bind! &qp-answer-2 (quote (5)))

(= (qp-enqueue $q $id $in $out)
   (add-atom $q (QueuedObs $id (Obs $in $out))))

; Recompute the active probe from the post-Revision state of &obs and enqueue
; two equal measurements in FIFO order under distinct observation IDs.
!(bind! &qp-start (consistent-candidates &obs &typed-checked))
!(bind! &qp-probe (choose-probe &obs &qp-start &probe-pool))
!(bind! &qp-input (probe-input &qp-probe))
!(bind! &qp-queue (new-space queue))
!(qp-enqueue &qp-queue qobs-1 &qp-input &qp-answer-1)
!(qp-enqueue &qp-queue qobs-2 &qp-input &qp-answer-2)

!(QueuedProbeSetup
   (ChosenProbe &qp-probe)
   (QueueLen (space-len &qp-queue))
   (QueuePeek (space:queue:peek &qp-queue)))

; Two watched workers: one is paused and revoked before reading; the other
; retains permission and records both queued observations in FIFO order.
!(bind! &qp-hall (world:recorded (quote ((Permit qp-revoked) (Permit qp-reader)))))
!(bind! &qp-g1 (world:grant &qp-hall (quote (Rule (read (Permit qp-revoked)) (,)))))
!(bind! &qp-g2 (world:grant &qp-hall (quote (Rule (read (Permit qp-reader)) (,)))))
!(bind! &qp-t1 (propose &qp-g1))
!(bind! &qp-t2 (propose &qp-g2))

!(bind! &qp-w1 (work:live (ev:receive &obs &qp-queue)))
!(bind! &qp-w2 (work:live (amb (ev:receive &obs &qp-queue)
                               (ev:receive &obs &qp-queue))))

!(let* (($sched (work:schedule &qp-w2 dfs))
        ($w1 (work:watch &qp-w1 &qp-g1 &qp-t1))
        ($w2 (work:watch &qp-w2 &qp-g2 &qp-t2))
        ($paused (take &qp-w1 1 (Dispatches 1)))
        ($len-paused (space-len &qp-queue))
        ($rev (world:revoke &qp-hall &qp-g1))
        ($stopped (take &qp-w1 1))
        ($len-revoked (space-len &qp-queue))
        ($peek-revoked (space:queue:peek &qp-queue)))
   (QueuedRevokedWorker
     (Watch $w1 $w2)
     (Paused $paused (QueueLen $len-paused))
     (Revoke $rev)
     (AfterRevoke $stopped)
     (LeftBoth (QueueLen $len-revoked) (QueuePeek $peek-revoked))))

!(let* (($p1 (take &qp-w2 1))
        ($len1 (space-len &qp-queue))
        ($peek1 (space:queue:peek &qp-queue))
        ($p2 (take &qp-w2 1))
        ($len2 (space-len &qp-queue))
        ((Page ((RecordedFromQueue $id1 $obs1 $rec1)) more) $p1)
        ((Page ((RecordedFromQueue $id2 $obs2 $rec2)) complete) $p2)
        ($both-surv (consistent-candidates &obs &typed-checked))
        ($both-pred (predict $both-surv (0 3 4)))
        ($both-empty (predict $both-surv ()))
        ($live-both (ev:live &obs))
        ($wd1 (ev:withdraw &obs $id1))
        ($one-surv (consistent-candidates &obs &typed-checked))
        ($one-pred (predict $one-surv (0 3 4)))
        ($one-empty (predict $one-surv ()))
        ($live-one (ev:live &obs))
        ($wd2 (ev:withdraw &obs $id2))
        ($none-surv (consistent-candidates &obs &typed-checked))
        ($none-pred (predict $none-surv (0 3 4)))
        ($none-probe (choose-probe &obs $none-surv &probe-pool))
        ($live-none (ev:live &obs))
        ($withdrawn-final (answers (quote (withdrawn-ids &obs))))
        ($c1 (work:cancel &qp-w1))
        ($c2 (work:cancel &qp-w2)))
   (QueuedProbeLifecycle
     (RecordedBoth
       (First $id1 $obs1 (Recorded $rec1) (QueueLen $len1) (QueuePeek $peek1))
       (Second $id2 $obs2 (Recorded $rec2) (QueueLen $len2))
       (DistinctIds (not (== $id1 $id2)))
       (EqualObs (== $obs1 $obs2))
       (Live $live-both)
       (Count (size-atom $both-surv))
       (Survivors (map-atom $both-surv $t (describe $t)))
       (HeldOut (Empty () $both-empty) (Three (0 3 4) $both-pred)))
     (WithdrawOne
       (Withdrew $id1 $wd1)
       (Live $live-one)
       (Count (size-atom $one-surv))
       (Survivors (map-atom $one-surv $t (describe $t)))
       (HeldOut (Empty () $one-empty) (Three (0 3 4) $one-pred))
       (PreservedPrediction (== $one-pred $both-pred)))
     (WithdrawBoth
       (Withdrew $id2 $wd2)
       (Live $live-none)
       (Withdrawn $withdrawn-final)
       (Count (size-atom $none-surv))
       (Prediction $none-pred)
       (RestoredAmbiguity (== $none-surv &ambiguous))
       (ChosenProbe $none-probe)
       (Cancelled $c1 $c2))))
