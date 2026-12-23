!(import! &self "kb.metta")

; Owner-side storage of inert Relay proposals. A receipt says that this
; packet was recorded. Every receiver must replay it for its own request.
; The caller holds the writer. Contributor names are provenance only.
(= (proofkb:keys $key $ids)
   (cons-atom (Question $key)
     (cons-atom (Withdrawn $key)
       (map-atom $ids $id (Contribution $key $id)))))

(= (proofkb:collect $view $key $ids $bytes)
   (if (== $ids ()) (Collected ())
      (let ($id $rest) (decons-atom $ids)
        (case (kb:fact $view (Contribution $key $id) $bytes)
          (((KbFact $entry Proposal ($branch))
             (case (proofkb:collect $view $key $rest $bytes)
               (((Collected $tail) (Collected (cons-atom $branch $tail)))
                ($why $why))))
           (KbAbsent (Awaiting $id))
           ($why (CannotRead $why)))))))

(= (proofkb:read $view $key $ids $bytes)
   (case (kb:fact $view (Withdrawn $key) $bytes)
     ((KbAbsent
       (case (kb:fact $view (Question $key) $bytes)
         (((KbFact $entry Invitation ($request))
            (case (proofkb:collect $view $key $ids $bytes)
              (((Collected $team) (Packet $request $team))
               ($why $why))))
          (KbAbsent NoInvitation)
          ($why (CannotRead $why)))))
      ((KbFact $entry Revoked ()) Withdrawn)
      ($why (CannotRead $why)))))

; Each occurrence has a fixed receipt identity. A changed retry is a
; collision. The absent-row observation also protects its first insert.
(= (proofkb:insert $owner $view $entry $label $values $bytes)
   (let* (($command (Record $entry $label $values))
          ($receipt (InsertOnce $entry)))
     (case (knowledge:receipt $view $receipt $command $bytes)
       ((KnowledgeReceiptAbsentV1
          (case (kb:fact $view $entry $bytes)
            ((KbAbsent
              (kb:commit $owner $view (kb:observe-facts $view ($entry) $bytes)
                $receipt $command (Recorded $entry) ((KbPut $entry $label $values)) $bytes))
             ($other Occupied))))
        ($prior (knowledge:replay-on $owner $view $prior))))))

; The owner supplies the exact packet it reviewed. The new snapshot must
; agree on tasks and selected contributors. Unrelated proposals may arrive
; concurrently. A retry resolves the old receipt even after revocation.
(= (proofkb:publish $owner $view $key $ids $rev $reviewed $bytes)
   (let* (($entry (Revision $key $rev))
          ($receipt (PublishOnce $entry))
          ($command (Publish $key $ids $rev $reviewed)))
      (case (knowledge:receipt $view $receipt $command $bytes)
        ((KnowledgeReceiptAbsentV1
           (case (proofkb:read $view $key $ids $bytes)
             (((Packet $request $team)
               (case (kb:equal $reviewed (Packet $request $team))
                 ((True
                    (case (kb:fact $view $entry $bytes)
                      ((KbAbsent
                         (let $reads (cons-atom $entry (proofkb:keys $key $ids))
                           (kb:commit $owner $view (kb:observe-facts $view $reads $bytes)
                             $receipt $command (Recorded $entry)
                             ((KbPut $entry Evidence ($ids $reviewed))) $bytes)))
                       ($other Occupied))))
                  ($other Stale))))
              ($other $other))))
         ($prior (knowledge:replay-on $owner $view $prior))))))

; Only an owner dispatches these operations. There is deliberately no
; arbitrary write or evaluator callback in the command vocabulary.
(= (proofkb:at $owner $view $op $bytes)
   (case $op
     (((Invite $key (Request $world $ports $question))
        (proofkb:insert $owner $view (Question $key) Invitation
          ((Request $world $ports $question)) $bytes))
      ((Propose $key $id (Draft $task $who $edits))
        (proofkb:insert $owner $view (Contribution $key $id) Proposal
          ((Draft $task $who $edits)) $bytes))
      ((Withdraw $key)
        (proofkb:insert $owner $view (Withdrawn $key) Revoked () $bytes))
      ((Inspect $key $ids)
        (if (== (get-metatype $ids) Expression)
           (proofkb:read $view $key $ids $bytes) Malformed))
      ((Publish $key $ids $rev $reviewed)
        (if (== (get-metatype $ids) Expression)
           (proofkb:publish $owner $view $key $ids $rev $reviewed $bytes) Malformed))
      ((Resolve $key $ids $rev $reviewed)
        (knowledge:resolve $owner (PublishOnce (Revision $key $rev))
          (Publish $key $ids $rev $reviewed) $bytes))
      ((History $key $rev) (kb:fact $view (Revision $key $rev) $bytes))
      ($bad Malformed))))

; Value-worker entry for a locally owned store. No live view or disk handle
; crosses the channel. The owner selects the directory and read budget.
(= (proofkb:run (At $path $op $bytes))
  (case (store:open $path "create")
    (((StoreOpened $owner)
      (let* (($answer
              (case (store:snapshot $owner)
                (((StoreSnapshot $view $epoch $revision)
                   (let* (($value (proofkb:at $owner $view $op $bytes))
                          ($_closed (store:close $view))) $value))
                 ($error $error))))
             ($_closed (store:close $owner))) $answer))
     ($error $error))))
