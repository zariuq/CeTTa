!(import! &self "../../lib/petta/relay_proofs.metta")

; Capture the publication view, change the library, then try the write
; using the old view. Re-reading only before the race would miss withdrawal.
(= (race:try (Race $path $op $ids $rev $bytes))
  (let* (((StoreOpened $o) (store:open $path "existing"))
         ((StoreSnapshot $v $epoch $revision) (store:snapshot $o))
         ($review (proofkb:read $v session $ids $bytes))
         ($first (proofkb:at $o $v $op $bytes))
         ($second (proofkb:publish $o $v session $ids $rev $review $bytes))
         ($_view (store:close $v))
         ($_owner (store:close $o)))
     (Attempts $first $second)))
