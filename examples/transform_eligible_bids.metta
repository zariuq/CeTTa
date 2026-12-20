; Run with ./cetta examples/transform_eligible_bids.metta or the HE profile.
; Nonnegative bids are stored with their eligibility at the time of collection.
; Below the required total the job remains available. The next two calls
; consume one job and one winning bid each. Neither consumes the refused bid.
!(import! &self (library lib_transform))

; Eligibility is a field in the current record. The collector sees one
; entry per occurrence. Each award consumes the job and one eligible bid.
(= (bid-top $rows)
   (foldl-atom $rows 0 $best $row
     (let (bid $who eligible $score) $row (if (> $score $best) $score $best))))
(= (bid-total $rows)
   (foldl-atom $rows 0 $sum $row
     (let (bid $who eligible $score) $row (+ $sum $score))))
(= (award $space $threshold)
   (collapse (transform $space
     (, (take (job $task))
        (collect (bid $name eligible $v) $rows)
        (let $total (bid-total $rows))
        (let True (>= $total $threshold))
        (let $top (bid-top $rows))
        (take (bid $worker eligible $top)))
     (assigned $task $worker $top $total))))
!(bind! &bids (new-space))
!(add-atom &bids (job deliver))
!(add-atom &bids (bid closed refused 9))
!(add-atom &bids (bid open eligible 2))
!(below (award &bids 3))
!(add-atom &bids (bid open eligible 2))
!(tied (award &bids 3))
!(remaining (collapse (match &bids $x $x)))
!(add-atom &bids (job gather))
!(add-atom &bids (bid fresh eligible 5))
!(higher (award &bids 3))
!(left (collapse (match &bids $x $x)))
