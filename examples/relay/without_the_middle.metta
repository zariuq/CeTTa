; A trusted local reader can project two clients of one proof.
; No discovery runs during Project. The recipient checks a proposal.
!(import! &self interface)
!(import! &self article)
!(import-as! &self mathematics math)
(: ticket (Definition (Pi n Nat (Pi w (Id Nat n n) Nat)) (fn n (fn w n))))
!(bind! &m (math:freeze))
!(bind! &calls (quote ((Ask (Ref ticket) (zero (Refl zero)))
    (Ask (Ref ticket) ((succ zero) (Refl (succ zero))))
    (Ask (Ref ticket) ((succ (succ zero)) (Refl (succ (succ zero))))))))

(= (size-of-proof (Cover $id $ask ((Reviewed $key $rows (Using $names $order $proof)))))
    (let (QDag $wire) $proof
       (Proof (article:size $proof) (WireBytes (str:byte-length $wire)))))

; Reverse the two retained requests. Ask twice for the first one.
!(let* (((Portfolio $_i $all $visit) (interface:portfolio &m &calls 1200000))
        ($qs (map-atom (quote (2 0 0)) $i (index-atom &calls $i)))
        ((Portfolio $cost $current $subset) (App $visit (At &m $qs)))
        ($wide (App $subset Archive))
        ((Projected $n $packet) (App $subset (Project 1200000)))
        ((Portfolio $_cost $copy $again) (interface:open-portfolio &m $qs $packet 1200000))
        ((Current $_sig (Courses $claims) $statuses) $copy))
  (RemovedMiddle (Original (size-of-proof $wide))
      (ProjectedBlocks $n (size-of-proof $packet))
      (Numbers (map-atom $claims (Course $head ($v $p) $ds $out) $v))
      (Replayed (== $copy $current))))
