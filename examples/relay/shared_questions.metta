; Several requests, one declaration, distinct observations.
!(import! &self interface)
!(import-as! &self mathematics math)
(: ticket (Definition (Pi n Nat (Pi w (Id Nat n n) Nat)) (fn n (fn w n))))
!(bind! &m (math:freeze))
!(bind! &calls (quote (
    (Ask (Ref ticket) (zero (Refl zero)))
    (Ask (Ref ticket) ((succ zero) (Refl zero)))
    (Ask (Ref ticket) (zero (Refl zero))))))
!(bind! &later (quote (
    (Ask (Ref ticket) (zero (Refl zero)))
    (Ask (Ref ticket) ((succ zero) (Ref missing)))
    (Ask (Ref ticket) (zero (Refl zero))))))

; The two complete clients stay on either side of the paused one.
; Reuse the same proof at the same prefix, not its stopping reason.
!(let* (((Readings $packet $first) (interface:courses &m &calls 900000))
        ((Reviewed $key (Courses $claims) $article) $packet)
        ((Readings $again $now) (interface:replay-courses &m &later $packet 900000)))
  (Together (map-atom $claims (Course $op $xs $ds $T) (size-atom $xs))
     $first (SameProof (== $packet $again)) $now))
