; Keep alternatives symbolic until the owner examines the live replies.
!(import! &self live)
!(import! &self policy (pass veto))
!(include "second_opinion.metta")

(= (choices-now $offers)
   (sort-atom (map-atom (cdr-atom $offers) $ticket (preview $ticket))))
!(bind! &hall (world:new (quote ((Start lab) (Reply lab zero pass)
                                 (Reply other zero veto) (Reply other (succ zero) pass)))))
!(live:propose &hall third (local-session))
!(bind! &visit (live:propose &hall lab (local-session)))
!(let (Current $g $xs) &visit (choices-now $xs))

; A second possibility becomes available. The old ticket is stale;
; the old method can still find the first result and miss the new one.
!(bind! &rev (world:grant &hall (quote (Transform ((step one)
    (transform arrive (read (Start lab)) (make (Reply lab zero veto) (Reply lab (succ zero) pass))))))))
!(let (Offers $t) (propose &rev) (commit &rev $t))
!(let (Current $g (Offers $old)) &visit (commit $g $old))
!(let (Current $g $old) &visit (choices-now (propose $g)))
!(let (Current $g $old) &visit (world:revoke &hall $g))
!(bind! &renewed (live:propose &hall lab (local-session)))
!(let (Current $g $xs) &renewed (choices-now $xs))
!(let (Current $g $xs) &renewed (world:revoke &hall $g))
!(let (Current $g $xs) &renewed (commit $g (index-atom $xs 1)))
!(world:facts &hall)
