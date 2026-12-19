!(msort
   (collapse
     (hyperpose
       ((msort (collapse (hyperpose (a b))))
        c))))

; Equal siblings and equal answers inside a sibling retain their multiplicity.
!(msort
   (collapse
     (hyperpose
       ((msort (collapse (hyperpose (c a a))))
        (msort (collapse (hyperpose ((msort (collapse (hyperpose (c b b)))) b))))
        (msort (collapse (hyperpose (c a a))))))))
