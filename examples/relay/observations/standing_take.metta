; Compile Relay.module at Ordinary and grant it as &image.
!(import! &self guest)
!(import! &self theory)
!(import-as! &self numerals nat)
!(bind! &desk (new-space))
!(add-atom &desk (job bay 2))
!(add-atom &desk (bid bay 1))
!(add-atom &desk (bid bay 3))

(= (batch (Delivered $seen (Remaining $left)))
   (let $results (map-atom $seen (seen $key ("Answer" $v ("Start")))
                   (nat:read (theory:read-result $v)))
     (Batch (sort-atom $results) (Left (size-atom $left)))))

(= (run-join $label $query)
   (let (Projection $fn $text) (guest:project (Space &desk ()) $query 20)
     (case (guest:readings (document:text &image) $text 600000 Store)
       (((Report $batches $unproved (Withheld 0) (Waiting 0))
         (Runs $label (sort-atom (map-atom $batches $b (batch $b)))))
        ($other (Unconfirmed $label $other))))))

; Either bidder can win. The same job cannot go to both.
!(run-join award
    (quote (transform &self (, (take (job $k $x)) (read (bid $k $y))) (+ $x $y))))

; A job cannot serve as its own witness.
!(bind! &witness
    (quote (transform &self (, (take (job $k $x)) (read (job $k $y))) (+ $x $y))))
!(run-join alone &witness)
!(add-atom &desk (job bay 2))
!(add-atom &desk (job bay 2))
!(run-join witnessed &witness)
!(run-join paired
    (quote (transform &self (, (take (job $k $x)) (take (job $k $y))) (+ $x $y))))

; The receiving jobs each had their own store.
!(Original (count (reify (match &desk (job bay $n) $n))))
