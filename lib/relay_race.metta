; Exact weighted choice from an explicit supply of bits. The half-open
; interval [lo,hi) is what the available prefix tells us. No fresh draw
; is made at suspension, and suffix bits are returned uninspected.
!(import-as! &self probability dm)

(= (race:weight $entry)
   (case $entry
     (((Bid $label $weight)
        (if (dm:exact $weight) (if (>= $weight 0) $weight Invalid) Invalid))
      ($else Invalid))))
(= (race:total $offers)
   (if (== (get-metatype $offers) Expression)
      (foldl-atom $offers 0 $acc $e
        (let $w (race:weight $e)
          (if (or (== $acc Invalid) (== $w Invalid)) Invalid (+ $acc $w))))
      Invalid))

; A label can appear more than once. Its slot number records the
; actual offer and is not a permission to execute it.
(= (race:locate $offers $i $lo $hi)
   (if (== $offers ()) Undecided
      (let ((Bid $label $w) $rest) (decons-atom $offers)
        (if (>= $lo $w)
            (race:locate $rest (+ 1 $i) (- $lo $w) (- $hi $w))
            (if (<= $hi $w) (Selected $i $label) Undecided)))))

(= (race:draw $offers $bits)
    (case (race:total $offers)
      ((Invalid Invalid) (0 Quiescent)
       ($mass (race:read $offers 0 $mass $bits)))))

(= (race:resume $state $bits)
    (case $state
      (((NeedBits $offers $lo $hi)
        (let $mass (race:total $offers)
          (if (and (dm:exact $mass) (and (dm:exact $lo) (dm:exact $hi)))
            (if (and (>= $lo 0) (and (< $lo $hi) (<= $hi $mass)))
                (race:read $offers $lo $hi $bits)
                Invalid)
            Invalid)))
       ($else Invalid))))

(= (race:read $offers $lo $hi $bits)
    (if (== (get-metatype $bits) Expression)
      (case (race:locate $offers 0 $lo $hi)
        (((Selected $i $label) (Chosen $i $label $bits))
         (Undecided
          (if (== $bits ()) (NeedBits $offers $lo $hi)
            (let* ((($b $rest) (decons-atom $bits))
                   ($mid (/ (+ $lo $hi) 2)))
              (if (== $b 0) (race:read $offers $lo $mid $rest)
                 (if (== $b 1) (race:read $offers $mid $hi $rest) Invalid)))))))
      Invalid))

; Ask a supplied source only on an undecided cut. The source may itself
; suspend. It can log entropy, replay, or supply an experimental bias.
(= (race:drive $read-bit $state)
   (case $state
     (((NeedBits $bids $lo $hi)
        (let $b ($read-bit ())
          (race:drive $read-bit (race:resume $state (cons-atom $b ())))))
      ($done $done))))
