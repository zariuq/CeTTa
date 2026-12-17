; Three binary observations. Each pair chart records two one-event
; probabilities and the probability that both events occurred. The
; shared event is named twice, so disagreement is observable.
(= (dm:exact $x)
   (if (== (get-metatype $x) Grounded)
      (if (== (type:infer $x) (Typed Number)) (== (- $x $x) 0) False)
      False))
(= (dm:prob $x)
   (if (dm:exact $x) (and (>= $x 0) (<= $x 1)) False))
(= (dm:all $xs)
   (foldl-atom $xs True $ok $x (and $ok (dm:prob $x))))
(= (dm:chart $a $b $p)
   (and (and (<= $p $a) (<= $p $b)) (<= (+ $a $b) (+ 1 $p))))
(= (dm:join $charts)
   (case $charts
     (((Charts (AB $a $b $x) (AC $aa $c $y) (BC $bb $cc $z))
        (if (dm:all ($a $b $x $aa $c $y $bb $cc $z))
            (if (and (dm:chart $a $b $x) (and (dm:chart $aa $c $y) (dm:chart $bb $cc $z)))
                (if (and (== $a $aa) (and (== $b $bb) (== $c $cc)))
                    (dm:bounds $a $b $c $x $y $z)
                    Disagree)
                InvalidPair)
            Malformed))
      ($other Malformed))))

; Nonnegativity of the eight cells is exactly one interval for
; t = P(A and B and C). Return the two bounds even on conflict.
(= (dm:upper $a $b $c $x $y $z)
   (- (+ (+ 1 $x) (+ $y $z)) (+ $a (+ $b $c))))
(= (dm:bounds $a $b $c $x $y $z)
   (let* (($lo (foldl-atom ((- (+ $x $y) $a) (- (+ $x $z) $b) (- (+ $y $z) $c))
                      0 $best $v (if (> $v $best) $v $best)))
          ($hi (foldl-atom ($x $y $z) (dm:upper $a $b $c $x $y $z)
                      $best $v (if (< $v $best) $v $best))))
     (if (<= $lo $hi) (Models $lo $hi) (Inconsistent $lo $hi))))

; Weights in order 000, 001, ..., 111. These cells exhaust the
; possibilities, not just a selected coupling.
(= (dm:law $charts $t)
   (case (dm:join $charts)
     (((Models $lo $hi)
        (if (dm:prob $t)
          (if (and (<= $lo $t) (<= $t $hi))
            (let (Charts (AB $a $b $x) (AC $aa $c $y) (BC $bb $cc $z)) $charts
              (Law (- (dm:upper $a $b $c $x $y $z) $t)
                   (- (+ $c $t) (+ $y $z)) (- (+ $b $t) (+ $x $z)) (- $z $t)
                   (- (+ $a $t) (+ $x $y)) (- $y $t) (- $x $t) $t))
            (Outside $lo $hi))
          Malformed))
      ($other $other))))

; The middle event screens A from C precisely on both occupied
; branches. Use masses, not conditionals on empty events.
(= (dm:infer $charts $t)
   (case (dm:law $charts $t)
     (((Law $u $v $w $i $j $k $l $m)
        (let (Charts (AB $a $b $x) (AC $aa $c $y) (BC $bb $cc $z)) $charts
          (if (== $a 0) ImpossibleCondition
            (let* (($pos (if (== $b 0) 0 (* $x (/ $z $b))))
                   ($neg (if (== $b 1) 0 (* (- $a $x) (/ (- $c $z) (- 1 $b)))))
                   ($check (and (== $t $pos) (== (- $y $t) $neg))))
              (if $check (Screened (/ $y $a))
                  (Comparison (Observed (/ $y $a)) (AssumingScreening (/ (+ $pos $neg) $a))))))))
      ($other $other))))
