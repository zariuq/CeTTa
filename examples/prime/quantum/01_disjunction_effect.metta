; The disjunction effect in the Prisoner's Dilemma, with exact Gaussian-integer amplitudes.
; Data: Shafir and Tversky, Cognitive Psychology 24 (1992) 449-474: 97% of players defect when
; told that the other defected, 84% when told that the other cooperated, 63% when not told.

; Gaussian integers (G re im), their sum, Born weight and cross term 2 Re(z conj w).
(= (gadd (G $a $b) (G $c $d)) (G (+ $a $c) (+ $b $d)))
(= (born (G $a $b)) (+ (* $a $a) (* $b $b)))
(= (cross (G $a $b) (G $c $d)) (* 2 (+ (* $a $c) (* $b $d))))

; Two histories over four end states: d1 d2 (the player defects), c1 c2 (the player cooperates).
; Each history has Born weight 900: the not-told player is the equal superposition of the two.
(= (history other-defected) (state (G -1 0) (G 26 14) (G 5 1) (G 1 0)))
(= (history other-cooperated) (state (G 12 0) (G -24 -6) (G -6 6) (G -6 6)))

; Not told: nothing records the other's move, so the histories add at each end state.
(= (unrecorded (state $a1 $a2 $a3 $a4) (state $b1 $b2 $b3 $b4))
   (state (gadd $a1 $b1) (gadd $a2 $b2) (gadd $a3 $b3) (gadd $a4 $b4)))

(= (defect-weight (state $d1 $d2 $c1 $c2)) (+ (born $d1) (born $d2)))
(= (cooperate-weight (state $d1 $d2 $c1 $c2)) (+ (born $c1) (born $c2)))
(= (readout $s) (defect (defect-weight $s) of (+ (defect-weight $s) (cooperate-weight $s))))
(= (is-percent $p (defect $w of $total)) (== (* 100 $w) (* $p $total)))

; Told: the other's move is recorded, and each history reads alone: 97% and 84%.
!(readout (history other-defected))
!(is-percent 97 (readout (history other-defected)))
!(readout (history other-cooperated))
!(is-percent 84 (readout (history other-cooperated)))

; Not told: 63%.
!(readout (unrecorded (history other-defected) (history other-cooperated)))
!(is-percent 63 (readout (unrecorded (history other-defected) (history other-cooperated))))

; Recorded, the same preparation reads as the total-probability mixture with weight 1/2 on each
; history: 1629 of 1800, that is 181/200. Every mixture of 97% and 84% is at least 84%.
(= (recorded $x $y) (defect (+ (defect-weight $x) (defect-weight $y))
                     of (+ (+ (defect-weight $x) (cooperate-weight $x))
                           (+ (defect-weight $y) (cooperate-weight $y)))))
!(recorded (history other-defected) (history other-cooperated))
!(== (* 200 1629) (* 181 1800))
!(and (< 63 84) (< 84 97))

; The deviation is the interference term: the cross terms at the end states of defection.
(= (cross-defect (state $a1 $a2 $a3 $a4) (state $b1 $b2 $b3 $b4)) (+ (cross $a1 $b1) (cross $a2 $b2)))
(= (cross-cooperate (state $a1 $a2 $a3 $a4) (state $b1 $b2 $b3 $b4)) (+ (cross $a3 $b3) (cross $a4 $b4)))
!(cross-defect (history other-defected) (history other-cooperated))
!(== (+ 1629 (cross-defect (history other-defected) (history other-cooperated))) 189)

; The histories are not orthogonal: their cross terms sum to -1500, not 0. An orthogonal pair with
; the told rates would need a cooperating cross term of at least 21% of the total weight, 378 of
; 1800, and Cauchy-Schwarz bounds its square by 4 * 27 * 144 here: 378 squared exceeds it.
!(+ (cross-defect (history other-defected) (history other-cooperated))
    (cross-cooperate (history other-defected) (history other-cooperated)))
!(> (* 378 378) (* 4 (* 27 144)))
