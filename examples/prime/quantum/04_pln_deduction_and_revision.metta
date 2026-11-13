; A quantum reading of PLN: deduction on Born readouts against the coherent computation, and
; revision, which is exact for recorded evidence and fails for unrecorded evidence.

(= (gadd (G $a $b) (G $c $d)) (G (+ $a $c) (+ $b $d)))
(= (born (G $a $b)) (+ (* $a $a) (* $b $b)))
(= (cross (G $a $b) (G $c $d)) (* 2 (+ (* $a $c) (* $b $d))))

; Exact rationals (Q numerator denominator), compared by cross-multiplication.
(= (qadd (Q $a $b) (Q $c $d)) (Q (+ (* $a $d) (* $c $b)) (* $b $d)))
(= (qsub (Q $a $b) (Q $c $d)) (Q (- (* $a $d) (* $c $b)) (* $b $d)))
(= (qmul (Q $a $b) (Q $c $d)) (Q (* $a $c) (* $b $d)))
(= (qdiv (Q $a $b) (Q $c $d)) (Q (* $a $d) (* $b $c)))
(= (q= (Q $a $b) (Q $c $d)) (== (* $a $d) (* $c $b)))

; The Born probability of yes from the weights of yes and no.
(= (born-probability $yes $no) (Q $yes (+ $yes $no)))

; PLN deduction: sAC = sAB sBC + (1 - sAB) (sC - sB sBC) / (1 - sB).
(= (deduction $sAB $sBC $sB $sC)
   (qadd (qmul $sAB $sBC)
         (qmul (qsub (Q 1 1) $sAB) (qdiv (qsub $sC (qmul $sB $sBC)) (qsub (Q 1 1) $sB)))))

; A Mach-Zehnder interferometer: arm B or notB from A, each with amplitude 1; detectors C and D.
(= (route B C) (G 1 0))
(= (route B D) (G 1 0))
(= (route notB C) (G 1 0))
(= (route notB D) (G -1 0))

; With the arm recorded, the Born readouts.
(= (sAB) (born-probability (born (G 1 0)) (born (G 1 0))))
(= (sBC) (born-probability (born (route B C)) (born (route B D))))
(= (sB) (Q 1 2))
(= (recorded $detector) (+ (born (route B $detector)) (born (route notB $detector))))
(= (sC) (born-probability (recorded C) (recorded D)))
!(sAB)
!(sBC)
!(sC)
; Deduction gives P(C|A) = 1/2, the recorded readout.
!(deduction (sAB) (sBC) (sB) (sC))
!(q= (deduction (sAB) (sBC) (sB) (sC)) (Q 1 2))

; With the arm unrecorded, the routes to each detector interfere: C reads 1, D reads 0.
(= (coherent $detector) (born (gadd (route B $detector) (route notB $detector))))
!(born-probability (coherent C) (coherent D))
!(q= (born-probability (coherent C) (coherent D)) (Q 1 1))
; The difference from deduction is the cross term of the two routes to C over the total weight.
!(q= (qsub (born-probability (coherent C) (coherent D)) (Q 1 2))
     (Q (cross (route B C) (route notB C)) (+ (coherent C) (coherent D))))

; Revision. Two halves, each with a yes path and a no path: yes carries 1 and -1, no carries 1.
; Each half reads 1/2, and revising the two halves gives 1/2.
!(born-probability (born (G 1 0)) (born (G 1 0)))
!(born-probability (born (G -1 0)) (born (G 1 0)))
; Recorded (the half is kept), the union adds Born weights: 1/2, the revision.
!(born-probability (+ (born (G 1 0)) (born (G -1 0))) (+ (born (G 1 0)) (born (G 1 0))))
; Unrecorded (the paths end in shared states), the union adds amplitudes: 0.
!(born-probability (born (gadd (G 1 0) (G -1 0))) (born (gadd (G 1 0) (G 1 0))))
