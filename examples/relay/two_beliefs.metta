; Two ways to believe, on the same laws. Law N says for odd N: if the
; answer to question 0 is yes, the answers 1 ... N*N are no. For even N
; it says the same with no. "No to everything" satisfies all of them.
;
; Conditional probability starts with all answers equally likely and
; excludes what the laws exclude. It swings for ever. The most undecided
; belief takes the questions in groups of 2, 4, 8, ... questions. The
; weight of the answers up to group K is the sum of the weights of their
; continuations, to the power (K+1)/(2K+6). It comes to rest.
(= (power $k) (/ (+ $k 1.0) (* 2 (+ $k 3))))
(= (two-to $x) (pow-math 2.0 $x))
(= (doubled $k) (if (== $k 0) 1 (* 2 (doubled (- $k 1)))))
; The first question of group K.
(= (first $k) (- (doubled (+ $k 1)) 2))
(= (max2 $x $y) (if (> $x $y) $x $y))

; Logarithms to the base two. After an answer to question 0 that forces
; questions 1 ... S to no, all other questions are open.
(= (weight $k $s)
   (if (> (first (+ $k 1)) $s) (* (+ $k 1) (doubled (+ $k 1)))
     (* (power $k)
        (+ (max2 0 (- (first (+ $k 2)) (+ $s 1))) (weight (+ $k 1) $s)))))
(= (behind $s) (+ (if (> $s 0) 0 1) (weight 0 $s)))

(= (share $yes $no) (/ 1.0 (+ 1.0 (two-to (- $no $yes)))))
(= (rounded $x) (/ (floor-math (+ (* $x 10000) 0.5)) 10000.0))
; What the first N laws force after yes and after no.
(= (forced $n) (if (< $n 2) (Forced 0 0)
   (let $last (- $n 1) (let $before (- $n 2)
     (if (== (% $last 2) 1) (Forced (* $last $last) (* $before $before))
                            (Forced (* $before $before) (* $last $last)))))))
!(map-atom (range-atom 0 14) $n
   (let (Forced $yes $no) (forced $n)
     (Laws $n (conditional (rounded (share (- 0 $yes) (- 0 $no))))
              (undecided (rounded (share (behind $yes) (behind $no)))))))
