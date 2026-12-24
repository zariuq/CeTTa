; Processes side by side.  Each is a rule that waits for nothing, so it is listed and
; cancelled as any other is, and stands in the same line.
!(import! &self waiting)
!(bind! &q (new-space))
!(bind! &out (new-space))

(= (show $label)
   (let* (($made (collapse (transform &out (take $x) $x))) ($out (sort-atom $made))
          ($rules (collapse (get-atoms (waiting &self)))))
     (println! ($label made $out still (size-atom $rules)))))
(= (note $x) (add-atom &out $x))
(= (work $n) (* $n $n))

; two that work, and a rule that joins what they make
!(par (let $x (work 3) (add-atom &q (left $x)))
      (let $y (work 4) (add-atom &q (right $y))))
!(await (transform &q (, (take (left $x)) (take (right $y))) (let $total (+ $x $y) (note $total))))
!(show joined)

; what has not begun is listed, and can be cancelled
(= (three)
   (let* (($none (par (note 1) (note 2) (note 3)))
          ($gone (remove-atom (waiting &self) (await (transform &self () (note 2)))))
          ($listed (collapse (match (waiting &self) (await (transform $here () (note $x))) $x)))
          ($left (sort-atom $listed)))
     (println! (answered $none listed $left))))
!(three)
!(show two-of-three)

; what is bound around them goes with each, and what each binds is its own
!(let $n 5 (par (note $n) (let $m 6 (note $m)) (let $m 7 (note $m))))
!(show each)

; one that starts others: the next expression finds them all done
(= (spread $n) (if (== $n 0) (note 1) (par (spread (- $n 1)) (spread (- $n 1)))))
!(par (spread 5))
!(let $all (collapse (transform &out (take $x) $x)) (println! (leaves (size-atom $all))))

; one that waits itself
!(par (await (transform &q (take (job $x)) (note $x))) (add-atom &q (job 8)))
!(show waited)
!(par (await (transform &q (take (job $x)) (note $x))))
!(show waits)
!(add-atom &q (job 9))
!(show done)
