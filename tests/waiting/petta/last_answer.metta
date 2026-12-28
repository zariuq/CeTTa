; What follows from the last answer of a firing takes the place of the firing: also where
; one answer is enough, and where a transaction undoes the firing with what follows it.
!(import! &self waiting)
!(bind! &q (new-space))
!(bind! &out (new-space))

(= (show $label)
   (let* (($made (collapse (transform &out (take $x) $x))) ($out (sort-atom $made))
          ($rest (collapse (transform &q (take $x) $x))) ($left (sort-atom $rest))
          ($rules (collapse (transform (waiting &q) (take $x) gone))))
     (println! ($label made $out left $left rules (size-atom $rules)))))
(= (put $atoms) (let $a (collapse (let $x (superpose $atoms) (add-atom &q $x))) ()))
(= (odd $n) (if (== (% $n 2) 1) (odd-one $n) (superpose ())))
(= (take-one) (choose (transform &q (take (n $x)) (took $x))))
(= (take-parts) (choose (transform &q (take (n $x)) (, (left $x) (right $x)))))

; one answer is enough, and no more is taken for it
!(put ((n 1) (n 2) (n 3) (n 4)))
!(println! (once-of-one (collapse (once (take-one)))))
!(println! (once-of-two (collapse (once (take-parts)))))
!(println! (once-around (collapse (once (let $i (superpose (1 2)) (let $r (take-one) (odd $i)))))))
!(show once)

; what fails behind it undoes it in a transaction, and only there
!(put ((n 2)))
!(println! (undone (collapse (transaction (let $r (take-one) (superpose ()))))))
!(show undone)
!(put ((n 2)))
!(println! (not-undone (collapse (let $r (take-one) (superpose ())))))
!(show not-undone)
!(put ((n 2)))
!(println! (undone-one (collapse (transaction (let $r (choose (transform &q (take (n $x)) $x)) (odd $r))))))
!(show undone-one)
!(put ((n 3)))
!(println! (second-stands (collapse (transaction (let $r (choose (transform &q (take (n $x)) (, 2 $x))) (odd $r))))))
!(show second-stands)
!(put ((n 1)))
!(println! (inner (collapse (transaction (progn (add-atom &out before) (let $r (once (transaction (take-one))) (got $r)))))))
!(show inner)

; an error behind it is that of who stands around it
!(put ((n 1)))
!(println! (caught (case (catch (let $r (take-one) (/ 1 foo))) (((Error $what $where) error) ($else $else)))))
!(put ((n 1)))
!(println! (caught-second (case (catch (collapse (let $r (take-parts) (if (== $r (right 1)) (/ 1 foo) $r))))
     (((Error $what $where) error) ($else $else)))))
!(show caught)
