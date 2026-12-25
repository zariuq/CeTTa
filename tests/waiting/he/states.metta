; A guard that reads a state cell is asked again when the cell changes.
!(import! &self waiting)
!(bind! &q (new-space))
!(bind! &out (new-space))
!(bind! &lamp (new-state off))
!(bind! &other (new-state off))

(= (show $label)
   (let* (($made (collapse (transform &out (take $x) $x))) ($out (sort-atom $made))
          ($rest (collapse (get-atoms &q))) ($left (sort-atom $rest)))
     (println! ($label made $out left $left))))

!(add-atom &q (door 1))
!(await (transform &q (, (take (door $n)) (let on (get-state &lamp))) (add-atom &out (opened $n))))
!(show off)
!(let $s (change-state! &lamp dim) (show dim))
!(let $s (change-state! &other on) (show another))
!(let $s (change-state! &lamp on) (show the-change-itself))
!(show on)

; What a rule's own question does to a cell is no news for the rule.
!(bind! &looks (new-state 0))
(= (looked) (let $n (get-state &looks) (if (>= $n 50) False (let $_ (change-state! &looks (+ $n 1)) False))))
!(add-atom &q (go))
!(whenever (transform &q (, (read (go)) (let True (looked))) (add-atom &out never)))
!(println! (looked (get-state &looks)))
!(let $s (change-state! &looks 10) (println! (set-by-another (get-state &looks))))
!(println! (looked-once-more (get-state &looks)))
