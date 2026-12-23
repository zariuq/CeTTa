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
