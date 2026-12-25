; A rule follows the names it reads: of the space it waits at, which is where its
; list is, of one its guard asks, and of a state.
!(import! &self waiting)
!(bind! &q (new-space))
!(bind! &out (new-space))

(= (show $label)
   (let* (($made (collapse (transform &out (take $x) $x))) ($out (sort-atom $made))
          ($rest (collapse (get-atoms &q))) ($left (sort-atom $rest)))
     (println! ($label made $out left $left))))

; the space a name in a guard stands for
!(bind! &tools (new-space))
!(add-atom &q (job 1))
!(await (transform &q (, (take (job $n)) (read &tools (tool $t))) (add-atom &out (did $n $t))))
!(show no-tool)
!(bind! &tools (new-space))
!(show still-no-tool)
!(add-atom &tools (tool saw))
!(show a-tool)
; and the one it waits at
!(bind! &a (new-space))
!(await (transform &a (take (go $n)) (add-atom &out (went $n))))
!(bind! &a (new-space))
!(add-atom &a (go 1))
!(show gone)
!(let $rest (collapse (get-atoms &a)) (println! (left $rest)))
; so it is found, and cancelled, by that name
!(await (transform &a (take (go $n)) (add-atom &out (went $n))))
!(bind! &a (new-space))
!(let $rules (collapse (match (waiting &a) (await (transform &a $s $t)) here)) (println! (waits $rules)))
!(transform (waiting &a) (take (await (transform &a $s $t))) (println! cancelled))
!(add-atom &a (go 2))
!(show nobody)
!(let $rest (collapse (get-atoms &a)) (println! (left $rest)))

; one that nobody has written to yet: a guard finds nothing there, and what comes there
; first is seen, whether a pattern or code has asked for it
(= (spoken) (collapse (match &nobody (word $w) $w)))
!(await (transform &q (, (take (note $n)) (absent &night (word $w)) (let () (spoken)))
          (add-atom &out (alone $n))))
!(add-atom &q (note 1))
!(show alone)
!(await (transform &q (, (take (note $n)) (read &morning (word $w))) (add-atom &out (heard $n $w))))
!(await (transform &q (, (take (note $n)) (let ($w) (collapse (match &evening (word $v) $v))))
          (add-atom &out (heard $n $w))))
!(add-atom &q (note 2))
!(show quiet)
!(add-atom &evening (word bye))
!(show evening)
!(add-atom &q (note 3))
!(add-atom &morning (word hello))
!(show morning)

; a named state
!(change-state! lamp off)
!(add-atom &q (door 1))
!(await (transform &q (, (take (door $n)) (let on (get-state lamp))) (add-atom &out (opened $n))))
!(show off)
!(change-state! lamp dim)
!(show dim)
!(change-state! lamp on)
!(show on)
