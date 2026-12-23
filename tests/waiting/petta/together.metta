; Rules that are ready together have their turns on all workers there are.  What
; comes of it is what one worker could have done.
!(import! &self waiting)
!(bind! &q (new-space))

(= (among $n) (if (== $n 0) (empty) (superpose ($n (among (- $n 1))))))
; PROCESS is a rule that waits for nothing
(: start (-> Atom %Undefined%))
(= (start $process) (add-atom (waiting &q) (await (transform &q () $process))))
(= (how-many $label $space)
   (let* (($all (collapse (get-atoms $space))) ($each (unique-atom $all))
          ($rules (collapse (get-atoms (waiting &q)))))
     (println! ($label (length $all) each once (== (length $all) (length $each))
                waiting (length $rules)))))

; a space is named by the first of them that writes to it, for all of them, and
; so is what an expression names after them
!(length (collapse (let $i (among 60) (start (progn (add-atom &noted (first $i)) (add-atom &noted (second $i)))))))
!(how-many noted &noted)
!(length (collapse (let $i (among 60) (start (progn (add-atom &noted (third $i)) (add-atom &also (first $i)))))))
!(how-many noted &noted)
!(how-many also &also)

; one that starts others: the next expression finds them all done
(= (spread $n) (if (== $n 0) (add-atom &leaves (leaf (random-int 0 1000000000)))
                             (progn (start (spread (- $n 1))) (start (spread (- $n 1))))))
!(start (spread 6))
!(let $all (collapse (get-atoms &leaves)) (println! (leaves (length $all))))

; each on a channel of its own, one step after another
(= (channel $c)
   (whenever (transform &steps (take (at $c $n))
                                (if (== $n 0) (add-atom &ends (end $c))
                                              (let $m (- $n 1) (add-atom &steps (at $c $m)))))))
!(length (collapse (let $c (among 8) (channel $c))))
!(length (collapse (let $c (among 8) (add-atom &steps (at $c 40)))))
!(how-many ends &ends)
!(let $rest (collapse (get-atoms &steps)) (println! (steps left (length $rest))))

; forty that spend seven of a hundred
!(add-atom &purse (money 100))
(= (buy $i)
   (await (choose (transform &purse (, (take (money $m)) (let True (>= $m 7)) (let $left (- $m 7)))
                                    (progn (add-atom &purse (money $left)) (add-atom &bought (thing $i))))
                  (transform &purse (, (read (money $m)) (let True (< $m 7))) (add-atom &refused (thing $i))))))
!(length (collapse (let $i (among 40) (start (buy $i)))))
!(how-many bought &bought)
!(how-many refused &refused)
!(let $rest (collapse (get-atoms &purse)) (println! (purse $rest)))

; a state that is read and set within one transaction loses no count
!(change-state! count 0)
(= (count-one) (transaction (let $n (get-state count) (change-state! count (+ $n 1)))))
!(length (collapse (let $i (among 40) (start (count-one)))))
!(let $n (get-state count) (println! (count $n)))
