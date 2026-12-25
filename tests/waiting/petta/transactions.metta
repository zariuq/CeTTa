; A transaction's changes are one change for the rules that wait, and what fails
; has changed nothing, rules included.
!(import! &self waiting)
!(bind! &q (new-space))
!(bind! &out (new-space))

(= (show $label)
   (let* (($made (collapse (transform &out (take $x) $x))) ($out (sort-atom $made))
          ($rest (collapse (transform &q (take $x) $x))) ($left (sort-atom $rest))
          ($rules (collapse (get-atoms (waiting &q)))))
     (println! ($label made $out left $left rules (size-atom $rules)))))
(= (await-go) (await (transform &q (take (go $n)) (add-atom &out (went $n)))))

!(await-go)
!(transaction (progn (add-atom &q (go 1)) (add-atom &q (other))))
!(show committed)
!(await-go)
!(collapse (transaction (progn (add-atom &q (go 2)) (superpose ()))))
!(show failed)
!(add-atom &q (go 3))
!(show after-it)

; a rule left in a transaction waits once the transaction has ended well
!(transaction (progn (add-atom &q (go 4)) (await-go)))
!(show left-and-served)
!(collapse (transaction (progn (await-go) (superpose ()))))
!(show never-left)
!(transaction (await-go))
!(show left)
; and one taken in a transaction that fails is still there
!(collapse (transaction (progn (remove-atom (waiting &q) (await $firing)) (superpose ()))))
!(add-atom &q (go 5))
!(show still-there)

; a transaction reads what it has written: its own rule and its own message
!(transaction (progn (await-go) (add-atom &q (go 6)) (println! (inside (size-atom (collapse (get-atoms (waiting &q))))))))
!(show afterwards)

; a rule may use a transaction in what follows from it
!(await (transform &q (take (go $n))
    (transaction (progn (add-atom &out (first $n)) (add-atom &out (second $n))))))
!(await (transform &q (take (stop $n))
    (transaction (progn (add-atom &out (third $n)) (superpose ())))))
!(superpose ((add-atom &q (go 7)) (add-atom &q (stop 7))))
!(show in-what-follows)

; what a transaction has printed is seen, whether it stands or not
!(println! (failed (collapse (transaction (progn (println! printed) (add-atom &out written) (empty))))))
!(show printed-and-failed)
