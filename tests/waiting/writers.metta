; Whoever changes what a rule waits for, by whatever means, the rule fires.
!(import! &self waiting)
!(bind! &q (new-space))
!(bind! &out (new-space))
!(bind! &elsewhere (new-space))

(= (show $label)
   (let* (($made (collapse (transform &out (take $x) $x))) ($out (sort-atom $made))
          ($rest (collapse (transform &q (take $x) $x))) ($left (sort-atom $rest))
          ($rules (collapse (get-atoms (waiting &q)))))
     (println! ($label made $out left $left rules (size-atom $rules)))))
(= (await-go) (await (transform &q (take (go $n)) (add-atom &out (went $n)))))
(= (await-quiet) (await (transform &q (absent (busy $n)) (add-atom &out quiet))))

!(await-go)
!(add-atom &q (go 1))
!(show by-add-atom)

; an absence becomes true
!(add-atom &q (busy 1))
!(await-quiet)
!(remove-atom &q (busy 1))
!(show by-remove-atom)
!(add-atom &q (busy 1))
!(await-quiet)
!(transform &q (take (busy $n)) taken)
!(show by-taking)

; made by a transform's template, and by one that writes into a space
!(await-go)
!(transform &elsewhere () (add-atom &q (go 2)))
!(show by-making)
!(await-go)
!(add-atom &elsewhere (seed 3))
!(transform &elsewhere (take (seed $n)) (go $n) &q)
!(show by-writing)

; an expression that changes several things: the rules look when it is done
!(add-atom &q (busy 4))
!(await-go)
!(await-quiet)
!(let* (($a (remove-atom &q (busy 4))) ($b (add-atom &q (busy 5))) ($c (add-atom &q (go 4)))) three)
!(show one-expression)
!(show and-nothing-more)

; what comes and goes again within one expression was never there
!(await-go)
!(let* (($a (add-atom &q (go 5))) ($b (remove-atom &q (go 5)))) gone)
!(show come-and-gone)
!(add-atom &q (go 6))
!(show and-here)
