; What a file leaves in HE: a module's rules and answers wait at the module's own space, and
; those of a file that is included at the program's.
!(import! &self waiting)
!(import! &self io)
(= (answer-at $space) (await (transform $space (take (io:event $id $answer)) (println! (answered $answer)))))
(= (rules-at $space) (let $rules (collapse (get-atoms (waiting $space))) (size-atom $rules)))

!(import! &other ../parts/leaves)
!(add-atom &other (order 1))
!(answer-at &other)
!(include ../parts/leaves)
!(add-atom &self (order 2))
!(answer-at &self)
!(println! (rules (rules-at &other) (rules-at &self)))

; Nothing of a module that fails waits at the program's space.
!(let $refused (collapse (import! &third ../parts/leaves_and_fails)) (println! (refused (size-atom $refused))))
!(add-atom &self (order 3))
; Of a file that is included and fails the rule stays where the profile keeps the rows that
; came before the fault.  The request goes on.
!(let $refused (collapse (include ../parts/leaves_and_fails)) (println! (refused (size-atom $refused))))
!(let* (($rows (collapse (match &self (row $n) $n)))
        ($rules (collapse (match (waiting &self) (whenever (transform $s $from (println! (served $n and gone)))) $n))))
   (println! (together (== (size-atom $rows) (+ 1 (size-atom $rules))) (rules-at &self))))
!(answer-at &self)
