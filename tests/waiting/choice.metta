; A choice that waits takes one message, once, and leaves the others where they
; are: a reply and a cancellation can never both win.
!(import! &self waiting)
!(bind! &q (new-space))
!(bind! &out (new-space))

(= (show $label)
   (let* (($made (collapse (get-atoms &out))) ($out (sort-atom $made))
          ($rest (collapse (get-atoms &q))) ($left (sort-atom $rest))
          ($rules (collapse (get-atoms (waiting &q)))))
     (println! ($label took $out left $left rules (size-atom $rules)))))
(= (clear)
   (let* (($a (collapse (transform &q (take $x) $x)))
          ($b (collapse (transform &out (take $x) $x))))
     done))
(= (reply-or-cancel)
   (await (choose (transform &q (take (reply $x)) (add-atom &out (reply $x)))
                  (transform &q (take (cancel $y)) (add-atom &out (cancel $y))))))

; both are there: the first alternative that can take, takes
!(transform &q () (, (add-atom &q (reply 42)) (add-atom &q (cancel now))))
!(reply-or-cancel)
!(show both-there)
!(clear)

; the cancellation comes first, the reply after it
!(reply-or-cancel)
!(show nothing-there)
!(transform &q () (add-atom &q (cancel now)))
!(show cancelled)
!(transform &q () (add-atom &q (reply 42)))
!(show too-late)
!(clear)

; the reply comes first
!(reply-or-cancel)
!(transform &q () (add-atom &q (reply 42)))
!(show replied)
!(transform &q () (add-atom &q (cancel now)))
!(show no-longer-asked)
!(clear)

; both come in one act
!(reply-or-cancel)
!(transform &q () (, (add-atom &q (cancel now)) (add-atom &q (reply 42))))
!(show both-come)
!(clear)

; the alternatives wait at two spaces, and the rule leaves both at once
!(bind! &stop (new-space))
!(await (choose (transform &q (take (answer $v)) (add-atom &out (replied $v)))
                (transform &stop (take stop) (add-atom &out cancelled))))
!(transform &stop () (add-atom &stop stop))
!(transform &q () (add-atom &q (answer 42)))
!(show two-spaces)
!(clear)

; alternatives that a function has made
(= (on $kind $space) (quote (transform $space (take ($kind $x)) (add-atom &out ($kind $x)))))
!(let* (($mail (on mail &q)) ($bell (on bell &stop))) (await (choose $mail $bell)))
!(transform &stop () (add-atom &stop (bell 1)))
!(transform &q () (add-atom &q (mail 2)))
!(show made)
