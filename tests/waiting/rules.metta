; The rules that wait at a space are atoms of a space of their own, (waiting S):
; they can be seen, cancelled, one of two that are equal, and left, also by a
; firing together with whatever else it takes and makes.
!(import! &self waiting)
!(bind! &q (new-space))
!(bind! &out (new-space))

(= (show $label)
   (let* (($made (collapse (transform &out (take $x) $x))) ($out (sort-atom $made))
          ($rest (collapse (get-atoms &q))) ($left (sort-atom $rest))
          ($rules (collapse (get-atoms (waiting &q)))))
     (println! ($label made $out left $left rules (size-atom $rules)))))
(= (clear)
   (let* (($a (collapse (transform &q (take $x) $x)))
          ($b (collapse (transform (waiting &q) (take $x) taken))))
     done))
(= (hello) (await (transform &q (take (msg $n)) (add-atom &out (hello $n)))))
(= (howdy) (whenever (transform &q (take (msg $n)) (add-atom &out (howdy $n)))))

; a rule is no message
!(hello)
!(let $got (collapse (transform &q (take $anything) $anything)) (println! (messages $got)))
!(let $got (collapse (get-atoms &q)) (println! (atoms $got)))
!(show one-waits)

; cancel: every rule of that form, then one of two that are equal
!(hello)
!(howdy)
!(let $a (collapse (transform (waiting &q) (take (await $firing)) taken)) (println! (cancelled $a)))
!(show the-other-stays)
!(add-atom &q (msg 1))
!(show served)
!(howdy)
!(howdy)
!(let $a (collapse (transform (waiting &q) (once (take $rule)) taken)) (println! (cancelled $a)))
!(show two-of-three)
!(clear)

; a firing that takes a message and a rule: a request to stop cancels the server
!(howdy)
!(whenever (transform &q (, (take (stop now)) (take (waiting &q) (whenever (transform $s (take (msg $n)) $then))))
                         (add-atom &out stopped)))
!(add-atom &q (msg 2))
!(show serving)
!(add-atom &q (stop now))
!(show stopping)
!(add-atom &q (msg 3))
!(show nobody-serves)
!(add-atom &q (stop now))
!(show nobody-to-stop)
!(clear)

; a firing that leaves a rule, and one that asks that none waits
!(await (transform &q (take (start from $k))
                      (await (transform &q (take (msg $n))
                                        (let $m (+ $k $n) (add-atom &out (served $m))))) (waiting &q)))
!(add-atom &q (start from 10))
!(show ann-waits)
!(await (transform &q (, (take (last one)) (absent (waiting &q) (await (transform $s (take (msg $n)) $then))))
                      (add-atom &out (served 0))))
!(add-atom &q (last one))
!(show ann-still-waits)
!(add-atom &q (msg 4))
!(show ann-is-served)

; what lies there and is no rule just lies there
!(add-atom (waiting &q) (a note))
!(add-atom &q (msg 5))
!(show a-note)
!(let $got (collapse (get-atoms (waiting &q))) (println! (there $got)))
