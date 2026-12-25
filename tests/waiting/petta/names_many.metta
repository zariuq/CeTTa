; A transaction rests on every name that it has asked for, a space's or a request's, however
; many there are, and on no other.
!(import! &self waiting)
!(import! &self io)

(= (fib $n) (if (< $n 2) $n (+ (fib (- $n 1)) (fib (- $n 2)))))
(= (space $n) (atom_concat "&many" $n))
(= (fills $n) (if (== $n 0) filled (progn (add-atom (space $n) (row $n)) (fills (- $n 1)))))
(= (begins $n) (if (== $n 0) begun (let (io:pending $id) (io:submit (timer:after 600000))
                                     (progn (add-atom &ids (id $id)) (begins (- $n 1))))))
!(fills 200)
!(begins 200)

; It reads two hundred spaces while another gives new names, and asks for two hundred
; requests while another begins requests and cancels them.
(= (rows $n $sum) (if (== $n 0) $sum (rows (- $n 1) (+ $sum (length (collapse (get-atoms (space $n))))))))
(= (reads) (transaction (let* (($rows (rows 200 0)) ($_ (fib 30))) $rows)))
(= (waiting) (length (collapse (match &ids (id $id) (let (timer:status waiting $_) (io:status $id) $id)))))
(= (asks) (transaction (let* (($waiting (waiting)) ($_ (fib 30))) $waiting)))
(= (over $what $found) (progn (add-atom &over $what) $found))
(= (goes-on $what $n) (if (== $n 0) for-nothing
                          (if (== (collapse (match &over $what $what)) ())
                              (progn (acts $what $n) (goes-on $what (- $n 1)))
                              meanwhile)))
(= (acts names $n) (add-atom (atom_concat "&new" $n) $n))
(= (acts requests $n) (let (io:pending $id) (io:submit (timer:after 600000)) (io:cancel $id)))
!(println! (names (collapse (hyperpose ((over names (reads)) (goes-on names 400000))))))
!(println! (requests (collapse (hyperpose ((over requests (asks)) (goes-on requests 400000))))))

; Another transaction cancels one of them and says so in a space: it sees both or neither.
!(bind! &left (new-space))
!(add-atom &left (left 200))
(= (counts) (transaction (let* (($waiting (waiting)) ($_ (fib 30)) ($left (once (match &left (left $x) $x))))
                           (if (== $waiting $left) agree (differ $waiting $left)))))
(= (cancels $id) (let $_ (io:sleep 20)
                   (transaction (progn (io:cancel $id) (remove-atom &left (left 200)) (add-atom &left (left 199)) cancelled))))
!(let $id (index-atom (collapse (match &ids (id $id) $id)) 150)
   (println! (one-cancelled (msort (collapse (hyperpose ((counts) (cancels $id))))))))
