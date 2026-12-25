; Branches that run at once share the spaces and the rules that wait there: no
; message is lost or taken twice, and each rule fires once.
!(import! &self waiting)
!(bind! &q (new-space))
!(bind! &out (new-space))

(= (among $n) (if (== $n 0) (empty) (superpose ($n (among (- $n 1))))))
(= (tally $label)
   (let* (($all (collapse (transform &out (take $x) $x))) ($each (unique-atom $all))
          ($left (collapse (get-atoms &q))) ($rules (collapse (get-atoms (waiting &q)))))
     (println! ($label (length $all) each once (== (length $all) (length $each))
                left (length $left) rules (length $rules)))))

; one server, eight that offer
(= (offer $b) (let $i (among 40) (add-atom &q (m $b $i))))
!(whenever (transform &q (take (m $b $i)) (add-atom &out (m $b $i))))
!(length (collapse (hyperpose ((offer 1) (offer 2) (offer 3) (offer 4) (offer 5) (offer 6) (offer 7) (offer 8)))))
!(tally offered)

; each leaves a rule and offers a message, whoever takes it
(= (exchange $b)
   (let $i (among 10)
     (let* (($r (await (transform &q (take (n $x)) (add-atom &out (rule $b $i)))))
            ($a (add-atom &q (n $i))))
       done)))
!(length (collapse (hyperpose ((exchange 1) (exchange 2) (exchange 3) (exchange 4) (exchange 5) (exchange 6)))))
!(tally exchanged)
; the same, each message seen once
(= (relay $b)
   (let $i (among 10)
     (let* (($r (await (transform &q (take (n $x)) (add-atom &out (message $x)))))
            ($a (add-atom &q (n (+ (* 100 $b) $i)))))
       done)))
!(length (collapse (hyperpose ((relay 1) (relay 2) (relay 3) (relay 4) (relay 5) (relay 6)))))
!(tally relayed)

; a firing that takes from two spaces
!(bind! &bolts (new-space))
!(bind! &nuts (new-space))
(= (bring-bolts $b) (let $i (among 30) (add-atom &bolts (bolt $b $i))))
(= (bring-nuts $b) (let $i (among 25) (add-atom &nuts (nut $b $i))))
!(whenever (transform &bolts (, (take (bolt $b $i)) (take &nuts (nut $c $j))) (add-atom &out (pair $b $i))))
!(length (collapse (hyperpose ((bring-bolts 1) (bring-nuts 1) (bring-bolts 2) (bring-nuts 2)))))
!(tally paired)
!(println! (bolts (length (collapse (get-atoms &bolts))) nuts (length (collapse (get-atoms &nuts)))))

; a reply and a cancellation at the same time: one of them, the other stays
!(bind! &replies (new-space))
!(bind! &cancels (new-space))
(= (expect $i)
   (await (choose (transform &replies (take (reply $i)) (add-atom &out (settled $i)))
                  (transform &cancels (take (cancel $i)) (add-atom &out (settled $i))))))
(= (reply-all) (let $i (among 40) (add-atom &replies (reply $i))))
(= (cancel-all) (let $i (among 40) (add-atom &cancels (cancel $i))))
(= (expect-all) (let $i (among 40) (expect $i)))
!(length (collapse (hyperpose ((reply-all) (cancel-all) (expect-all)))))
!(tally settled)
!(println! (unused (length (collapse (superpose ((get-atoms &replies) (get-atoms &cancels)))))
            waiting (length (collapse (get-atoms (waiting &replies))))))

; a rule at a space of a branch's own is still served when the branch is over,
; and one that nothing can serve any more ends with the program
(= (private $b)
   (let* (($s (new-space)) ($r (await (transform $s (take (ask $x)) (add-atom &out (served $b $x)))))
          ($a (add-atom $s (ask $b))) ($left (await (transform $s (take (never $x)) (add-atom &out $x)))))
     done))
!(length (collapse (hyperpose ((private 1) (private 2) (private 3) (private 4) (private 5) (private 6)))))
!(tally kept)
