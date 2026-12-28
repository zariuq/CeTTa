; One worker executes the branches cooperatively. A first answer of
; the observed operation must stop the effect after that answer.
!(once (hyperpose ((superpose (one (println! extra))))))
; A first answer of a continuation may require another answer of its
; operand, another branch, or every element of a nested collection.
!(once (let $x (hyperpose ((superpose (no yes)))) (if (== $x yes) hit (empty))))
!(once (let yes (hyperpose (no yes)) hit))
!(once (collapse (hyperpose ((superpose (one two))))))
; The child search for a count or a prefix has its own output demand.
!(once (length (collapse (hyperpose ((superpose (one two)))))))
!(once (select 2 (hyperpose ((superpose (one two three))))))
!(select 1 (hyperpose ((superpose (one (println! extra))))))

; Empty branches, filters, duplicate answers and nested consumers.
!(once (hyperpose ((empty) found (println! extra))))
!(once (hyperpose ((superpose ((empty) (empty) one (println! extra))) (println! extra))))
!(once (let b (hyperpose ((superpose (a b)) c)) matched))
!(once (collapse (hyperpose ((empty) a a b))))
!(once (let $item (hyperpose ((superpose (a b c)))) (if (== $item c) $item (empty))))
!(once (hyperpose ((collapse (hyperpose (a b c))) (println! extra))))
!(select 1 (hyperpose ((superpose (a (println! extra))) (println! extra))))
!(select 2 (hyperpose ((superpose (a b c)) d)))
!(once (hyperpose ((let b (superpose (a b)) ok) (println! extra))))
!(once (hyperpose ((hyperpose ((empty) inner (println! extra))) (println! extra))))
!(collapse (hyperpose (a b a c)))
