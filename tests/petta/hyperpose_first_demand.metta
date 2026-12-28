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
