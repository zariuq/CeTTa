; Leaves a rule that waits.
!(import! &self waiting)
!(whenever (transform &self (take (order $n)) (println! (elsewhere $n))))
