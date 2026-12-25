; Leaves a rule at the space it is loaded into, and has an answer sent there.
!(import! &self io)
!(whenever (transform &self (take (order $n)) (println! (served $n))))
!(io:submit (timer:after 0) &self)
(row 1)
