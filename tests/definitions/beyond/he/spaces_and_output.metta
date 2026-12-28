; What is added is found, and printed is what a text says.
!(add-atom &self (a 1))
!(add-atom &self (a $x))
!(match &self (a 2) found)
!(match &self (, (a 1) (a $y)) $y)
!(println! "text")
!(println! (a "text" (+ 1 2)))
!(let () (println! first) second)
