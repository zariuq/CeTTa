; Takes away the rules that have been there, leaves one, has an answer sent, and fails.
!(import! &self io)
!(transform (waiting &self) (take (whenever $firing)) ())
!(whenever (transform &self (take (order $n)) (println! (served $n and gone))))
!(io:submit (timer:after 0) &self)
(row 1)
!(/ 1 0)
