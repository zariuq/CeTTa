; A rule that waits for nothing but another space under a name it reads.
!(import! &self waiting)
!(bind! &q (new-space))
!(add-atom &a (block))
!(add-atom &q (go))
!(await (transform &q (, (take (go)) (absent &a (block))) (println! gone)))
!(println! blocked)
!(bind! &a (new-space))
!(println! done)
