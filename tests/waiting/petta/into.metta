; A program loaded into a space of its own leaves its rules there.
!(import! &self waiting)
!(import! &m ../parts/server)
!(import! &m ../parts/facts)
!(bind! &out (new-space))
!(whenever (transform &m (read (fact $x)) (add-atom &out (heard $x))))
!(println! (msort (collapse (transform &out (take $x) $x))))
!(import! &m ../parts/facts)
!(println! (msort (collapse (transform &out (take $x) $x))))
