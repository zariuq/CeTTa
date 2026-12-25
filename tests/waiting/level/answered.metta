; rounds 1500 in petta on 1 4 workers, in he on 1 worker
; An await whose atom is there answers at once.  Its answer is the last one, so what follows
; from it takes its place: a chain of any length is not one within another.
!(import! &self waiting)
!(bind! &letters (new-space))
(= (read-all $n)
   (if (== $n 0) (println! done)
       (let $_ (add-atom &letters (letter $n))
         (await (transform &letters (take (letter $n)) (read-all (- $n 1)))))))
!(read-all ROUNDS)
