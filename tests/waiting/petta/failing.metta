; An error that a turn leaves uncaught ends the run, as one of a `!` form does.
!(import! &self waiting)
!(bind! &q (new-space))
!(whenever (transform &q (take (n $x)) (let $tenth (/ 10 $x) (println! (tenth $tenth)))))
!(add-atom &q (n 5))
!(add-atom &q (n 0))
!(println! not-reached)
