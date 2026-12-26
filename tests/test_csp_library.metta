; Ask the same question about all seats, one seat, and a shortage.
!(import! &self (library csp))
!(csp:distinct ((ann 1 2) (bob 1 2) (cid 1 2 3)))
!(csp:why ((ann 1 2) (bob 1 2) (cid 1 2 3)) (cid 1))
!(csp:why ((ann 1 2) (bob 1 2) (cid 1 2 3)) (ann 2))
!(csp:why ((ann 1 2) (bob 1 2) (cid 1 2 3)) (ann 1))
!(csp:why ((ann 1 2) (bob 1 2) (cid 1 2 3)) (cid 4))
!(csp:distinct ((ann 1 2) (bob 1 2) (cid 1 2) (dee 4)))
!(csp:why ((ann 1 2) (bob 1 2) (cid 1 2) (dee 4)) (dee 4))
; Duplicate offers survive in their original positions.
!(csp:distinct ((x 1 2) (y 1 2) (z 1 2 4 3 4)))
!(csp:distinct ((x (on a) (on b)) (y (on a))))
!(csp:why ((x (on a) (on b)) (y (on a))) (x (on a)))
!(csp:distinct ())
!(csp:distinct ((a) (b 2)))
; Narrowed rows can be passed back unchanged.
!(let $rows (csp:distinct ((x 1 2) (y 2) (z 2 3))) (csp:distinct $rows))
; Editing a blocking row can release a value for an unchanged subject.
!(csp:why ((ann 1 2 3) (bob 1 2) (cid 1 2 3)) (cid 1))
!(csp:why ((x) (y 42)) (y 42))
!(csp:why ((x a) (y b)) (z 1))
; An offer uses the caller's equality, also inside an expression.
!(csp:distinct ((x 1) (y 1.0)))
!(csp:why ((w 1 2) (z 1.0)) (z 1))
!(csp:distinct ((x (seat 1)) (y (seat 1.0) (seat 2))))
!(csp:distinct ((x -0.0) (y 0.0 1)))
