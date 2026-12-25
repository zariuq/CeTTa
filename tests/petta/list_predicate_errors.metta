; maplist and foldl are Prolog's list predicates: they call the callable
; themselves, so an error it raises is raised by them.  map-atom, foldl-atom,
; filter-atom and forall dispatch a callable at run time: an application that
; raises has no answer.  A body written with its variables raises its errors,
; and so does an argument.
(= (bad $x) (+ $x a))
(= (bad $x $acc) (+ $x (+ a $acc)))
(= (all-but-two $x) (if (== $x 2) (+ $x a) $x))
(= (sum-but-two $acc $x) (if (== $x 2) (+ $x a) (+ $acc $x)))
(= (below-three $x) (if (== $x 2) (< $x a) (< $x 3)))
(= (positive $x) (> $x 0))
(= (from $n) $n)
(= (from $n) (from (+ $n 1)))
(= (applied $f $l) (maplist $f $l))
(= (folded $l) (foldl bad $l 0))
(= (kept $l) (filter-atom $l below-three))
(= (all-below $l) (forall (superpose $l) below-three))
(= (none-raised) (forall (bad 1) below-three))
; maplist and foldl raise.
!(catch (maplist bad (1 2)))
!(catch (maplist (|-> ($x) (+ $x a)) (1 2)))
!(catch (maplist + (1 2) (3 a)))
!(catch (maplist bad (1 2) (3 4)))
!(catch (applied bad (1 2)))
!(catch (applied all-but-two (1 3)))
!(catch (applied all-but-two (1 2 3)))
!(catch (foldl bad (1 2) 0))
!(catch (foldl (|-> ($x $acc) (+ $x (+ a $acc))) (1 2) 0))
!(catch (folded (1 2)))
!(catch (folded ()))
; map-atom, foldl-atom and filter-atom of a callable have no answer there.
!(collapse (map-atom (1 3) all-but-two))
!(collapse (map-atom (1 2 3) all-but-two))
!(collapse (foldl-atom (1 3) 0 sum-but-two))
!(collapse (foldl-atom (1 2 3) 0 sum-but-two))
!(filter-atom (1 2 3 0) below-three)
!(kept (0 1 2 3))
; Their bodies raise.
!(catch (map-atom (1 2) $x (+ $x a)))
!(catch (foldl-atom (1 2) 0 $acc $x (+ $x (+ a $acc))))
!(catch (filter-atom (1 2) $x (< $x a)))
; An item whose test raises fails it, and a generator that raises has no
; more answers.
!(forall (superpose (1 0)) below-three)
!(forall (superpose (1 2)) below-three)
!(all-below (1 0))
!(all-below (1 2))
!(forall (bad 1) below-three)
!(none-raised)
!(let $f bad (forall ($f 1) below-three))
!(forall (maplist bad (1 2)) below-three)
; An argument of the generator raises.
!(catch (forall (bad (bad 1)) below-three))
; The search ends at the first answer that fails.
!(forall (from 0) positive)
