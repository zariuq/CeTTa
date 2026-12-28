; An input whose type is Atom is taken as it is written, and one of another type is evaluated.
(: f (-> Atom Number Atom))
(= (f $x $y) (pair $x $y))
!(f (+ 1 2) (+ 1 2))
; Without a type, a call is a list whose atoms are evaluated, and so is a call that no rewrite meets.
(= (g 1) one)
!(g (- 2 1))
!(g (+ 1 2))
; An atom that is declared to give an Atom gives it as it stands.
(: written (-> Number Atom))
(= (written $x) (+ $x 1))
!(written 1)
