(= (load_files $x $y) skipped)
!(import! &self (library lib_tabling))

; Two texts have different source identities. Reloading one as an atom
; replaces exactly that fragment. The Prolog term stays a quoted goal.
!(injectPrologCode ":- multifile fruit/1. fruit(apple).")
!(injectPrologCode ":- multifile fruit/1. fruit(pear).")
!(progn (translatePredicate (atom_string $same ":- multifile fruit/1. fruit(apple)."))
        (injectPrologCode $same))
!(msort (collapse (progn (translatePredicate (fruit $x)) $x)))

; A declaration includes the result slot. It can precede the equations,
; and belongs only to its own module and arity.
!(injectPrologCode ":- table fruit_a/2, fruit_b/2.")
!(injectPrologCode ":- table fruit_c/2.")
(= (fruit_a $x) (superpose ($x $x)))
(= (fruit_a $x $y) (superpose ($x $y)))
(= (fruit_b $x) (superpose ($x $x)))
(= (fruit_c $x) (superpose ($x $x)))
!(collapse (fruit_a a))
!(collapse (fruit_a a a))
!(collapse (fruit_b b))
!(collapse (fruit_c c))
