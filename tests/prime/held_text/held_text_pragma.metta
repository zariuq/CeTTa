; The held-text switch as a pragma: it applies to what is evaluated after it.

(= (f a) 5)
(: held-undefined (-> Atom %Undefined%))
(= (held-undefined $x) $x)

; The default: held text returned bare where the result runs, runs.
!(held-undefined (f a))

!(pragma! prime-held-text stays)

; Stays: it is returned held.
!(held-undefined (f a))

!(pragma! prime-held-text runs)

; Runs again.
!(held-undefined (f a))
