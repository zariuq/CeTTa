; The direct and demand compilers can be loaded in either order. Both
; share this import so HE registers one set of Transform operations.
; Two registrations would give two results even for a single program.
!(import! &self tcalc)
