; The program's own equations under reads and takes of parts on &self.  An
; equation is an atom: its parts are met where they are values, never through
; its variables, so (= (ident $x) $x) and the module's own equations are
; neither met nor edited by (part:match seed), and (= (sown) seed) is, and its
; edit is the program from then on.
!(import! &self (library lib_transform))
!(import! &self part)
(= (ident $x) $x)
(= (sown) seed)
!(collapse (transform &self (read (part:match seed $at)) $at))
!(collapse (transform &self (take (part:match seed)) sprout))
!(ident 5)
!(sown)
!(part:at (pair seed (box red)) (2 1))
