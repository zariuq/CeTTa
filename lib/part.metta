; Parts of atoms.  A part of an atom is reached by a path: a list of
; positions, each counted as index-atom counts an expression's elements, so
; that 1 is the first element after the head.  The empty path () reaches the
; atom itself, and a head is no part.  An atom is a value: reading a part
; copies nothing, and replacing one gives a new atom that shares everything
; else with the old one, which stays as it was.  A path that does not exist,
; or that steps into a part kept whole (an atom holding a space, a state or
; another such value, or a carrier such as a list), answers an error value.
;
; Inside transform, a read or a take of (part:match P) matches P at any part
; of a stored atom, the atom itself included, at any depth:
;   (read (part:match P))   reads the atom whose part matched;
;   (take (part:match P))   replaces that part where it stands by an atom the
;                           firing makes, and removes nothing.
; (part:match P $at) binds $at to the address too: (ATOM PATH), the stored
; atom and the path to the part.  A firing's takes of parts are filled, in
; order, by the atoms its template makes, one each, and commit with its other
; writes or not at all.  Each dialect's equality decides what matches.
; The match is one way: its variables bind only to values, and a stored
; variable is never bound, so a part that holds a variable is not met (its
; own parts that hold none are), and with $at given neither is any part of
; an atom that holds one.  The parts of an equation are met where they are
; values, never through its variables.
;
; Import the module to use these names: !(import! &self part).

; The module's native: its operands are data, never evaluated, and its
; answer is a value.
(: __cetta_lib_part (-> Atom Atom))
(: __cetta_lib_part (-> Atom Atom Atom))
(: __cetta_lib_part (-> Atom Atom Atom Atom))
(: __cetta_lib_part (-> Atom Atom Atom Atom Atom))

; The part of an atom at a path.
(: part:at (-> Atom Atom Atom))
(= (part:at $atom $path)
   (function (chain (eval (__cetta_lib_part at $atom $path)) $r (return $r))))

; The atom with a replacement at a path, everything else shared.
(: part:replace (-> Atom Atom Atom Atom))
(= (part:replace $atom $path $replacement)
   (function (chain (eval (__cetta_lib_part replace $atom $path $replacement)) $r
               (return $r))))

; The atoms of a space's occurrences that hold a part equal to the given one,
; or are equal to it, one for each occurrence, in the space's order.
(: part:containing (-> Atom Atom Atom))
(= (part:containing $space $part)
   (function (chain (eval (__cetta_lib_part containing $space $part)) $r (return $r))))

; How many paths lead from an atom to parts equal to the given one: counted
; over shared parts, never enumerated; more than 64 bits count is an error.
(: part:count (-> Atom Atom Atom))
(= (part:count $atom $part)
   (function (chain (eval (__cetta_lib_part count $atom $part)) $r (return $r))))
