; Parts of atoms, by the module part (lib/part.metta).
!(import! &self seal)
(= (show $s) (collapse (get-atoms $s)))
(= (diamond $n) (if (== $n 0) leaf (let $d (diamond (- $n 1)) (d $d $d))))

; Before the module is imported its names are undefined: part:at stays as
; written, and a read of (part:match seed) reads that very atom.
!(part:at (pair seed seed) (1))
!(bind! &n (new-space))
!(add-atom &n (pair seed seed))
!(add-atom &n (part:match seed))
!(collapse (transform &n (read (part:match seed)) found))

; Imported, (part:match seed) reads the seeds at any depth: twice in
; (pair seed seed), once in (part:match seed).
!(import! &self part)
!(collapse (transform &n (read (part:match seed)) found))

; Positions count as index-atom counts them: the head, at 0, is no part, and
; the empty path is the atom itself.  A replacement leaves the atom it was
; made from as it was.  The operands are data.
!(part:at (pair seed (box red)) (2 1))
!(part:at (pair seed (box red)) ())
!(let $a (pair seed (box red)) (let $b (part:replace $a (2 1) blue) ($a $b)))
!(part:at (+ 1 2) (1))

; A missing path is an error value: past the last element, into a symbol, at
; the head, a path that is no list of positions, and into an atom kept whole
; (one holding a space).
!(collapse (part:at (pair seed seed) (3)))
!(collapse (part:at (pair seed seed) (1 1)))
!(collapse (part:at (pair seed seed) (0)))
!(collapse (part:at (pair seed seed) x))
!(collapse (part:replace (pair seed seed) (3) blue))
!(let $s (new-space) (case (part:at (keeps $s) (1)) (((Error $c $why) (refused $why)) ($p (got $p)))))

; A shared part, and equal but distinct parts.  In (pair seed seed) one seed
; stands at two paths: two paths, two matches.  In (vec 1 1.0) the 1 and the
; 1.0 are two atoms, which HE's equality holds equal: two paths, two matches,
; and (only 1.0) contains 1 too.
!(part:count (pair seed seed) seed)
!(part:count (vec 1 1.0) 1)
!(bind! &h (new-space))
!(add-atom &h (pair seed seed))
!(add-atom &h (vec 1 1.0))
!(add-atom &h (only 1.0))
!(collapse (transform &h (part:match seed $at) $at))
!(collapse (transform &h (part:match 1 $at) $at))
!(part:containing &h 1)

; A deep diamond: each level holds the one below twice, so its leaf is
; reached by 2^40 paths, counted over the 41 shared levels, never walked.
; At 70 levels the paths are more than 64 bits count.
!(let $d (diamond 40) (part:count $d leaf))
!(let $d (diamond 70) (case (part:count $d leaf) (((Error $c $why) (overflow $why)) ($n (count $n)))))

; Containment is exact as the space changes, by adds, removes and edits.  A
; head is no part: (seed) does not contain seed.
!(bind! &g (new-space))
!(add-atom &g (pair seed seed))
!(add-atom &g (box (pair seed red)))
!(add-atom &g (seed))
!(part:containing &g seed)
!(part:containing &g (pair seed red))
!(remove-atom &g (pair seed seed))
!(show &g)
!(part:containing &g seed)
!(collapse (transform &g (take (part:match (pair seed $c))) (pair grown $c)))
!(show &g)
!(part:containing &g seed)
!(part:containing &g grown)
!(add-atom &g (twig seed))
!(part:containing &g seed)

; (pair seed seed) becomes (pair blue red) in one firing: two parts of one
; atom taken, filled in order by the atoms the template makes, and the atom
; edited where it stands.
!(bind! &p (new-space))
!(add-atom &p (first))
!(add-atom &p (pair seed seed))
!(add-atom &p (last))
!(collapse (transform &p (once (, (take (part:match seed)) (take (part:match seed)))) (, blue red)))
!(show &p)
; The address: the stored atom and the path, as the firing found them.
!(collapse (transform &p (take (part:match red $at)) (green $at)))
!(show &p)
; A take of a part removes nothing: every part taken is filled.  A firing
; whose makes do not fill its takes one each, or that names a destination,
; is refused and changes nothing.
!(collapse (transform &p (take (part:match blue)) (, x y)))
!(collapse (transform &p (take (part:match blue)) x &p))
!(show &p)

; Every seed of two equal atoms in one firing: the parts taken from equal
; atoms are parts of as few occurrences as their paths allow.
!(bind! &q (new-space))
!(add-atom &q (pair seed seed))
!(add-atom &q (pair seed seed))
!(collapse (transform &q (all (take (part:match seed))) sprout))
!(show &q)

; A part matched with what it holds.
!(bind! &r (new-space))
!(add-atom &r (cell 5 hole))
!(collapse (transform &r (take (part:match (cell $v hole))) (cell $v $v)))
!(show &r)

; A refused take changes nothing: the part is in an atom whose head is
; sealed, so the firing is refused before it takes its coin, every atom
; stays in its place, and the next once chooses as it would have.
!(bind! &v (new-space))
!(add-atom &v (coin 1))
!(add-atom &v (vault seed))
!(add-atom &v (coin 2))
!(let $w (seal:seal-head &v vault vault-brand) (bind! &w (new-state $w)))
!(collapse (transform &v (once (, (take (coin $n)) (take (part:match seed)))) gold))
!(show &v)
!(collapse (transform &v (once (take (coin $n))) (took $n)))

; The match is one way: a variable of P or of the address binds only to a value,
; and a variable a stored atom holds is never bound, so a part that holds one is
; not met (its own parts that hold none are).  An equation is an atom: its parts
; are met where they are values, never through its variables.
!(bind! &prog (new-space))
!(add-atom &prog (= (f $x) $x))
!(add-atom &prog (= (g) seed))
!(add-atom &prog (box red))
!(add-atom &prog (box $y))
!(add-atom &prog (crate (box $z)))
!(add-atom &prog (pair red $q))
!(collapse (transform &prog (read (part:match seed $at)) $at))
!(collapse (transform &prog (read (part:match (box red) $at)) $at))
!(collapse (transform &prog (read (part:match (box $v))) $v))
; A part that is a value is met in an atom that holds a variable, but not with
; its address, which would bind the atom.
!(collapse (transform &prog (read (part:match red)) found))
!(collapse (transform &prog (read (part:match red $at)) $at))
!(collapse (transform &prog (take (part:match seed)) sprout))
!(collapse (transform &prog (take (part:match (box red))) (box blue)))
!(show &prog)

; A part that is a value is taken in an atom that holds a variable, and the
; variable stays; a pattern that would bind it meets nothing.
!(bind! &u (new-space))
!(add-atom &u (pair red $q))
!(add-atom &u (= (h $y) (box red $y)))
!(collapse (transform &u (take (part:match red)) blue))
!(show &u)
!(collapse (transform &u (take (part:match (box blue $z))) gone))
!(show &u)

; On &self as well: no part of the program's equations holds seed, so a read
; and a take of (part:match seed) meet nothing, and (ident 5) is still 5.
(= (ident $x) $x)
!(collapse (transform &self (read (part:match seed)) found))
!(collapse (transform &self (take (part:match seed)) sprout))
!(ident 5)
