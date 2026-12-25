;; Declared tables of relations that apply a head decided at run time.  The
;; default profile tables them as SWI-PeTTa does.  The extended profile keeps
;; such a table while every call its evaluation resolves is effect-free; at
;; the first resolved call that can reach an effect the open table is
;; abandoned, and the calls whose tables were open run untabled, each effect
;; as often as it is written to happen.
!(import! &self (library lib_tabling))

;; A lattice over a head decided at run time: its least value.
(= (costfn a) 3)
(= (costfn a) 5)
!(tabled-lattice (cost $x) min)
(= (cost $x) (let $f costfn ($f $x)))
!(collapse (cost a))

;; A fixpoint on a cycle through such a head ends.
(= (arc a) b)
(= (arc b) a)
!(tabled (reach $x))
(= (reach $x) (let $y (arc $x) ($y)))
(= (reach $x) (let $y (arc $x) (reach $y)))
!(collapse (reach a))

;; A table's answers are a set.
(= (quiet $x) $x)
!(tabled (twice $x))
(= (twice $x) (let $f quiet ($f $x)))
(= (twice $x) (let $f quiet ($f $x)))
!(collapse (twice 1))

;; A resolved call that can reach an effect: in the extended profile (fan 2)
;; runs untabled, four calls of (fan 0), each printing, at each of the two
;; calls; the default profile prints once.
(= (shout $x) (let $u (println! (ran $x)) $x))
!(tabled (fan $n))
(= (fan 0) (let $f shout ($f 0)))
(= (fan $n) (if (> $n 0) (let $a (fan (- $n 1)) (let $b (fan (- $n 1)) $a)) (empty)))
!(collapse (fan 2))
!(collapse (fan 2))

;; A written operation as the head, and a write through one.
!(tabled (say $x))
(= (say $x) (let $f println! (let $u ($f (said $x)) $x)))
!(collapse (say 1))
!(collapse (say 1))
!(tabled (note $x))
(= (note $x) (let $f add-atom (let $u ($f &self (seen $x)) $x)))
!(collapse (note 1))
!(collapse (note 1))
!(collapse (match &self (seen $y) $y))

;; An effect-free alternative before one that is not: the answer the open
;; table held goes with it, and the call answers untabled.
!(tabled (mixed $x))
(= (mixed $x) (let $f (superpose (quiet shout)) ($f $x)))
!(collapse (mixed 7))

;; Each call on its own evidence: (per a) keeps its table, (per b) does not.
(= (fn a) quiet)
(= (fn b) shout)
!(tabled (per $x))
(= (per $x) (let $f (fn $x) ($f $x)))
!(collapse (per a))
!(collapse (per b))
!(collapse (per b))

;; The size of a tabled call's list: kept, abandoned, and for a relation
;; with an effect of its own, which the extended profile does not table.
!(tabled (items $x))
(= (items $x) (let $f quiet ($f (1 2 3))))
!(tabled (loud-items $x))
(= (loud-items $x) (let $f shout ($f (1 2))))
!(tabled (unsafe-items $x))
(= (unsafe-items $x) (let $u (println! (unsafe $x)) (1 2 3 4)))
!(let $l (items 1) (size-atom $l))
!(let $a (loud-items 1) (let $l (loud-items 1) (size-atom $l)))
!(let $l (unsafe-items 1) (size-atom $l))

;; A lambda's body runs where no resolved call of it is checked, so a call
;; of a lambda is kept when the scan proves the body free of effects, as a
;; named function's call is, and abandoned otherwise.  The partial value a
;; lambda of two parameters makes when given one is applied the same way.
!(tabled (lreach $x))
(= (lreach $x) (let $f (|-> ($y) (arc $y)) (let $z ($f $x) ($z))))
(= (lreach $x) (let $f (|-> ($y) (arc $y)) (let $z ($f $x) (lreach $z))))
!(collapse (lreach a))
!(tabled-lattice (lcost $x) min)
(= (lcost $x) (let $f (|-> ($y) (costfn $y)) ($f $x)))
!(collapse (lcost a))
!(tabled (creach $x))
(= (creach $x) (let $f (|-> ($t $y) (arc $y)) (let $g ($f t) (let $z ($g $x) ($z)))))
(= (creach $x) (let $f (|-> ($t $y) (arc $y)) (let $g ($f t) (let $z ($g $x) (creach $z)))))
!(collapse (creach a))

;; A body that prints, one that calls a function that prints, one that
;; applies a head decided at run time, and the partial value of one that
;; prints: in the extended profile each prints at every call.
!(tabled (lsay $x))
(= (lsay $x) (let $f (|-> ($y) (let $u (println! (lsaid $y)) $y)) ($f $x)))
!(collapse (lsay 1))
!(collapse (lsay 1))
!(tabled (lshout $x))
(= (lshout $x) (let $f (|-> ($y) (shout $y)) ($f $x)))
!(collapse (lshout l))
!(collapse (lshout l))
!(tabled (ldyn $x))
(= (ldyn $x) (let $g shout (let $f (|-> ($y) ($g $y)) ($f $x))))
!(collapse (ldyn d))
!(tabled (csay $x))
(= (csay $x) (let $f (|-> ($t $y) (let $u (println! (csaid $y)) $y)) (let $g ($f t) ($g $x))))
!(collapse (csay 2))
!(collapse (csay 2))

;; A head a call computes: no scan reads the callable before it runs, so the
;; extended profile does not keep the table, and the lattice answers each
;; value.
(= (mk-cost) (|-> ($y) (costfn $y)))
!(tabled-lattice (ccost $x) min)
(= (ccost $x) ((mk-cost) $x))
!(collapse (ccost a))

;; A lattice's user join run inside a generation kept behind the check: a
;; call the join makes that can reach an effect abandons the generation, as
;; any other such call does, and the calls run untabled, the lattice's with
;; every value.  A call outside such a generation tables the lattice and
;; runs its join.
(= (loud-min $a $b) (let $j (min $a $b) (let $u (println! (joined $j)) $j)))
!(tabled-lattice (loud-best $x) loud-min)
(= (loud-best $x) (costfn $x))
!(tabled (outer-best $x))
(= (outer-best $x) (let $f loud-best ($f $x)))
!(collapse (outer-best a))
!(collapse (outer-best a))
!(collapse (loud-best a))

;; A call that has read a space when it reaches the effect: the abandoned
;; table has noted the read.
!(bind! &read (new-space))
!(add-atom &read (old))
!(tabled (read-first $x))
(= (read-first $x) (let $a (collapse (match &read (old) yes)) (let $f shout ($f (got $x $a)))))
!(collapse (read-first 1))
!(collapse (read-first 1))
