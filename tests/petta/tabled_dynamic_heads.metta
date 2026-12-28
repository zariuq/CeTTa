;; Explicit tables give the same answer semantics for a named, computed,
;; partially applied or effectful head in both profiles.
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

;; Both calls share the result, including across recursive calls.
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

;; Two proofs with the same answer, one with an effect.
!(tabled (mixed $x))
(= (mixed $x) (let $f (superpose (quiet shout)) ($f $x)))
!(collapse (mixed 7))

;; Distinct calls can select distinct functions.
(= (fn a) quiet)
(= (fn b) shout)
!(tabled (per $x))
(= (per $x) (let $f (fn $x) ($f $x)))
!(collapse (per a))
!(collapse (per b))
!(collapse (per b))

;; Counting consumes the same answers as reading the table directly.
!(tabled (items $x))
(= (items $x) (let $f quiet ($f (1 2 3))))
!(tabled (loud-items $x))
(= (loud-items $x) (let $f shout ($f (1 2))))
!(tabled (unsafe-items $x))
(= (unsafe-items $x) (let $u (println! (unsafe $x)) (1 2 3 4)))
!(let $l (items 1) (size-atom $l))
!(let $a (loud-items 1) (let $l (loud-items 1) (size-atom $l)))
!(let $l (unsafe-items 1) (size-atom $l))

;; Lambdas and their partial applications preserve tabling on a cycle.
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

;; Printing occurs when each instance is first computed.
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

;; Computing the head preserves the lattice join.
(= (mk-cost) (|-> ($y) (costfn $y)))
!(tabled-lattice (ccost $x) min)
(= (ccost $x) ((mk-cost) $x))
!(collapse (ccost a))

;; An effectful join still selects one result, shared by both callers.
(= (loud-min $a $b) (let $j (min $a $b) (let $u (println! (joined $j)) $j)))
!(tabled-lattice (loud-best $x) loud-min)
(= (loud-best $x) (costfn $x))
!(tabled (outer-best $x))
(= (outer-best $x) (let $f loud-best ($f $x)))
!(collapse (outer-best a))
!(collapse (outer-best a))
!(collapse (loud-best a))

;; A call that has read a space before reaching an effect.
!(bind! &read (new-space))
!(add-atom &read (old))
!(tabled (read-first $x))
(= (read-first $x) (let $a (collapse (match &read (old) yes)) (let $f shout ($f (got $x $a)))))
!(collapse (read-first 1))
!(collapse (read-first 1))

;; A cycle with an effect still reaches a fixed point. Replaying a
;; completed answer performs none of the writes of the generator rounds.
(edge a b)
(edge b c)
(edge c a)
!(tabled (walk $x))
(= (walk $x)
   (let $_ (add-atom &self (visit $x)) (match &self (edge $x $y) $y)))
(= (walk $x) (let $y (match &self (edge $x $z) $z) (walk $y)))
!(msort (collapse (walk a)))
!(let $before (collapse (match &self (visit $x) $x))
   (let $answers (msort (collapse (walk a)))
      ($answers (== $before (collapse (match &self (visit $x) $x))))))

;; Data added after publication is visible on the next extended call.
;; A write within the producer does not evict its own completed table.
(item tea)
!(tabled (what $x))
(= (what $x)
   (let $_ (add-atom &self (asked $x)) (match &self (item $y) $y)))
!(collapse (what a))
!(collapse (what a))
!(add-atom &self (item jazz))
!(collapse (what a))
!(collapse (what a))
!(collapse (match &self (asked $x) $x))
