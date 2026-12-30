; The number of solutions of a conjunction, where facts hold variables and
; where an atom selects. A fact with variables meets the other patterns with
; what it gives their variables, and each combination of facts counts once.
(1 != 2) (1 != 3) (1 != 4) (2 != 1) (2 != 3) (2 != 4)
(3 != 1) (3 != 2) (3 != 4) (4 != 1) (4 != 2) (4 != 3)
(insert $a $b $c 1 (new $a $b $c))
(insert $a $b $c 2 ($a new $b $c))
(insert $a $b $c 3 ($a $b new $c))
(insert $a $b $c 4 ($a $b $c new))
!(length (collapse (match &self (, ($x != $y) ($y != $z) ($z != $x) (insert $x $y $z $n $row)) $row)))
; One of them says something about the other patterns.
(insert $a $a $c 5 (twice $a $c))
(insert 1 $b $c 6 (one $b $c))
(insert 9 $b $c 7 (nine $b $c))
!(length (collapse (match &self (, ($x != $y) ($y != $z) ($z != $x) (insert $x $y $z $n $row)) $row)))
; A fact for every partner: anything but itself, and nothing else has its name.
(zero != $any)
!(length (collapse (match &self (, ($x != $y) ($y != $z) ($z != $x)) found)))
!(length (collapse (match &self (, ($x != $y) ($y != $x)) found)))
; A term cannot be inside itself.
!(bind! &t (new-space))
!(add-atom &t (next $n (s $n)))
!(add-atom &t (next a b))
!(add-atom &t (next b (s b)))
!(length (collapse (match &t (, (next $x $y) (next $y $x)) found)))
!(length (collapse (match &t (next $x $x) found)))
!(length (collapse (match &t (, (next $x $y) (next $y $z)) found)))
; An atom selects, also one that a caller gives.
!(bind! &k (new-space))
(= (fill $i $n) (if (< $i $n) (let* (($_ (add-atom &k (name $i (n $i)))) ($_ (add-atom &k (rule $i (if $p $q $i))))) (fill (+ $i 1) $n)) done))
!(fill 0 60)
!(add-atom &k (name $anything unnamed))
(= (known $i) (length (collapse (match &k (, (rule $i $r) (name $i $n)) found))))
!(known 7)
!(known 77)
!(length (collapse (match &k (, (rule $i $r) (name $i (n 7))) found)))
!(length (collapse (match &k (, (rule $i $r) (name $i $n)) found)))
!(length (collapse (match &k (, (rule 7 $r) (name $i $n) (rule $i $s)) found)))
