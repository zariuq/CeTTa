; A term keeps a part that several places share once.  The terms below have
; 200 levels, and each level shares the one before: a few hundred parts, on
; 2^200 paths.  Whatever compares, matches, stores, finds or returns such a
; term has to go by its parts.

(= (tower $n $leaf)
   (if (== $n 0) $leaf
       (let $part (tower (- $n 1) $leaf) (pair $part $part))))
(= (braid $n $a $b $c)
   (if (== $n 0) (three $a $b $c)
       (braid (- $n 1) (pair $a $b) (pair $b $c) (pair $c $a))))
(= (same $x $x) yes)
(= (whole $x) $x)
(= (upper (pair $x $y)) $x)
(= (seen $x) yes)

; Two builds of a term are equal, and one other leaf makes them differ.
!(let $a (tower 200 leaf) (let $b (tower 200 leaf) (== $a $b)))
!(let $a (tower 200 $x) (let $b (tower 200 $x) (== $a $b)))
!(let $a (braid 200 k k k) (let $b (braid 200 k k k) (== $a $b)))
!(let $a (braid 200 k k k) (let $b (braid 200 k k other) (== $a $b)))

; A pattern meets a value, and either may hold variables.
!(let $a (tower 200 leaf) (let $b (tower 200 $x) (let $b $a (leaf-is $x))))
!(let $a (tower 200 leaf) (let $b (tower 200 $x) (let $a $b (leaf-is $x))))
!(let $a (braid 200 k l m) (let $b (braid 200 $x $y $z) (let $b $a ($x $y $z))))

; An equation is called with such arguments and gives them back.
!(let $a (tower 200 leaf) (let $b (tower 200 leaf) (same $a $b)))
!(let $a (tower 200 $x) (let $b (tower 200 $y) (same $a $b)))
!(let $a (tower 200 $x) (seen (whole $a)))
!(let $a (tower 200 $x) (seen (upper $a)))

; A stored term is found by another build of it, by an open one, and not by one
; with another leaf.
!(let $a (tower 200 leaf) (add-atom &self (closed $a)))
!(let $a (tower 200 leaf) (collapse (match &self (closed $a) found)))
!(let $a (tower 200 $x) (collapse (match &self (closed $a) (leaf-is $x))))
!(let $a (tower 200 other) (collapse (match &self (closed $a) found)))
!(collapse (match &self (closed $a) (seen $a)))
!(let $a (tower 200 $x) (add-atom &self (open $a)))
!(let $a (tower 200 leaf) (collapse (match &self (open $a) found)))
!(let $a (tower 200 $x) (collapse (match &self (open $a) found)))
!(collapse (match &self (open $a) (seen $a)))
!(let (three $a $b $c) (braid 200 k l k) (add-atom &self (closed $a $b $c)))
!(let (three $a $b $c) (braid 200 k l $x) (collapse (match &self (closed $a $b $c) (leaf-is $x))))
!(let (three $a $b $c) (braid 200 k l l) (collapse (match &self (closed $a $b $c) found)))
!(let (three $a $b $c) (braid 200 $x k $x) (add-atom &self (open $a $b $c)))
!(let (three $a $b $c) (braid 200 l k l) (collapse (match &self (open $a $b $c) found)))
!(let (three $a $b $c) (braid 200 l k m) (collapse (match &self (open $a $b $c) found)))

; A variable met twice compares the two terms it stands for, in one stored
; term and across two.
!(add-atom &self (twice $z $z))
!(let $a (tower 200 leaf) (let $b (tower 200 leaf) (collapse (match &self (twice $a $b) found))))
!(let $a (tower 200 leaf) (let $b (tower 200 other) (collapse (match &self (twice $a $b) found))))
!(let $a (tower 200 (leaf $x $y)) (collapse (match &self (twice $a $z) (seen $z))))
!(let $a (tower 200 leaf) (add-atom &self (left $a 1)))
!(let $a (tower 200 leaf) (add-atom &self (right $a 2)))
!(collapse (match &self (, (left $x $i) (right $x $j)) ($i $j)))

; 60 levels are far too many to walk path by path too, but their paths still
; fit in a machine word, so a count of them does not give up.
!(let $a (tower 60 leaf) (add-atom &self (short $a)))
!(let $a (tower 60 $x) (collapse (match &self (short $a) (leaf-is $x))))
!(let $a (tower 60 $x) (add-atom &self (short-open $a)))
!(let $a (tower 60 leaf) (collapse (match &self (short-open $a) found)))
!(let $a (tower 60 (leaf $x $y)) (collapse (match &self (twice $a $z) (seen $z))))

; A stored term is removed by another build of it.
!(let $a (tower 200 leaf) (remove-atom &self (closed $a)))
!(let $a (tower 200 leaf) (collapse (match &self (closed $a) found)))
