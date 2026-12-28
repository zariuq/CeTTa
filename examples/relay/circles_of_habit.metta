; Two people, each with a habit: what to do next, given what both did.
; Who can end a circle of distrust while the other keeps the habit?
!(import! &self reach)

; A state is a pair of acts, True for trust. Who forgives does what the
; other did. Who bears a grudge trusts only as long as both have trusted.
(= (forgive $mine $other) $other)
(= (grudge $mine $other) (if $mine $other False))
(= (states) ((False False) (False True) (True False) (True True)))

; What the leaders can make of a state: they act as they like, the
; others by habit. These steps are roads. So a way out is a walk, and a
; trap is a region that every step keeps. A habit that does not say what
; to do makes no road: then this is no map, and the search says so.
(= (acts $leads $habit $mine $other)
   (if $leads (False True) (let $act ($habit $mine $other) ($act))))
(= (roads (Pair $one $two) (Leads $first $second))
   (foldl-atom (states) () $all $state
     (let* ((($x $y) $state)
            ($as (acts $first $one $x $y)) ($bs (acts $second $two $y $x)))
       (foldl-atom $as $all $more $a
         (union-atom $more (map-atom $bs $b
           (if (reach:member ($a $b) (states)) (Road $state ($a $b)) (NoRule $state ($a $b)))))))))
(= (way-out $pair $leads)
   (reach:explore (roads $pair $leads) (False False) (True True) 9))

; Both forgive: each can end the distrust alone, in two rounds.
!(way-out (Pair forgive forgive) (Leads True False))
; Neither forgives: whatever one of them does, and however long, both
; never come to trust. The report lists everything that can happen.
!(way-out (Pair grudge grudge) (Leads True False))
; Together it takes one step.
!(way-out (Pair grudge grudge) (Leads True True))
; One forgives and the other does not: only the other holds the key.
!(way-out (Pair forgive grudge) (Leads True False))
!(way-out (Pair forgive grudge) (Leads False True))
; The trap as a certificate: distrust, or the first trusts in vain.
!(reach:check (roads (Pair grudge grudge) (Leads True False))
   (False False) (True True) (Fence (False False) (True False)))

; Two people meet in a corridor. Who stands on the side of the other
; steps aside. If both do it at once they are in each other's way again
; and again; in turns the first step settles it.
(= (aside $mine $other) (if (== $mine $other) (not $mine) $mine))
!(foldl-atom (range-atom 0 4) ((True True)) $seen $n
   (let ($x $y) (index-atom $seen $n)
     (let* (($a (aside $x $y)) ($b (aside $y $x))) (union-atom $seen (($a $b))))))
!(foldl-atom (range-atom 0 4) ((True True)) $seen $n
   (let ($x $y) (index-atom $seen $n)
     (let $next (if (== (% $n 2) 0) (let $a (aside $x $y) ($a $y)) (let $b (aside $y $x) ($x $b)))
       (union-atom $seen ($next)))))

; One seeks closeness and does what the other did, the other seeks
; distance and does the opposite. No state is at rest, so no timing helps.
(= (at-rest $one $two)
   (filter-atom (states) $state
     (let ($x $y) $state
       (let* (($a ($one $x $y)) ($b ($two $y $x))) (== ($a $b) $state)))))
(= (flee $mine $other) (not $other))
!(Rests (Trust (at-rest forgive forgive)) (Corridor (at-rest aside aside))
        (Chase (at-rest forgive flee)))

; Among N people let everybody trust as soon as K of the others do. The
; least numbers of people who can repair and who can destroy trust add
; up to N: what is easy to repair is hard to destroy.
(= (count-true $xs) (foldl-atom $xs 0 $n $x (if $x (+ $n 1) $n)))
(= (round $k $m $state)
   (map-atom (range-atom 0 (size-atom $state)) $i
     (if (< $i $m) (index-atom $state $i)
       (>= (- (count-true $state) (if (index-atom $state $i) 1 0)) $k))))
; The first M people keep to one act for N rounds, against all others.
(= (led $n $k $m $act)
   (foldl-atom (range-atom 0 $n)
     (map-atom (range-atom 0 $n) $i (if (< $i $m) $act (not $act)))
     $state $r (round $k $m $state)))
(= (least $n $k $act)
   (foldl-atom (range-atom 0 (+ $n 1)) None $found $m
     (if (== $found None)
       (if (== (count-true (led $n $k $m $act)) (if $act $n 0)) $m None) $found)))
!(map-atom (1 2 3 4) $k
   (let* (($repair (least 5 $k True)) ($harm (least 5 $k False)))
     (Threshold $k (Repair $repair) (Harm $harm) (Sum (+ $repair $harm)))))
