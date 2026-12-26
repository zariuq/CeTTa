; A lookup finds an atom however many atoms are added after the first lookup.

(= (edges $from $to $kind)
   (if (> $from $to) done
       (let $u (add-atom &grown (edge (node $kind $from) $kind)) (edges (+ $from 1) $to $kind))))
(= (targets $n $kind) (collapse (match &grown (edge (node $kind $n) $k) $k)))

!(bind! &grown (new-space))
!(add-atom &grown (edge (node a 0) a))
!(targets 0 a)
!(edges 1 40 b)

; one atom, by a pattern with a nested part and by the whole atom
!(targets 0 a)
!(targets 7 b)
!(targets 41 b)
!(collapse (match &grown (edge (node a 0) a) found))

; a variable inside the nested part, alone and in a join
!(collapse (match &grown (edge (node a $n) $k) ($n $k)))
!(length (collapse (match &grown (edge (node b $n) $k) $n)))
!(collapse (match &grown (, (edge (node a $n) $k) (edge (node b $n) $l)) ($n $k $l)))
!(add-atom &grown (edge (node b 0) c))
!(collapse (match &grown (, (edge (node a $n) $k) (edge (node b $n) $l)) ($n $k $l)))

; two copies are two answers, and a removal takes them away
!(add-atom &grown (edge (node a 0) a))
!(targets 0 a)
!(remove-atom &grown (edge (node b 7) b))
!(targets 7 b)
!(targets 8 b)
!(edges 41 60 b)
!(targets 60 b)
!(length (collapse (match &grown (edge (node b $n) b) $n)))
!(length (collapse (get-atoms &grown)))
