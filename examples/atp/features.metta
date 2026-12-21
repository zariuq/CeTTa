; Frozen, problem-relative clause observations for proof guidance.
; IDs index the agenda. A model sees neither their values nor proof labels.

; A negated conjecture may span several clauses or contain positive atoms.
; In role-free clause sets every all-negative input acts as a goal.
(= (feat:roles $kb (fo-resolution:clauses-nil) $i) ())
(= (feat:roles $kb (fo-resolution:clauses-cons
                    (fo-resolution:clause $occ $name (fo-resolution:role $role) $ls) $tail) $i)
   (let $more (feat:roles $kb $tail (+ $i 1))
     (if (or (== $role "negated_conjecture") (== $role "conjecture"))
         (let $n (match $kb (origin $id $i) $id) (cons-atom $n $more))
         $more)))
(= (feat:negative $clause)
   (foldl-atom $clause True $ok $lit (and $ok (== (car-atom $lit) gc:neg))))
(= (feat:goals $kb $source)
   (let $roles (feat:roles $kb $source 0)
     (if (== $roles ())
         (collapse (match $kb (clause $n $c)
                      (if (feat:negative $c) $n (empty))))
         (collapse (unique (superpose $roles))))))

; Enumerate vertical triples. A root gets a start marker and the sign.
; A variable is detected before decomposing a term, so this traversal
; cannot instantiate the clause it observes.
(= (feat:symbol $f)
   (if (== (get-metatype $f) Symbol)
       (if (str:starts-with $f "tptp-skolem:") Skolem
           (if (str:starts-with $f "tptp-definition:") Definition $f))
       $f))
(= (feat:node (gc:c $c)) (Node (feat:symbol $c) ()))
(= (feat:node (gc:t $f $args)) (Node (feat:symbol $f) $args))
(= (feat:node (gc:eq $l $r)) (Node Equality ($l $r)))
(= (feat:walk $a $b $t $d)
   (if (gc:var? $t) (Walk $a $b Variable $d)
       (let (Node $f $args) (feat:node $t)
         (superpose ((Walk $a $b $f $d)
                     (let $child (superpose $args)
                       (feat:walk $b $f $child (+ $d 1))))))))
(= (feat:walks $c)
   (collapse (let ($sign $atom) (superpose $c) (feat:walk Root $sign $atom 1))))
(= (feat:hash $a $b $f)
   (% (str:siphash13 0 0 (repr (Path $a $b $f))) 2147483647))
(= (feat:bag $walks)
   (collapse (let (Walk $a $b $f $_depth) (superpose $walks) (feat:hash $a $b $f))))

(= (feat:context $kb $source)
   (let* (($goals (feat:goals $kb $source))
          ($index (new-space))
          ($walks (collapse (let $n (superpose $goals)
                  (match $kb (clause $n $c) (let $all (feat:walks $c) (superpose $all))))))
          ($_keys (collapse
            (let $name (unique (let (Walk $_a $_b $f $_d) (superpose $walks) $f))
               (add-atom $index (used $name)))))
          ($first (match $kb (next $n) $n)))
      (Context $goals $index $first (feat:bag $walks))))

(= (feat:add $index (Counts $pos $neg $eq $vars $depth $shared $hashes) (Walk $a $b $f $d))
   (let $in-goal (if (== $f Variable) 0
                    (if (== (collapse (match $index (used $f) hit)) ()) 0 1))
     (Counts (if (== $b gc:pos) (+ $pos 1) $pos)
             (if (== $b gc:neg) (+ $neg 1) $neg)
             (if (== $f Equality) (+ $eq 1) $eq)
             (if (== $f Variable) (+ $vars 1) $vars)
             (if (> $d $depth) $d $depth)
             (+ $shared $in-goal)
             (cons-atom (feat:hash $a $b $f) $hashes))))

; Counts, bag of term walks, bag of conjecture walks. Only hash buckets
; are lossy. They never enter a clause, a unification or a proof.
(= (feat:row (Context $goals $index $first $goal-bag) $kb $id $w)
   (match $kb (clause $id $clause)
     (let* (($walks (feat:walks $clause))
            ((Counts $p $n $e $v $d $overlap $hashes)
               (foldl-atom $walks (Counts 0 0 0 0 0 0 ()) $s $x (feat:add $index $s $x)))
            ($derived (if (>= $id $first) 1 0))
            ($goal (if (gcc:member $id $goals) 1 0)))
       ($id ($w $p $n $e $v $d $overlap $goal $derived) $hashes $goal-bag))))
