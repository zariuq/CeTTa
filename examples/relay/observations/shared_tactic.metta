; Prototype of proof search shared by Relay and Lean. The common
; fragment has proposition parameters and implications between them.
; A Relay parameter of type Sort 0 is read as a proposition in Lean.
; This interpretation is local to the fragment.
!(import! &self family-equations (tel:spine tel:fresh tel:cut tel:discharge))
!(import-as! &self lean-terms out)
!(import-as! &self lib_lean lean)

; A proposition parameter has a stable position in the outer telescope.
; A local arrow can require any number of such parameters as premises.
(= (tactic:slot $type)
   (case (scope:view $type)
     (((Bound $i)
       (let (Contextual $k $_body) $type (- $k (+ 1 $i))))
      ($_ outside))))
(= (tactic:hypothesis $types $i)
   (let* (($type (index-atom $types $i))
          ((Telescope $args $end) (tel:spine $type)))
     (case (scope:view $type)
         (((Children ($op $value))
           (if (and (== (scope:view $op) (Leaf Sort)) (== (scope:view $value) (Leaf 0)))
              Parameter outside))
          ($_ (Hyp $i (map-atom $args $t (tactic:slot $t)) (tactic:slot $end)))))))
(= (tactic:parameter $env $i $before)
   (if (== $i outside) False
     (if (< $i $before) (== (index-atom $env $i) Parameter) False)))
(= (tactic:fits $env $row)
   (case $row
     ((Parameter True)
      ((Hyp $i $needs $result)
       (foldl-atom (cons-atom $result $needs) True $ok $j
          (and $ok (tactic:parameter $env $j $i))))
      ($_ False))))

; A branch can use its local assumptions several times. Revisiting the
; same goal on a single path cannot produce a shorter proof.
(= (tactic:seek $need $env $xs $seen)
   (if (foldl-atom $seen False $had $t (or $had (== $need $t)))
      (empty)
      (let (Hyp $i $needs $result) (superpose $env)
         (if (== $need $result)
           (foldl-atom $needs (index-atom $xs $i) $sofar $arg
             (let $p (tactic:seek $arg $env $xs (cons-atom $need $seen))
               (quote (App $sofar $p))))
           (empty)))))
(= (tactic:problem $goal)
   (let* (((Telescope $types $end) (tel:spine (Contextual 0 $goal)))
          ($n (size-atom $types))
          ($env (map-atom (range-atom 0 $n) $i (tactic:hypothesis $types $i)))
          ($target (tactic:slot $end)))
     (if (foldl-atom $env (tactic:parameter $env $target $n) $ok $row
            (and $ok (tactic:fits $env $row)))
        (Problem $target $env $n)
        (Residual outside-fragment))))
(= (tactic:propose $goal)
   (case (tactic:problem $goal)
     (((Problem $target $env $n)
       (let* (($xs (tel:fresh $n))
              ($p (tactic:seek $target $env $xs ())))
         (tel:discharge () (tel:cut $xs $p))))
      ($open $open))))

; The two readings share the same binders.
(= (tactic:export $goal $p)
   (let (Problem $_target $_env $_arity) (tactic:problem $goal)
      (out:proposition $goal $p)))

; Checking is a separate operation. In particular, even a rejected
; candidate can be sent to both checkers to compare their answers.
(= (tactic:check $goal $p)
   (let* (($export (tactic:export $goal $p))
          ($theory (lean:theory sealed)))
     (Judgments (Relay (car-atom (type:check $p $goal)))
                (Lean (lean:check-ndjson $theory $export)))))

; There is no proof in the input.
!(bind! &goal (quote
   (Pi A (Sort 0) (Pi B (Sort 0) (Pi C (Sort 0)
     (Pi f (Pi y B C) (Pi g (Pi x A B) (Pi x A C))))))))
!(bind! &job (let $t &goal (search (tactic:propose $t))))
!(take &job 1 1)
!(let* (((Page ($p) complete) (take &job 2 100000))
        ($t &goal))
   (Found $p (tactic:check $t $p)))
